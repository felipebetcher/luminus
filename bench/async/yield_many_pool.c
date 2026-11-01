/* yield_many on a pool of 4 threads with one shared run queue: the root
   spawns 64 tasks, malloc'd at spawn; each yields 10,000 times by going
   back to the end of the shared queue (STEP_YIELD), then adds 10,000 to
   the root and wakes it. The child holds a reference on the root, as a
   waker does, so the root outlives every wake. */
#include "bench_async.h"

#define TASKS 64u
#define YIELDS 10000u

enum { ROOT_SPAWN, ROOT_JOIN, CHILD };

struct root {
    struct ptask h;
    _Atomic uint64_t live, sum;
};

struct child {
    struct ptask h;
    struct root *parent;
    uint64_t left;
};

static uint64_t result;

static int step(struct ptask *t) {
    switch (t->state) {
    case ROOT_SPAWN: {
        struct root *r = (struct root *)t;
        t->state = ROOT_JOIN;
        atomic_store(&r->live, TASKS);
        for (uint64_t i = 0; i < TASKS; i++) {
            struct child *c = malloc(sizeof *c);
            pool_task_init(&c->h, CHILD, 1);
            c->parent = r;
            c->left = YIELDS;
            atomic_fetch_add(&r->h.refs, 1);
            pool_spawn(&c->h);
        }
    }
    /* fallthrough */
    case ROOT_JOIN: {
        struct root *r = (struct root *)t;
        if (atomic_load(&r->live) > 0) {
            return STEP_PENDING;
        }
        result = atomic_load(&r->sum);
        pool_finish();
        return STEP_DONE;
    }
    default: {
        struct child *c = (struct child *)t;
        if (c->left > 0) {
            c->left--;
            return STEP_YIELD;
        }
        struct root *r = c->parent;
        atomic_fetch_add(&r->sum, YIELDS);
        if (atomic_fetch_sub(&r->live, 1) == 1) {
            pool_wake(&r->h);
        }
        pool_release(&r->h);
        return STEP_DONE;
    }
    }
}

int main(void) {
    report_task_bytes(sizeof(struct child));
    struct root *root = calloc(1, sizeof *root);
    pool_task_init(&root->h, ROOT_SPAWN, 1);
    pool_run(step, &root->h, 0);
    if (result != 640000u) {
        puts("yield_many: the count of yields is wrong");
        return 1;
    }
    puts("yield_many: 640000 yields");
    return 0;
}
