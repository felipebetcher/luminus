/* many_all on a pool of 4 threads with one shared run queue: the root
   spawns all 1,000,000 tasks without waiting, then parks until none is
   left. The workers start running children while the root still spawns.
   Each task is malloc'd at spawn. A child yields once (back to the end of
   the queue), then adds its index to the root and wakes it. The child holds a reference
   on the root, as a waker does, so the root outlives every wake. */
#include "bench_async.h"

#define TOTAL 1000000u

enum { ROOT, CHILD_START, CHILD_YIELDED };

struct root {
    struct ptask h;
    uint64_t next_i;
    _Atomic uint64_t live, sum;
};

struct child {
    struct ptask h;
    struct root *parent;
    uint64_t i;
};

static uint64_t result;

static int step(struct ptask *t) {
    switch (t->state) {
    case ROOT: {
        struct root *r = (struct root *)t;
        while (r->next_i < TOTAL) {
            struct child *c = malloc(sizeof *c);
            pool_task_init(&c->h, CHILD_START, 1);
            c->parent = r;
            c->i = r->next_i++;
            atomic_fetch_add(&r->h.refs, 1);
            atomic_fetch_add(&r->live, 1);
            pool_spawn(&c->h);
        }
        if (r->next_i < TOTAL || atomic_load(&r->live) > 0) {
            return STEP_PENDING;
        }
        result = atomic_load(&r->sum);
        pool_finish();
        return STEP_DONE;
    }
    case CHILD_START:
        t->state = CHILD_YIELDED;
        return STEP_YIELD;
    default: {
        struct child *c = (struct child *)t;
        struct root *r = c->parent;
        atomic_fetch_add(&r->sum, c->i);
        atomic_fetch_sub(&r->live, 1);
        pool_wake(&r->h);
        pool_release(&r->h);
        return STEP_DONE;
    }
    }
}

int main(void) {
    report_task_bytes(sizeof(struct child));
    struct root *root = calloc(1, sizeof *root);
    pool_task_init(&root->h, ROOT, 1);
    pool_run(step, &root->h, 0);
    if (result != 499999500000u) {
        puts("many: the sum is wrong");
        return 1;
    }
    puts("many: the sum is right");
    return 0;
}
