/* timers_all on a pool of 4 threads with one shared run queue: the root
   spawns all 100,000 timer tasks in one step before it waits on any; the
   heap is sized for all of them. Task i sleeps until t0 + i*10 us, then
   gives 1; the root adds what they give. Each task is malloc'd at spawn. A
   sleeping task goes into the pool's deadline heap under the pool mutex;
   one idle worker waits on the condition variable until the earliest
   deadline, and any worker moves the expired tasks to the run queue. A task
   whose deadline has already passed when it first runs ends at once without
   touching the heap, as a tokio Sleep does when its first poll finds it
   elapsed. The child holds a reference on the root, as a waker does. */
#include "bench_async.h"

#define TOTAL 100000u
#define STEP_NS 10000u

enum { ROOT, CHILD_START, CHILD_FIRED };

struct root {
    struct ptask h;
    uint64_t t0, next_i;
    _Atomic uint64_t live, sum;
};

struct child {
    struct ptask h;
    struct root *parent;
    uint64_t at;
};

static uint64_t result;

static int child_end(struct child *c) {
    struct root *r = c->parent;
    atomic_fetch_add(&r->sum, 1);
    atomic_fetch_sub(&r->live, 1);
    pool_wake(&r->h);
    pool_release(&r->h);
    return STEP_DONE;
}

static int step(struct ptask *t) {
    switch (t->state) {
    case ROOT: {
        struct root *r = (struct root *)t;
        while (r->next_i < TOTAL) {
            struct child *c = malloc(sizeof *c);
            pool_task_init(&c->h, CHILD_START, 1);
            c->parent = r;
            c->at = r->t0 + r->next_i++ * STEP_NS;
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
    case CHILD_START: {
        struct child *c = (struct child *)t;
        if (c->at <= now_ns()) {
            return child_end(c);
        }
        t->state = CHILD_FIRED;
        pool_sleep_until(t, c->at);
        return STEP_PENDING;
    }
    default:
        return child_end((struct child *)t);
    }
}

int main(void) {
    report_task_bytes(sizeof(struct child));
    struct root *root = calloc(1, sizeof *root);
    pool_task_init(&root->h, ROOT, 1);
    root->t0 = now_ns();
    pool_run(step, &root->h, TOTAL);
    if (result != TOTAL) {
        puts("timers: another count fired");
        return 1;
    }
    puts("timers: 100000 fired");
    return 0;
}
