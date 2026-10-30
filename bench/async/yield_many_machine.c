/* yield_many on one thread, no OS waiting: the root spawns 64 tasks; each
   yields 10,000 times and gives back 10,000, which the root sums. A task
   is a struct malloc'd at spawn and freed at its end. A yield puts the
   task back at the end of the FIFO run queue, so every yield is one trip
   through the scheduler. At its end a task adds its count to the root and
   wakes the root if the root is parked. */
#include "bench_async.h"

#define TASKS 64u
#define YIELDS 10000u

enum { ROOT, CHILD };

struct root {
    struct task h;
    uint64_t live, sum;
    int spawned, parked;
};

struct child {
    struct task h;
    struct root *parent;
    uint64_t left;
};

static struct rq rq;

static void run_root(struct root *r) {
    if (!r->spawned) {
        r->spawned = 1;
        for (uint64_t i = 0; i < TASKS; i++) {
            struct child *c = malloc(sizeof *c);
            c->h.state = CHILD;
            c->parent = r;
            c->left = YIELDS;
            r->live++;
            rq_push(&rq, &c->h);
        }
    }
    if (r->live > 0) {
        r->parked = 1;
    }
}

static void run(struct task *t) {
    if (t->state == ROOT) {
        run_root((struct root *)t);
        return;
    }
    struct child *c = (struct child *)t;
    if (c->left > 0) {
        c->left--;
        rq_push(&rq, t);
        return;
    }
    struct root *r = c->parent;
    r->sum += YIELDS;
    r->live--;
    free(c);
    if (r->parked && r->live == 0) {
        r->parked = 0;
        rq_push(&rq, &r->h);
    }
}

int main(void) {
    report_task_bytes(sizeof(struct child));
    struct root root = {.h.state = ROOT};
    rq_push(&rq, &root.h);
    struct task *t;
    while ((t = rq_pop(&rq))) {
        run(t);
    }
    if (root.live != 0 || root.sum != 640000u) {
        puts("yield_many: the count of yields is wrong");
        return 1;
    }
    puts("yield_many: 640000 yields");
    return 0;
}
