/* many_all on one thread, no OS waiting: spawns all 1,000,000 tasks before
   any runs, then joins them all, so all are alive at once. Each task is a struct malloc'd at spawn and freed at its
   end, one allocation per task as a spawned future has in Rust. It goes
   through the FIFO run queue twice: once to start, once more after its
   yield. At its end it adds its index to the root and wakes the root if
   the root is parked; the root ends when no child is left. */
#include "bench_async.h"

#define TOTAL 1000000u

enum { ROOT, CHILD_START, CHILD_YIELDED };

struct root {
    struct task h;
    uint64_t next_i, live, sum;
    int parked, done;
};

struct child {
    struct task h;
    struct root *parent;
    uint64_t i;
};

static struct rq rq;

static void run_root(struct root *r) {
    while (r->next_i < TOTAL) {
        struct child *c = malloc(sizeof *c);
        c->h.state = CHILD_START;
        c->parent = r;
        c->i = r->next_i++;
        r->live++;
        rq_push(&rq, &c->h);
    }
    if (r->live == 0) {
        r->done = 1;
    } else {
        r->parked = 1;
    }
}

static void run(struct task *t) {
    switch (t->state) {
    case ROOT:
        run_root((struct root *)t);
        break;
    case CHILD_START:
        t->state = CHILD_YIELDED;
        rq_push(&rq, t);
        break;
    case CHILD_YIELDED: {
        struct child *c = (struct child *)t;
        struct root *r = c->parent;
        r->sum += c->i;
        r->live--;
        free(c);
        if (r->parked) {
            r->parked = 0;
            rq_push(&rq, &r->h);
        }
        break;
    }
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
    if (!root.done || root.sum != 499999500000u) {
        puts("many: the sum is wrong");
        return 1;
    }
    puts("many: the sum is right");
    return 0;
}
