/* many_all on one thread over an event loop: the program of
   many_all_machine.c (all 1,000,000 tasks spawned, then all joined),
   driven the way an evented runtime drives it. The poller of POLLER
   (kqueue on macOS, epoll on Linux, by default) is opened, polled with a
   zero timeout after each pass over the run queue, and would be waited on
   if the queue ran dry before the root ended. The program does no I/O, so
   no poll returns an event: it measures the cost of the loop. Tasks are
   malloc'd per spawn. */
#include "bench_async.h"

#ifndef POLLER
#define POLLER "poller.h"
#endif
#include POLLER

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
    poller_open();
    struct root root = {.h.state = ROOT};
    rq_push(&rq, &root.h);
    /* One pass runs the tasks queued when it starts; the poller is polled
       once between passes and waited on only when nothing is queued. */
    for (;;) {
        struct task *end = rq.tail;
        if (!end) {
            if (root.done) {
                break;
            }
            poller_wait(-1);
            continue;
        }
        for (;;) {
            struct task *t = rq_pop(&rq);
            int last = t == end;
            run(t);
            if (last) {
                break;
            }
        }
        poller_wait(0);
    }
    poller_close();
    if (root.sum != 499999500000u) {
        puts("many: the sum is wrong");
        return 1;
    }
    puts("many: the sum is right");
    return 0;
}
