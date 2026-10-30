/* yield_many on one thread over an event loop: the program of
   yield_many_machine.c, driven the way an evented runtime drives it. The
   poller of POLLER (kqueue on macOS, epoll on Linux, by default) is
   opened, polled with a zero timeout after each pass over the run queue,
   and would be waited on if the queue ran dry before the root ended. No
   I/O is registered, so no poll returns an event. The root spawns 64
   tasks, malloc'd at spawn; each yields 10,000 times by going back to the
   end of the run queue, then adds 10,000 to the root. */
#include "bench_async.h"

#ifndef POLLER
#define POLLER "poller.h"
#endif
#include POLLER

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
    poller_open();
    struct root root = {.h.state = ROOT};
    rq_push(&rq, &root.h);
    /* One pass runs the tasks queued when it starts; the poller is polled
       once between passes and waited on only when nothing is queued. */
    for (;;) {
        struct task *end = rq.tail;
        if (!end) {
            if (root.spawned && root.live == 0) {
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
    if (root.sum != 640000u) {
        puts("yield_many: the count of yields is wrong");
        return 1;
    }
    puts("yield_many: 640000 yields");
    return 0;
}
