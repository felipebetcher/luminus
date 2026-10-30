/* timers_all on one thread over an event loop: the root spawns all 100,000
   timer tasks before any runs, so all are alive at once and the heap is
   sized for all of them. Task i sleeps until t0 + i*10 us, then gives 1;
   the root adds what they give. Each task is malloc'd at spawn. A sleeping
   task sits in a min-heap of deadlines that the loop owns. The loop runs a
   pass over the tasks queued when the pass starts, then moves the tasks
   whose deadline has passed to the queue. If the queue is not empty it
   polls the poller of POLLER with a zero timeout; if it is empty it blocks
   in the poller until the earliest deadline, then moves the expired tasks
   again. With the default poller.h that wait is the timeout of kevent on
   macOS, and on Linux a timerfd in the epoll set armed to the time left. A
   task whose deadline has already passed when it first runs ends at once
   without touching the heap, as a tokio Sleep does when its first poll
   finds it elapsed. */
#include "bench_async.h"

#ifndef POLLER
#define POLLER "poller.h"
#endif
#include POLLER

#define TOTAL 100000u
#define STEP_NS 10000u

enum { ROOT, CHILD_START, CHILD_FIRED };

struct root {
    struct task h;
    uint64_t t0, next_i, live, sum;
    int parked, done;
};

struct child {
    struct task h;
    struct root *parent;
    uint64_t at;
};

static struct rq rq;
static struct heap timers;

/* Queues every task whose deadline has passed. */
static void fire_timers(void) {
    if (timers.n == 0) {
        return;
    }
    uint64_t now = now_ns();
    while (timers.n > 0 && timers.v[0].at <= now) {
        rq_push(&rq, heap_pop(&timers));
    }
}

static void run_root(struct root *r) {
    while (r->next_i < TOTAL) {
        struct child *c = malloc(sizeof *c);
        c->h.state = CHILD_START;
        c->parent = r;
        c->at = r->t0 + r->next_i++ * STEP_NS;
        r->live++;
        rq_push(&rq, &c->h);
    }
    if (r->live == 0) {
        r->done = 1;
    } else {
        r->parked = 1;
    }
}

static void child_end(struct child *c) {
    struct root *r = c->parent;
    r->sum += 1;
    r->live--;
    free(c);
    if (r->parked) {
        r->parked = 0;
        rq_push(&rq, &r->h);
    }
}

static void run(struct task *t) {
    switch (t->state) {
    case ROOT:
        run_root((struct root *)t);
        break;
    case CHILD_START: {
        struct child *c = (struct child *)t;
        if (c->at <= now_ns()) {
            child_end(c);
            break;
        }
        t->state = CHILD_FIRED;
        heap_push(&timers, c->at, t);
        break;
    }
    case CHILD_FIRED:
        child_end((struct child *)t);
        break;
    }
}

int main(void) {
    report_task_bytes(sizeof(struct child));
    poller_open();
    heap_init(&timers, TOTAL);
    struct root root = {.h.state = ROOT, .t0 = now_ns()};
    rq_push(&rq, &root.h);
    /* One pass runs the tasks queued when it starts. Between passes the
       poller is polled, or waited on until the earliest deadline when
       nothing is queued. */
    for (;;) {
        struct task *end = rq.tail;
        while (end) {
            struct task *t = rq_pop(&rq);
            int last = t == end;
            run(t);
            if (last) {
                break;
            }
        }
        fire_timers();
        if (rq.head) {
            poller_wait(0);
            continue;
        }
        if (root.done) {
            break;
        }
        if (timers.n == 0) {
            poller_wait(-1);
            continue;
        }
        uint64_t at = timers.v[0].at, now = now_ns();
        poller_wait(at > now ? (int64_t)(at - now) : 0);
        fire_timers();
    }
    poller_close();
    free(timers.v);
    if (root.sum != TOTAL) {
        puts("timers: another count fired");
        return 1;
    }
    puts("timers: 100000 fired");
    return 0;
}
