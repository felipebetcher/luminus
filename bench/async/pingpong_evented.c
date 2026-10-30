/* pingpong on one thread over an event loop: the program of
   pingpong_machine.c, driven the way an evented runtime drives it. The
   poller of POLLER (kqueue on macOS, epoll on Linux, by default) is
   opened, polled with a zero timeout after each pass over the run queue,
   and would be waited on if the queue ran dry before the round ended. No
   I/O is registered, so no poll returns an event. 100,000 rounds run one
   after another, each the root of its own run of the loop; a round mallocs
   a one-shot signal and the partner task, spawns the partner, sends the
   signal and joins it. The receiver frees the signal, the round frees the
   partner. */
#include "bench_async.h"

#ifndef POLLER
#define POLLER "poller.h"
#endif
#include POLLER

#define ROUNDS 100000u

enum { ROUND_START, ROUND_JOIN, PARTNER };

struct signal {
    int set;
    struct task *waiter;
};

struct partner {
    struct task h;
    struct signal *ping;
    uint64_t result;
    int done;
    struct task *joiner;
};

struct round {
    struct task h;
    struct partner *partner;
    uint64_t result;
    int done;
};

static struct rq rq;

static void signal_set(struct signal *s) {
    s->set = 1;
    if (s->waiter) {
        rq_push(&rq, s->waiter);
    }
}

/* Returns 1 and frees `s` if it is set; else parks `t` on it. */
static int signal_take(struct signal *s, struct task *t) {
    if (s->set) {
        free(s);
        return 1;
    }
    s->waiter = t;
    return 0;
}

static void run(struct task *t) {
    switch (t->state) {
    case ROUND_START: {
        struct round *r = (struct round *)t;
        struct signal *ping = calloc(1, sizeof *ping);
        struct partner *p = malloc(sizeof *p);
        p->h.state = PARTNER;
        p->ping = ping;
        p->done = 0;
        p->joiner = NULL;
        rq_push(&rq, &p->h);
        signal_set(ping);
        r->partner = p;
        t->state = ROUND_JOIN;
    }
    /* fallthrough */
    case ROUND_JOIN: {
        struct round *r = (struct round *)t;
        struct partner *p = r->partner;
        if (!p->done) {
            p->joiner = t;
            return;
        }
        r->result = p->result;
        free(p);
        r->done = 1;
        return;
    }
    default: {
        struct partner *p = (struct partner *)t;
        if (!signal_take(p->ping, t)) {
            return;
        }
        p->result = 1;
        p->done = 1;
        if (p->joiner) {
            rq_push(&rq, p->joiner);
        }
        return;
    }
    }
}

int main(void) {
    report_task_bytes(sizeof(struct partner));
    poller_open();
    uint64_t rounds = 0;
    for (uint64_t i = 0; i < ROUNDS; i++) {
        struct round round = {.h.state = ROUND_START};
        rq_push(&rq, &round.h);
        /* One pass runs the tasks queued when it starts; the poller is
           polled once between passes and waited on only when nothing is
           queued. */
        for (;;) {
            struct task *end = rq.tail;
            if (!end) {
                if (round.done) {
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
        if (round.done) {
            rounds += round.result;
        }
    }
    poller_close();
    if (rounds != ROUNDS) {
        puts("pingpong: another count of rounds");
        return 1;
    }
    puts("pingpong: 100000 rounds");
    return 0;
}
