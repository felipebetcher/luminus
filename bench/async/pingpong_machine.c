/* pingpong on one thread, no OS waiting: 100,000 rounds run one after
   another, each the root of its own run of the loop, as block_on runs one
   future to its end. The round lives on the stack of main. It mallocs a
   one-shot signal, as a oneshot channel allocates in Rust, and the partner
   task; spawns the partner, sends the signal and joins the partner. The
   partner takes the signal and ends giving 1, which wakes the round if the
   round is parked on the join. A signal sets its flag and queues the
   receiver if the receiver is parked on it; the receiver frees it once it
   has it, since the sender is done with it by then. The round frees the
   partner once it has joined it. */
#include "bench_async.h"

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
    uint64_t rounds = 0;
    for (uint64_t i = 0; i < ROUNDS; i++) {
        struct round round = {.h.state = ROUND_START};
        rq_push(&rq, &round.h);
        struct task *t;
        while ((t = rq_pop(&rq))) {
            run(t);
        }
        if (round.done) {
            rounds += round.result;
        }
    }
    if (rounds != ROUNDS) {
        puts("pingpong: another count of rounds");
        return 1;
    }
    puts("pingpong: 100000 rounds");
    return 0;
}
