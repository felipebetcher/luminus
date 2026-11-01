/* pingpong on one thread, no OS waiting: one run of the loop, as block_on
   runs one future to its end. The root task lives on the stack of main and
   plays 100,000 rounds one after another, awaiting each: the round is a
   state machine held in the root's own struct, as an awaited future sits
   in the frame of the one that awaits it, so it is neither malloc'd nor
   queued. The root starts it in place and steps it in its own step; when
   the round parks, the root parks with it, and when the round ends, the
   root starts the next. A round mallocs a one-shot signal, as a oneshot
   channel allocates in Rust, and the partner task; spawns the partner,
   sends the signal and joins the partner. The partner takes the signal and
   ends giving 1, which wakes the root if the round is parked on the join.
   A signal sets its flag and queues the receiver if the receiver is parked
   on it; the receiver frees it once it has it, since the sender is done
   with it by then. The round frees the partner once it has joined it. */
#include "bench_async.h"

#define ROUNDS 100000u

/* The states of the tasks. */
enum { PLAY_NEXT, PLAY_AWAIT, PARTNER };
/* The states of a round, inside the root. */
enum { ROUND_START, ROUND_JOIN };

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
    uint32_t state;
    struct partner *partner;
    uint64_t result;
};

struct play {
    struct task h;
    uint64_t r, sum;
    struct round round;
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

/* Steps the round `r` inside the task `t`. Returns 1 when it has ended,
   with its result in `r->result`; else `t` is parked where the round
   waits. */
static int round_step(struct round *r, struct task *t) {
    switch (r->state) {
    case ROUND_START: {
        struct signal *ping = calloc(1, sizeof *ping);
        struct partner *p = malloc(sizeof *p);
        p->h.state = PARTNER;
        p->ping = ping;
        p->done = 0;
        p->joiner = NULL;
        rq_push(&rq, &p->h);
        signal_set(ping);
        r->partner = p;
        r->state = ROUND_JOIN;
    }
    /* fallthrough */
    default: {
        struct partner *p = r->partner;
        if (!p->done) {
            p->joiner = t;
            return 0;
        }
        r->result = p->result;
        free(p);
        return 1;
    }
    }
}

/* The root: each round starts in the slot, and a round that ends at once
   lets the next start in the same step. */
static void run_play(struct play *pl) {
    for (;;) {
        if (pl->h.state == PLAY_NEXT) {
            if (pl->r == ROUNDS) {
                pl->done = 1;
                return;
            }
            pl->round.state = ROUND_START;
            pl->h.state = PLAY_AWAIT;
        }
        if (!round_step(&pl->round, &pl->h)) {
            return;
        }
        pl->sum += pl->round.result;
        pl->r++;
        pl->h.state = PLAY_NEXT;
    }
}

static void run(struct task *t) {
    switch (t->state) {
    case PLAY_NEXT:
    case PLAY_AWAIT:
        run_play((struct play *)t);
        return;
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
    struct play play = {.h.state = PLAY_NEXT};
    rq_push(&rq, &play.h);
    struct task *t;
    while ((t = rq_pop(&rq))) {
        run(t);
    }
    uint64_t rounds = play.done ? play.sum : 0;
    if (rounds != ROUNDS) {
        puts("pingpong: another count of rounds");
        return 1;
    }
    puts("pingpong: 100000 rounds");
    return 0;
}
