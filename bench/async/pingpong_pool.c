/* pingpong on a pool of 4 threads with one shared run queue: one root
   given to pool_block_on, as tokio's block_on runs one future, plays
   100,000 rounds one after another and awaits each. The round is a state
   machine held in the root's own struct, as an awaited future sits in the
   frame of the one that awaits it, so it is neither malloc'd nor queued.
   The root starts it in place and steps it in its own step; when the round
   parks, the root parks with it, and when the round ends, the root starts
   the next. A round mallocs a one-shot signal, as a oneshot channel
   allocates in Rust, and the partner task; it spawns the partner, sends
   the signal and joins the partner. The partner, which may run on another
   thread before the signal is sent and park, takes the signal and ends
   giving 1.

   A one-shot is a word that goes EMPTY -> WAITING -> SET or EMPTY -> SET.
   The receiver stores itself and a reference on itself before it moves
   the word to WAITING; the sender swaps in SET, and if it finds WAITING it
   wakes the receiver and drops that reference. So whoever wakes a task
   holds a reference on it. The signal is shared by its sender and
   receiver and counts them; the last one frees it. The join is a one-shot
   inside the partner; the partner counts itself and the root, which holds
   it to join it. The root waits on the join for the round, so the join
   wakes the root. */
#include "bench_async.h"

#define ROUNDS 100000u

/* The states of the tasks. */
enum { PLAY_NEXT, PLAY_AWAIT, PARTNER };
/* The states of a round, inside the root. */
enum { ROUND_START, ROUND_JOIN };
enum { S_EMPTY, S_WAITING, S_SET };

struct once {
    _Atomic uint32_t state;
    struct ptask *waiter;
};

struct signal {
    struct once o;
    _Atomic uint32_t refs;
};

struct partner {
    struct ptask h;
    struct signal *ping;
    uint64_t result;
    struct once join;
};

struct round {
    uint32_t state;
    struct partner *partner;
    uint64_t result;
};

struct play {
    struct ptask h;
    uint64_t r, sum;
    struct round round;
};

/* What the root got; read by main after pool_block_on. */
static uint64_t play_sum;

static void once_init(struct once *o) {
    atomic_init(&o->state, S_EMPTY);
    o->waiter = NULL;
}

static void once_set(struct once *o) {
    if (atomic_exchange(&o->state, S_SET) == S_WAITING) {
        struct ptask *w = o->waiter;
        pool_wake(w);
        pool_release(w);
    }
}

/* Returns 1 if `o` is set; else leaves `t` waiting on it. */
static int once_ready(struct once *o, struct ptask *t) {
    uint32_t s = atomic_load(&o->state);
    if (s != S_EMPTY) {
        return s == S_SET;
    }
    o->waiter = t;
    atomic_fetch_add(&t->refs, 1);
    if (atomic_compare_exchange_strong(&o->state, &s, S_WAITING)) {
        return 0;
    }
    /* Set meanwhile: take back the reference; `t` itself holds another. */
    atomic_fetch_sub(&t->refs, 1);
    return 1;
}

static void signal_release(struct signal *s) {
    if (atomic_fetch_sub(&s->refs, 1) == 1) {
        free(s);
    }
}

/* Steps the round `r` inside the task `t`. Returns 1 when it has ended,
   with its result in `r->result`; else `t` waits where the round waits. */
static int round_step(struct round *r, struct ptask *t) {
    if (r->state == ROUND_START) {
        struct signal *ping = malloc(sizeof *ping);
        once_init(&ping->o);
        atomic_init(&ping->refs, 2);
        struct partner *p = malloc(sizeof *p);
        pool_task_init(&p->h, PARTNER, 2);
        p->ping = ping;
        once_init(&p->join);
        r->partner = p;
        r->state = ROUND_JOIN;
        pool_spawn(&p->h);
        once_set(&ping->o);
        signal_release(ping);
    }
    if (!once_ready(&r->partner->join, t)) {
        return 0;
    }
    r->result = r->partner->result;
    pool_release(&r->partner->h);
    return 1;
}

/* The root: each round starts in the slot, and a round that ends at once
   lets the next start in the same step. */
static int step_play(struct play *pl) {
    for (;;) {
        if (pl->h.state == PLAY_NEXT) {
            if (pl->r == ROUNDS) {
                play_sum = pl->sum;
                pool_finish();
                return STEP_DONE;
            }
            pl->round.state = ROUND_START;
            pl->h.state = PLAY_AWAIT;
        }
        if (!round_step(&pl->round, &pl->h)) {
            return STEP_PENDING;
        }
        pl->sum += pl->round.result;
        pl->r++;
        pl->h.state = PLAY_NEXT;
    }
}

static int step(struct ptask *t) {
    if (t->state == PARTNER) {
        struct partner *p = (struct partner *)t;
        if (!once_ready(&p->ping->o, t)) {
            return STEP_PENDING;
        }
        signal_release(p->ping);
        p->result = 1;
        once_set(&p->join);
        return STEP_DONE;
    }
    return step_play((struct play *)t);
}

int main(void) {
    report_task_bytes(sizeof(struct partner));
    struct play *pl = malloc(sizeof *pl);
    pool_task_init(&pl->h, PLAY_NEXT, 1);
    pl->r = 0;
    pl->sum = 0;
    pool_run(step, &pl->h, 0);
    if (play_sum != ROUNDS) {
        puts("pingpong: another count of rounds");
        return 1;
    }
    puts("pingpong: 100000 rounds");
    return 0;
}
