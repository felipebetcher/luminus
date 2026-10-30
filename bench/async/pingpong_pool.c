/* pingpong on a pool of 4 threads with one shared run queue: the pool
   starts once, then 100,000 rounds run one after another, each given to
   pool_block_on as a root, as tokio's block_on runs one future per call.
   A round mallocs a one-shot signal, as a oneshot channel allocates in
   Rust, and the partner task; it spawns the partner, sends the signal and
   joins the partner. The partner, which may run on another thread before
   the signal is sent and park, takes the signal and ends giving 1.

   A one-shot is a word that goes EMPTY -> WAITING -> SET or EMPTY -> SET.
   The receiver stores itself and a reference on itself before it moves
   the word to WAITING; the sender swaps in SET, and if it finds WAITING it
   wakes the receiver and drops that reference. So whoever wakes a task
   holds a reference on it. The signal is shared by its sender and
   receiver and counts them; the last one frees it. The join is a one-shot
   inside the partner; the partner counts itself and the round, which
   holds it to join it. */
#include "bench_async.h"

#define ROUNDS 100000u

enum { ROUND_START, ROUND_JOIN, PARTNER };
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
    struct ptask h;
    struct partner *partner;
};

/* What the current round got; read by main after pool_block_on. */
static uint64_t round_result;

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
    struct round *r = (struct round *)t;
    if (t->state == ROUND_START) {
        struct signal *ping = malloc(sizeof *ping);
        once_init(&ping->o);
        atomic_init(&ping->refs, 2);
        struct partner *p = malloc(sizeof *p);
        pool_task_init(&p->h, PARTNER, 2);
        p->ping = ping;
        once_init(&p->join);
        r->partner = p;
        t->state = ROUND_JOIN;
        pool_spawn(&p->h);
        once_set(&ping->o);
        signal_release(ping);
    }
    if (!once_ready(&r->partner->join, t)) {
        return STEP_PENDING;
    }
    round_result = r->partner->result;
    pool_release(&r->partner->h);
    pool_finish();
    return STEP_DONE;
}

int main(void) {
    report_task_bytes(sizeof(struct partner));
    pool_start(step, 0);
    uint64_t rounds = 0;
    for (uint64_t i = 0; i < ROUNDS; i++) {
        struct round *r = malloc(sizeof *r);
        pool_task_init(&r->h, ROUND_START, 1);
        pool_block_on(&r->h);
        rounds += round_result;
    }
    pool_shutdown();
    if (rounds != ROUNDS) {
        puts("pingpong: another count of rounds");
        return 1;
    }
    puts("pingpong: 100000 rounds");
    return 0;
}
