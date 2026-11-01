/* pingpong_long on a pool of 4 threads with one shared run queue: the root
   spawns two long-lived players and joins both. Each player wakes the
   other 100,000 times through a notify, a permit with one parked waiter,
   as tokio's Notify keeps. The server notifies, then waits; the other
   waits, then notifies.

   A notify is a word: EMPTY, WAITING (a waiter is parked) or NOTIFIED (a
   permit is there). A waiter stores itself and a reference on itself
   before it moves the word from EMPTY to WAITING; notify swaps in NOTIFIED
   and, if it finds WAITING, wakes the waiter and drops that reference, so
   whoever wakes a task holds a reference on it. The woken waiter takes
   the permit back to EMPTY. Each notify has one notifier, and a parked
   waiter runs again only after that notifier wakes it, so `waiter` cannot
   change under a notify. The two notifies sit in one malloc'd struct, as
   an Arc'd Notify is, counted by the two players. A join is a one-shot
   inside the player, the same word without the permit taken back; each
   player counts itself and the root, which holds it to join it. */
#include "bench_async.h"

#define ROUNDS 100000u

enum { ROOT_START, ROOT_JOIN_A, ROOT_JOIN_B, PLAYER };
enum { N_EMPTY, N_WAITING, N_NOTIFIED };

struct notify {
    _Atomic uint32_t state;
    struct ptask *waiter;
};

struct pair {
    struct notify a, b;
    _Atomic uint32_t refs;
};

struct player {
    struct ptask h;
    struct pair *pair;
    struct notify *me, *other;
    uint64_t left, count;
    int serves, waiting;
    struct notify join;
};

struct root {
    struct ptask h;
    struct player *a, *b;
    uint64_t ra, rb;
};

static int ok;

static void notify_init(struct notify *n) {
    atomic_init(&n->state, N_EMPTY);
    n->waiter = NULL;
}

static void notify_one(struct notify *n) {
    if (atomic_exchange(&n->state, N_NOTIFIED) == N_WAITING) {
        struct ptask *w = n->waiter;
        pool_wake(w);
        pool_release(w);
    }
}

/* Returns 1 if a permit is there, taking it when `take`; else leaves `t`
   waiting on `n`. */
static int notified(struct notify *n, struct ptask *t, int take) {
    uint32_t s = atomic_load(&n->state);
    if (s == N_WAITING) {
        return 0;
    }
    if (s == N_EMPTY) {
        n->waiter = t;
        atomic_fetch_add(&t->refs, 1);
        if (atomic_compare_exchange_strong(&n->state, &s, N_WAITING)) {
            return 0;
        }
        /* Notified meanwhile: take back the reference; `t` holds another. */
        atomic_fetch_sub(&t->refs, 1);
    }
    if (take) {
        atomic_exchange(&n->state, N_EMPTY);
    }
    return 1;
}

static void pair_release(struct pair *p) {
    if (atomic_fetch_sub(&p->refs, 1) == 1) {
        free(p);
    }
}

static struct player *player_new(struct pair *pair, struct notify *me, struct notify *other, int serves) {
    struct player *p = malloc(sizeof *p);
    pool_task_init(&p->h, PLAYER, 2);
    p->pair = pair;
    p->me = me;
    p->other = other;
    p->left = ROUNDS;
    p->count = 0;
    p->serves = serves;
    p->waiting = 0;
    notify_init(&p->join);
    return p;
}

static int step_player(struct player *p) {
    while (p->left > 0) {
        /* `waiting` keeps the server from notifying twice in one round
           when it comes back from its wait. */
        if (!p->waiting) {
            if (p->serves) {
                notify_one(p->other);
            }
            p->waiting = 1;
        }
        if (!notified(p->me, &p->h, 1)) {
            return STEP_PENDING;
        }
        p->waiting = 0;
        if (!p->serves) {
            notify_one(p->other);
        }
        p->left--;
        p->count++;
    }
    pair_release(p->pair);
    notify_one(&p->join);
    return STEP_DONE;
}

/* Returns 1 with `p`'s count if it has ended; else leaves the root
   waiting on it. */
static int join(struct root *r, struct player *p, uint64_t *out) {
    if (!notified(&p->join, &r->h, 0)) {
        return 0;
    }
    *out = p->count;
    pool_release(&p->h);
    return 1;
}

static int step(struct ptask *t) {
    if (t->state == PLAYER) {
        return step_player((struct player *)t);
    }
    struct root *r = (struct root *)t;
    switch (t->state) {
    case ROOT_START: {
        struct pair *pair = malloc(sizeof *pair);
        notify_init(&pair->a);
        notify_init(&pair->b);
        atomic_init(&pair->refs, 2);
        r->a = player_new(pair, &pair->a, &pair->b, 1);
        r->b = player_new(pair, &pair->b, &pair->a, 0);
        t->state = ROOT_JOIN_A;
        pool_spawn(&r->a->h);
        pool_spawn(&r->b->h);
    }
    /* fallthrough */
    case ROOT_JOIN_A:
        if (!join(r, r->a, &r->ra)) {
            return STEP_PENDING;
        }
        t->state = ROOT_JOIN_B;
        /* fallthrough */
    default:
        if (!join(r, r->b, &r->rb)) {
            return STEP_PENDING;
        }
        ok = r->ra == ROUNDS && r->rb == ROUNDS;
        pool_finish();
        return STEP_DONE;
    }
}

int main(void) {
    report_task_bytes(sizeof(struct player));
    struct root *root = calloc(1, sizeof *root);
    pool_task_init(&root->h, ROOT_START, 1);
    pool_run(step, &root->h, 0);
    if (!ok) {
        puts("pingpong: another count of rounds");
        return 1;
    }
    puts("pingpong: 100000 rounds");
    return 0;
}
