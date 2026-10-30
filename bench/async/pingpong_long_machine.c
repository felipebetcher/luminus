/* pingpong_long on one thread, no OS waiting: the root spawns two
   long-lived players and joins both. Each player wakes the other 100,000
   times through a notify, a permit flag with one parked waiter, as
   tokio's Notify keeps: notify sets the permit and queues the waiter if
   one is parked; a wait takes the permit if it is there, else parks. The
   server notifies, then waits; the other waits, then notifies. The two
   notifies sit in one struct malloc'd by the root, as an Arc'd Notify is;
   the players are malloc'd at spawn and freed by the root once joined. */
#include "bench_async.h"

#define ROUNDS 100000u

enum { ROOT_START, ROOT_JOIN_A, ROOT_JOIN_B, PLAYER };

struct notify {
    int permit;
    struct task *waiter;
};

struct pair {
    struct notify a, b;
};

struct player {
    struct task h;
    struct notify *me, *other;
    uint64_t left, count;
    int serves, waiting, done;
    struct task *joiner;
};

struct root {
    struct task h;
    struct pair *pair;
    struct player *a, *b;
    uint64_t ra, rb;
    int done;
};

static struct rq rq;

static void notify_one(struct notify *n) {
    n->permit = 1;
    if (n->waiter) {
        rq_push(&rq, n->waiter);
        n->waiter = NULL;
    }
}

/* Returns 1 and takes the permit if it is there; else parks `t`. */
static int notified(struct notify *n, struct task *t) {
    if (n->permit) {
        n->permit = 0;
        return 1;
    }
    n->waiter = t;
    return 0;
}

static struct player *player_new(struct notify *me, struct notify *other, int serves) {
    struct player *p = malloc(sizeof *p);
    p->h.state = PLAYER;
    p->me = me;
    p->other = other;
    p->left = ROUNDS;
    p->count = 0;
    p->serves = serves;
    p->waiting = 0;
    p->done = 0;
    p->joiner = NULL;
    return p;
}

static void run_player(struct player *p) {
    while (p->left > 0) {
        /* `waiting` keeps the server from notifying twice in one round
           when it comes back from its wait. */
        if (!p->waiting) {
            if (p->serves) {
                notify_one(p->other);
            }
            p->waiting = 1;
        }
        if (!notified(p->me, &p->h)) {
            return;
        }
        p->waiting = 0;
        if (!p->serves) {
            notify_one(p->other);
        }
        p->left--;
        p->count++;
    }
    p->done = 1;
    if (p->joiner) {
        rq_push(&rq, p->joiner);
    }
}

/* Returns 1 with `p`'s count if it has ended; else parks the root on it. */
static int join(struct root *r, struct player *p, uint64_t *out) {
    if (!p->done) {
        p->joiner = &r->h;
        return 0;
    }
    *out = p->count;
    free(p);
    return 1;
}

static void run_root(struct root *r) {
    switch (r->h.state) {
    case ROOT_START:
        r->pair = calloc(1, sizeof *r->pair);
        r->a = player_new(&r->pair->a, &r->pair->b, 1);
        r->b = player_new(&r->pair->b, &r->pair->a, 0);
        rq_push(&rq, &r->a->h);
        rq_push(&rq, &r->b->h);
        r->h.state = ROOT_JOIN_A;
        /* fallthrough */
    case ROOT_JOIN_A:
        if (!join(r, r->a, &r->ra)) {
            return;
        }
        r->h.state = ROOT_JOIN_B;
        /* fallthrough */
    default:
        if (!join(r, r->b, &r->rb)) {
            return;
        }
        free(r->pair);
        r->done = 1;
    }
}

int main(void) {
    report_task_bytes(sizeof(struct player));
    struct root root = {.h.state = ROOT_START};
    rq_push(&rq, &root.h);
    struct task *t;
    while ((t = rq_pop(&rq))) {
        if (t->state == PLAYER) {
            run_player((struct player *)t);
        } else {
            run_root((struct root *)t);
        }
    }
    if (!root.done || root.ra != ROUNDS || root.rb != ROUNDS) {
        puts("pingpong: another count of rounds");
        return 1;
    }
    puts("pingpong: 100000 rounds");
    return 0;
}
