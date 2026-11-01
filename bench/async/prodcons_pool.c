/* prodcons on a pool of 4 threads with one shared run queue: the root
   spawns a producer that sends 0..999,999 over a channel of 64 slots, and
   consumes and sums them itself, as the Rust program's root does. The
   channel is a ring of 64 u64, malloc'd once as a channel is in Rust and
   counted by its two ends; the producer task is malloc'd at spawn.

   The ring is single-producer single-consumer: the producer alone writes
   `tail`, the consumer alone writes `head`, each with a release store
   after it touched the slots, and each reads the other's index with an
   acquire load. Each side fills or drains what it can, then, if it moved
   anything, notifies the other once: one wake per batch, not per value.
   Then it waits on its own notify, a word that is EMPTY, WAITING (the side
   is parked, holding a reference on itself for the waker) or NOTIFIED (a
   permit). A side that finds the ring full or empty checks for a permit
   before it parks, and any progress of the other side after that check
   sets the permit or wakes it, so no wake is lost; a stale permit only
   costs one more look at the ring. The producer closes the channel after
   its last push; the root then joins it through a one-shot inside the
   producer, which counts itself and the root. */
#include "bench_async.h"

#define N 1000000u
#define SLOTS 64u

enum { ROOT_START, ROOT_RECV, ROOT_JOIN, PRODUCER };
enum { N_EMPTY, N_WAITING, N_NOTIFIED };

struct notify {
    _Atomic uint32_t state;
    struct ptask *waiter;
};

struct chan {
    uint64_t buf[SLOTS];
    _Atomic uint64_t head, tail;
    _Atomic int closed;
    struct notify tx_ready, rx_ready;
    _Atomic uint32_t refs;
};

struct producer {
    struct ptask h;
    struct chan *ch;
    uint64_t next;
    struct notify join;
};

struct root {
    struct ptask h;
    struct chan *ch;
    struct producer *p;
    uint64_t sum;
};

static uint64_t result;

static void notify_init(struct notify *n) {
    atomic_init(&n->state, N_EMPTY);
    n->waiter = NULL;
}

/* A waiter runs again only after the one who swaps WAITING out wakes it,
   so `waiter` cannot change before it is read here. */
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
        /* A swap, not a store: it reads the last notify, so what the
           notifier wrote before it is seen; a notify that landed since
           the load is merged into this permit. */
        atomic_exchange(&n->state, N_EMPTY);
    }
    return 1;
}

static void chan_release(struct chan *ch) {
    if (atomic_fetch_sub(&ch->refs, 1) == 1) {
        free(ch);
    }
}

static int step_producer(struct producer *p) {
    struct chan *ch = p->ch;
    for (;;) {
        uint64_t head = atomic_load_explicit(&ch->head, memory_order_acquire);
        uint64_t tail = atomic_load_explicit(&ch->tail, memory_order_relaxed);
        int pushed = 0;
        while (p->next < N && tail - head < SLOTS) {
            ch->buf[tail % SLOTS] = p->next++;
            tail++;
            pushed = 1;
        }
        if (pushed) {
            atomic_store_explicit(&ch->tail, tail, memory_order_release);
        }
        if (p->next == N) {
            atomic_store_explicit(&ch->closed, 1, memory_order_release);
            notify_one(&ch->rx_ready);
            chan_release(ch);
            notify_one(&p->join);
            return STEP_DONE;
        }
        if (pushed) {
            notify_one(&ch->rx_ready);
        }
        if (!notified(&ch->tx_ready, &p->h, 1)) {
            return STEP_PENDING;
        }
    }
}

static int step_root(struct root *r) {
    switch (r->h.state) {
    case ROOT_START: {
        struct chan *ch = malloc(sizeof *ch);
        atomic_init(&ch->head, 0);
        atomic_init(&ch->tail, 0);
        atomic_init(&ch->closed, 0);
        notify_init(&ch->tx_ready);
        notify_init(&ch->rx_ready);
        atomic_init(&ch->refs, 2);
        struct producer *p = malloc(sizeof *p);
        pool_task_init(&p->h, PRODUCER, 2);
        p->ch = ch;
        p->next = 0;
        notify_init(&p->join);
        r->ch = ch;
        r->p = p;
        r->h.state = ROOT_RECV;
        pool_spawn(&p->h);
    }
    /* fallthrough */
    case ROOT_RECV: {
        struct chan *ch = r->ch;
        for (;;) {
            /* `closed` is read first: once it is seen set, the tail read
               after it covers every push. */
            int closed = atomic_load_explicit(&ch->closed, memory_order_acquire);
            uint64_t tail = atomic_load_explicit(&ch->tail, memory_order_acquire);
            uint64_t head = atomic_load_explicit(&ch->head, memory_order_relaxed);
            if (head != tail) {
                while (head != tail) {
                    r->sum += ch->buf[head % SLOTS];
                    head++;
                }
                atomic_store_explicit(&ch->head, head, memory_order_release);
                notify_one(&ch->tx_ready);
            }
            if (closed) {
                break;
            }
            if (!notified(&ch->rx_ready, &r->h, 1)) {
                return STEP_PENDING;
            }
        }
        chan_release(ch);
        r->h.state = ROOT_JOIN;
    }
    /* fallthrough */
    default:
        if (!notified(&r->p->join, &r->h, 0)) {
            return STEP_PENDING;
        }
        pool_release(&r->p->h);
        result = r->sum;
        pool_finish();
        return STEP_DONE;
    }
}

static int step(struct ptask *t) {
    if (t->state == PRODUCER) {
        return step_producer((struct producer *)t);
    }
    return step_root((struct root *)t);
}

int main(void) {
    report_task_bytes(sizeof(struct producer));
    struct root *root = calloc(1, sizeof *root);
    pool_task_init(&root->h, ROOT_START, 1);
    pool_run(step, &root->h, 0);
    if (result != 499999500000u) {
        puts("prodcons: the sum is wrong");
        return 1;
    }
    puts("prodcons: the sum is right");
    return 0;
}
