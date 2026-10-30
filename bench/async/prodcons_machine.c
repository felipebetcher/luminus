/* prodcons on one thread, no OS waiting: the root spawns a producer that
   sends 0..999,999 over a channel of 64 slots, and consumes and sums them
   itself, as the Rust program's root does. The channel is a ring of 64
   u64, malloc'd once as a channel is in Rust; the producer task is
   malloc'd at spawn. The producer pushes until the ring is full, then
   parks; the consumer pops until it is empty, then parks. A side that
   made progress queues the other if it is parked, once per run. The
   producer closes the channel when it has sent everything; the root then
   joins it and frees it and the channel. */
#include "bench_async.h"

#define N 1000000u
#define SLOTS 64u

enum { ROOT_START, ROOT_RECV, ROOT_JOIN, PRODUCER };

struct chan {
    uint64_t buf[SLOTS];
    uint64_t head, tail;
    int closed;
    struct task *tx_waiter, *rx_waiter;
};

struct producer {
    struct task h;
    struct chan *ch;
    uint64_t next;
    int done;
    struct task *joiner;
};

struct root {
    struct task h;
    struct chan *ch;
    struct producer *p;
    uint64_t sum;
    int done;
};

static struct rq rq;

/* Queues the task parked in `*w`, if any. */
static void wake(struct task **w) {
    if (*w) {
        rq_push(&rq, *w);
        *w = NULL;
    }
}

static void run_producer(struct producer *p) {
    struct chan *ch = p->ch;
    int pushed = 0;
    while (p->next < N && ch->tail - ch->head < SLOTS) {
        ch->buf[ch->tail % SLOTS] = p->next++;
        ch->tail++;
        pushed = 1;
    }
    if (p->next == N) {
        ch->closed = 1;
        wake(&ch->rx_waiter);
        p->done = 1;
        wake(&p->joiner);
        return;
    }
    if (pushed) {
        wake(&ch->rx_waiter);
    }
    ch->tx_waiter = &p->h;
}

static void run_root(struct root *r) {
    switch (r->h.state) {
    case ROOT_START: {
        struct chan *ch = calloc(1, sizeof *ch);
        struct producer *p = malloc(sizeof *p);
        p->h.state = PRODUCER;
        p->ch = ch;
        p->next = 0;
        p->done = 0;
        p->joiner = NULL;
        rq_push(&rq, &p->h);
        r->ch = ch;
        r->p = p;
        r->h.state = ROOT_RECV;
    }
    /* fallthrough */
    case ROOT_RECV: {
        struct chan *ch = r->ch;
        int popped = 0;
        while (ch->head != ch->tail) {
            r->sum += ch->buf[ch->head % SLOTS];
            ch->head++;
            popped = 1;
        }
        if (popped) {
            wake(&ch->tx_waiter);
        }
        if (!ch->closed) {
            ch->rx_waiter = &r->h;
            return;
        }
        r->h.state = ROOT_JOIN;
    }
    /* fallthrough */
    default:
        if (!r->p->done) {
            r->p->joiner = &r->h;
            return;
        }
        free(r->p);
        free(r->ch);
        r->done = 1;
    }
}

int main(void) {
    report_task_bytes(sizeof(struct producer));
    struct root root = {.h.state = ROOT_START};
    rq_push(&rq, &root.h);
    struct task *t;
    while ((t = rq_pop(&rq))) {
        if (t->state == PRODUCER) {
            run_producer((struct producer *)t);
        } else {
            run_root((struct root *)t);
        }
    }
    if (!root.done || root.sum != 499999500000u) {
        puts("prodcons: the sum is wrong");
        return 1;
    }
    puts("prodcons: the sum is right");
    return 0;
}
