/* skynet_full on a pool of 4 threads with one shared run queue: the classic
   skynet, one tree of fan-out 10 and depth 6 whose 1,000,000 leaves are
   numbered 0..999999. Every one of the 1,111,111 tasks is malloc'd at
   spawn. A node spawns all 10 children, then parks; a child adds its sum to
   its parent as it ends, and the last child to end wakes the parent. Each
   child holds a reference on its parent, as a waker does, so the parent
   outlives every wake. */
#include "bench_async.h"

#define FANOUT 10u
#define DEPTH 6u

enum { NODE_START, NODE_WAIT };

struct node {
    struct ptask h;
    struct node *parent;
    uint64_t num;
    _Atomic uint64_t live, sum;
    uint32_t depth;
};

static uint64_t result;

/* Gives `sum` to the parent of `n`, or ends the run at the root. */
static int end(struct node *n, uint64_t sum) {
    struct node *p = n->parent;
    if (!p) {
        result = sum;
        pool_finish();
        return STEP_DONE;
    }
    atomic_fetch_add(&p->sum, sum);
    if (atomic_fetch_sub(&p->live, 1) == 1) {
        pool_wake(&p->h);
    }
    pool_release(&p->h);
    return STEP_DONE;
}

static int step(struct ptask *t) {
    struct node *n = (struct node *)t;
    if (t->state == NODE_START) {
        if (n->depth == DEPTH) {
            return end(n, n->num);
        }
        atomic_store(&n->live, FANOUT);
        atomic_fetch_add(&n->h.refs, FANOUT);
        n->h.state = NODE_WAIT;
        for (uint64_t i = 0; i < FANOUT; i++) {
            struct node *c = malloc(sizeof *c);
            pool_task_init(&c->h, NODE_START, 1);
            c->parent = n;
            c->num = n->num * FANOUT + i;
            atomic_init(&c->live, 0);
            atomic_init(&c->sum, 0);
            c->depth = n->depth + 1;
            pool_spawn(&c->h);
        }
    }
    if (atomic_load(&n->live) > 0) {
        return STEP_PENDING;
    }
    return end(n, atomic_load(&n->sum));
}

int main(void) {
    report_task_bytes(sizeof(struct node));
    struct node *root = calloc(1, sizeof *root);
    pool_task_init(&root->h, NODE_START, 1);
    pool_run(step, &root->h, 0);
    if (result != 499999500000u) {
        puts("skynet: the sum is wrong");
        return 1;
    }
    puts("skynet: the sum is right");
    return 0;
}
