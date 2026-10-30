/* skynet on a pool of 4 threads with one shared run queue: the pool starts
   once, then 100,000 nodes run one after another, each given to
   pool_block_on as a root, as tokio's block_on runs one future per call.
   Node and leaves are malloc'd: the pool frees a task when its last
   reference goes. A node spawns its 10 leaves, then parks; leaf (r, i) adds
   r*10 + i to the node, and the last leaf to end wakes it. Each leaf holds
   a reference on the node, as a waker does, so the node outlives every
   wake. */
#include "bench_async.h"

#define NODES 100000u
#define LEAVES 10u

enum { NODE_START, NODE_WAIT, LEAF };

struct node {
    struct ptask h;
    uint64_t r;
    _Atomic uint64_t live, sum;
};

struct leaf {
    struct ptask h;
    struct node *parent;
    uint64_t r, i;
};

/* What the current node computed; read by main after pool_block_on. */
static uint64_t node_sum;

/* Gives the leaf's value to its node; the last leaf wakes the node. */
static int run_leaf(struct leaf *l) {
    struct node *n = l->parent;
    atomic_fetch_add(&n->sum, l->r * 10 + l->i);
    if (atomic_fetch_sub(&n->live, 1) == 1) {
        pool_wake(&n->h);
    }
    pool_release(&n->h);
    return STEP_DONE;
}

static int step(struct ptask *t) {
    if (t->state == LEAF) {
        return run_leaf((struct leaf *)t);
    }
    struct node *n = (struct node *)t;
    if (t->state == NODE_START) {
        atomic_store(&n->live, LEAVES);
        atomic_fetch_add(&n->h.refs, LEAVES);
        n->h.state = NODE_WAIT;
        for (uint64_t i = 0; i < LEAVES; i++) {
            struct leaf *l = malloc(sizeof *l);
            pool_task_init(&l->h, LEAF, 1);
            l->parent = n;
            l->r = n->r;
            l->i = i;
            pool_spawn(&l->h);
        }
    }
    if (atomic_load(&n->live) > 0) {
        return STEP_PENDING;
    }
    node_sum = atomic_load(&n->sum);
    pool_finish();
    return STEP_DONE;
}

int main(void) {
    report_task_bytes(sizeof(struct leaf));
    pool_start(step, 0);
    uint64_t total = 0;
    for (uint64_t r = 0; r < NODES; r++) {
        struct node *n = calloc(1, sizeof *n);
        pool_task_init(&n->h, NODE_START, 1);
        n->r = r;
        pool_block_on(&n->h);
        total += node_sum;
    }
    pool_shutdown();
    if (total != 499999500000u) {
        puts("skynet: the sum is wrong");
        return 1;
    }
    puts("skynet: the sum is right");
    return 0;
}
