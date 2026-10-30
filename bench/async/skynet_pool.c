/* skynet on a pool of 4 threads with one shared run queue: one root given
   to pool_block_on, as tokio's block_on runs one future, runs 100,000
   nodes one after another and awaits each. The node is a state machine
   held in the root's own struct, as an awaited future sits in the frame of
   the one that awaits it, so it is neither malloc'd nor queued. The root
   starts it in place and steps it in its own step; while the node waits on
   its leaves the root waits with it, and when the node ends, the root
   starts the next. Root and leaves are malloc'd: the pool frees a task
   when its last reference goes. A node spawns its 10 leaves, then parks;
   leaf (r, i) adds r*10 + i to the node, and the last leaf to end wakes
   the root. Each leaf holds a reference on the root, as a waker does, so
   the root outlives every wake. */
#include "bench_async.h"

#define NODES 100000u
#define LEAVES 10u

/* The states of the tasks. */
enum { TREE_NEXT, TREE_AWAIT, LEAF };
/* The states of a node, inside the root. */
enum { NODE_START, NODE_WAIT };

struct node {
    uint32_t state;
    uint64_t r;
    _Atomic uint64_t live, sum;
    /* The task the node waits in, which the last leaf wakes. */
    struct ptask *waiter;
};

struct leaf {
    struct ptask h;
    struct node *parent;
    uint64_t r, i;
};

struct tree {
    struct ptask h;
    uint64_t r, sum;
    struct node node;
};

/* What the root computed; read by main after pool_block_on. */
static uint64_t tree_sum;

/* Gives the leaf's value to its node; the last leaf wakes the task the
   node waits in. The waiter is read first: once `live` reaches 0 the root
   may reuse the node's slot for the next node. */
static int run_leaf(struct leaf *l) {
    struct node *n = l->parent;
    struct ptask *w = n->waiter;
    atomic_fetch_add(&n->sum, l->r * 10 + l->i);
    if (atomic_fetch_sub(&n->live, 1) == 1) {
        pool_wake(w);
    }
    pool_release(w);
    return STEP_DONE;
}

/* Steps the node `n` inside the task `t`. Returns 1 when it has ended,
   with what its leaves gave in `n->sum`; else `t` waits on the leaves. */
static int node_step(struct node *n, struct ptask *t) {
    if (n->state == NODE_START) {
        atomic_store(&n->live, LEAVES);
        atomic_fetch_add(&t->refs, LEAVES);
        n->waiter = t;
        n->state = NODE_WAIT;
        for (uint64_t i = 0; i < LEAVES; i++) {
            struct leaf *l = malloc(sizeof *l);
            pool_task_init(&l->h, LEAF, 1);
            l->parent = n;
            l->r = n->r;
            l->i = i;
            pool_spawn(&l->h);
        }
    }
    return atomic_load(&n->live) == 0;
}

/* The root: each node starts in the slot, and a node that ends at once
   lets the next start in the same step. */
static int step_tree(struct tree *tr) {
    for (;;) {
        if (tr->h.state == TREE_NEXT) {
            if (tr->r == NODES) {
                tree_sum = tr->sum;
                pool_finish();
                return STEP_DONE;
            }
            tr->node.state = NODE_START;
            tr->node.r = tr->r;
            atomic_store(&tr->node.sum, 0);
            tr->h.state = TREE_AWAIT;
        }
        if (!node_step(&tr->node, &tr->h)) {
            return STEP_PENDING;
        }
        tr->sum += atomic_load(&tr->node.sum);
        tr->r++;
        tr->h.state = TREE_NEXT;
    }
}

static int step(struct ptask *t) {
    if (t->state == LEAF) {
        return run_leaf((struct leaf *)t);
    }
    return step_tree((struct tree *)t);
}

int main(void) {
    report_task_bytes(sizeof(struct leaf));
    struct tree *tr = calloc(1, sizeof *tr);
    pool_task_init(&tr->h, TREE_NEXT, 1);
    pool_run(step, &tr->h, 0);
    if (tree_sum != 499999500000u) {
        puts("skynet: the sum is wrong");
        return 1;
    }
    puts("skynet: the sum is right");
    return 0;
}
