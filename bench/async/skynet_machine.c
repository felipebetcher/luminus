/* skynet on one thread, no OS waiting: one run of the loop, as block_on
   runs one future to its end. The root task lives on the stack of main, as
   a future given to block_on does, and runs 100,000 nodes one after
   another, awaiting each: the node is a state machine held in the root's
   own struct, as an awaited future sits in the frame of the one that
   awaits it, so it is neither malloc'd nor queued. The root starts it in
   place and steps it in its own step; while the node waits on its leaves
   the root waits with it, and when the node ends, the root starts the
   next. Each leaf is malloc'd at spawn and freed at its end. A node spawns
   its 10 leaves, then parks; leaf (r, i) adds r*10 + i to the node, and
   the last leaf to end wakes the root. */
#include "bench_async.h"

#define NODES 100000u
#define LEAVES 10u

/* The states of the tasks. */
enum { TREE_NEXT, TREE_AWAIT, LEAF };
/* The states of a node, inside the root. */
enum { NODE_START, NODE_WAIT };

struct node {
    uint32_t state;
    uint64_t r, live, sum;
    /* The task the node waits in, which the last leaf queues. */
    struct task *waiter;
};

struct leaf {
    struct task h;
    struct node *parent;
    uint64_t r, i;
};

struct tree {
    struct task h;
    uint64_t r, sum;
    struct node node;
    int done;
};

static struct rq rq;

/* Steps the node `n` inside the task `t`. Returns 1 when it has ended,
   with what its leaves gave in `n->sum`; else `t` waits on the leaves. */
static int node_step(struct node *n, struct task *t) {
    if (n->state == NODE_START) {
        for (uint64_t i = 0; i < LEAVES; i++) {
            struct leaf *l = malloc(sizeof *l);
            l->h.state = LEAF;
            l->parent = n;
            l->r = n->r;
            l->i = i;
            rq_push(&rq, &l->h);
        }
        n->live = LEAVES;
        n->waiter = t;
        n->state = NODE_WAIT;
        return 0;
    }
    /* Only the last leaf queues the root, so every leaf has ended. */
    return 1;
}

/* The root: each node starts in the slot, and a node that ends at once
   lets the next start in the same step. */
static void run_tree(struct tree *tr) {
    for (;;) {
        if (tr->h.state == TREE_NEXT) {
            if (tr->r == NODES) {
                tr->done = 1;
                return;
            }
            tr->node.state = NODE_START;
            tr->node.r = tr->r;
            tr->node.sum = 0;
            tr->h.state = TREE_AWAIT;
        }
        if (!node_step(&tr->node, &tr->h)) {
            return;
        }
        tr->sum += tr->node.sum;
        tr->r++;
        tr->h.state = TREE_NEXT;
    }
}

static void run(struct task *t) {
    switch (t->state) {
    case TREE_NEXT:
    case TREE_AWAIT:
        run_tree((struct tree *)t);
        break;
    case LEAF: {
        struct leaf *l = (struct leaf *)t;
        struct node *n = l->parent;
        n->sum += l->r * 10 + l->i;
        free(l);
        if (--n->live == 0) {
            rq_push(&rq, n->waiter);
        }
        break;
    }
    }
}

int main(void) {
    report_task_bytes(sizeof(struct leaf));
    struct tree tree = {.h.state = TREE_NEXT};
    rq_push(&rq, &tree.h);
    struct task *t;
    while ((t = rq_pop(&rq))) {
        run(t);
    }
    if (!tree.done || tree.sum != 499999500000u) {
        puts("skynet: the sum is wrong");
        return 1;
    }
    puts("skynet: the sum is right");
    return 0;
}
