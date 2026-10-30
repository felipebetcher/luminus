/* skynet on one thread, no OS waiting: 100,000 nodes run one after
   another, each the root of its own run of the loop, as block_on runs one
   future to its end. The node lives on the stack of main, as a future
   given to block_on does; each leaf is malloc'd at spawn and freed at its
   end. A node spawns its 10 leaves, then parks; leaf (r, i) adds r*10 + i
   to the node, and the last leaf to end wakes it. */
#include "bench_async.h"

#define NODES 100000u
#define LEAVES 10u

enum { NODE_START, NODE_WAIT, LEAF };

struct node {
    struct task h;
    uint64_t r, live, sum;
    int done;
};

struct leaf {
    struct task h;
    struct node *parent;
    uint64_t r, i;
};

static struct rq rq;

static void run(struct task *t) {
    switch (t->state) {
    case NODE_START: {
        struct node *n = (struct node *)t;
        for (uint64_t i = 0; i < LEAVES; i++) {
            struct leaf *l = malloc(sizeof *l);
            l->h.state = LEAF;
            l->parent = n;
            l->r = n->r;
            l->i = i;
            rq_push(&rq, &l->h);
        }
        n->live = LEAVES;
        n->h.state = NODE_WAIT;
        break;
    }
    case NODE_WAIT:
        /* Only the last leaf queues the node, so every leaf has ended. */
        ((struct node *)t)->done = 1;
        break;
    case LEAF: {
        struct leaf *l = (struct leaf *)t;
        struct node *n = l->parent;
        n->sum += l->r * 10 + l->i;
        free(l);
        if (--n->live == 0) {
            rq_push(&rq, &n->h);
        }
        break;
    }
    }
}

int main(void) {
    report_task_bytes(sizeof(struct leaf));
    uint64_t total = 0;
    for (uint64_t r = 0; r < NODES; r++) {
        struct node node = {.h.state = NODE_START, .r = r};
        rq_push(&rq, &node.h);
        struct task *t;
        while ((t = rq_pop(&rq))) {
            run(t);
        }
        if (!node.done) {
            puts("skynet: the sum is wrong");
            return 1;
        }
        total += node.sum;
    }
    if (total != 499999500000u) {
        puts("skynet: the sum is wrong");
        return 1;
    }
    puts("skynet: the sum is right");
    return 0;
}
