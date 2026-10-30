/* skynet_full on one thread, no OS waiting: the classic skynet, one tree of
   fan-out 10 and depth 6 whose 1,000,000 leaves are numbered 0..999999.
   Every one of the 1,111,111 tasks is malloc'd at spawn and freed at its
   end, the root too. A node spawns all 10 children, then parks; a child
   adds its sum to its parent as it ends, and the last child to end wakes
   the parent. The FIFO queue runs the tree level by level, so all the
   leaves are alive at once. */
#include "bench_async.h"

#define FANOUT 10u
#define DEPTH 6u

enum { NODE_START, NODE_WAIT };

struct node {
    struct task h;
    struct node *parent;
    uint64_t num, live, sum;
    uint32_t depth;
};

static struct rq rq;
static uint64_t result;
static int done;

/* Gives the sum of `n` to its parent and frees `n`. */
static void end(struct node *n) {
    struct node *p = n->parent;
    uint64_t sum = n->sum;
    free(n);
    if (!p) {
        result = sum;
        done = 1;
        return;
    }
    p->sum += sum;
    if (--p->live == 0) {
        rq_push(&rq, &p->h);
    }
}

static void run(struct task *t) {
    struct node *n = (struct node *)t;
    switch (t->state) {
    case NODE_START:
        if (n->depth == DEPTH) {
            n->sum = n->num;
            end(n);
            break;
        }
        for (uint64_t i = 0; i < FANOUT; i++) {
            struct node *c = malloc(sizeof *c);
            c->h.state = NODE_START;
            c->parent = n;
            c->num = n->num * FANOUT + i;
            c->live = 0;
            c->sum = 0;
            c->depth = n->depth + 1;
            rq_push(&rq, &c->h);
        }
        n->live = FANOUT;
        n->h.state = NODE_WAIT;
        break;
    case NODE_WAIT:
        /* Only the last child queues the node, so every child has ended. */
        end(n);
        break;
    }
}

int main(void) {
    report_task_bytes(sizeof(struct node));
    struct node *root = calloc(1, sizeof *root);
    root->h.state = NODE_START;
    rq_push(&rq, &root->h);
    struct task *t;
    while ((t = rq_pop(&rq))) {
        run(t);
    }
    if (!done || result != 499999500000u) {
        puts("skynet: the sum is wrong");
        return 1;
    }
    puts("skynet: the sum is right");
    return 0;
}
