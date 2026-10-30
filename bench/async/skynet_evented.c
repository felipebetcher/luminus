/* skynet on one thread over an event loop: the program of
   skynet_machine.c, driven the way an evented runtime drives it. The
   poller of POLLER (kqueue on macOS, epoll on Linux, by default) is opened
   once, waited on only when the run queue is empty, as the loop of
   Luminus's `evented` waits only when its ring is empty: a loop with tasks
   queued makes no system call. The program does no I/O, so no poll returns
   an event. Nodes run one after another, each the root of its own run of
   the loop; the node is on the stack of main, each leaf is malloc'd at
   spawn. */
#include "bench_async.h"

#ifndef POLLER
#define POLLER "poller.h"
#endif
#include POLLER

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
    poller_open();
    uint64_t total = 0;
    for (uint64_t r = 0; r < NODES; r++) {
        struct node node = {.h.state = NODE_START, .r = r};
        rq_push(&rq, &node.h);
        for (;;) {
            struct task *end = rq.tail;
            if (!end) {
                if (node.done) {
                    break;
                }
                poller_wait(-1);
                continue;
            }
            for (;;) {
                struct task *t = rq_pop(&rq);
                int last = t == end;
                run(t);
                if (last) {
                    break;
                }
            }
        }
        total += node.sum;
    }
    poller_close();
    if (total != 499999500000u) {
        puts("skynet: the sum is wrong");
        return 1;
    }
    puts("skynet: the sum is right");
    return 0;
}
