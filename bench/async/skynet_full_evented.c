/* skynet_full on one thread over an event loop: the program of
   skynet_full_machine.c, driven the way an evented runtime drives it. The
   poller of POLLER (kqueue on macOS, epoll on Linux, by default) is
   opened, waited on only when the run queue is empty, as the loop of
   Luminus's `evented` waits only when its ring is empty: a loop with tasks
   queued makes no system call. The program does no I/O, so no poll returns
   an event. Every one of the 1,111,111 tasks is malloc'd at spawn; a node
   spawns all 10 children, then parks until the last one wakes it. */
#include "bench_async.h"

#ifndef POLLER
#define POLLER "poller.h"
#endif
#include POLLER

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
    poller_open();
    struct node *root = calloc(1, sizeof *root);
    root->h.state = NODE_START;
    rq_push(&rq, &root->h);
    for (;;) {
        struct task *end = rq.tail;
        if (!end) {
            if (done) {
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
    poller_close();
    if (result != 499999500000u) {
        puts("skynet: the sum is wrong");
        return 1;
    }
    puts("skynet: the sum is right");
    return 0;
}
