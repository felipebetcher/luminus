/* skynet with one pthread per task: 2,000 nodes run one after another.
   Main creates the node's thread and joins it; the node creates its 10
   leaf threads, then joins them in order and adds what they give back.
   Leaf (r, i) gives r*10 + i. Each thread's argument is malloc'd at spawn
   and freed by the thread; the thread has its own stack besides. */
#include "bench_async.h"

#define NODES 2000u
#define LEAVES 10u

struct leaf_job {
    uint64_t r, i;
};

struct node_job {
    uint64_t r;
};

static void *leaf(void *arg) {
    struct leaf_job *j = arg;
    uint64_t v = j->r * 10 + j->i;
    free(j);
    return (void *)(uintptr_t)v;
}

static void *node(void *arg) {
    struct node_job *j = arg;
    uint64_t r = j->r;
    free(j);
    pthread_t th[LEAVES];
    for (uint64_t i = 0; i < LEAVES; i++) {
        struct leaf_job *l = malloc(sizeof *l);
        l->r = r;
        l->i = i;
        if (pthread_create(&th[i], NULL, leaf, l) != 0) {
            perror("pthread_create");
            exit(1);
        }
    }
    uint64_t sum = 0;
    for (uint64_t i = 0; i < LEAVES; i++) {
        void *got;
        pthread_join(th[i], &got);
        sum += (uintptr_t)got;
    }
    return (void *)(uintptr_t)sum;
}

int main(void) {
    report_task_bytes(sizeof(struct leaf_job));
    uint64_t total = 0;
    for (uint64_t r = 0; r < NODES; r++) {
        struct node_job *j = malloc(sizeof *j);
        j->r = r;
        pthread_t th;
        if (pthread_create(&th, NULL, node, j) != 0) {
            perror("pthread_create");
            return 1;
        }
        void *got;
        pthread_join(th, &got);
        total += (uintptr_t)got;
    }
    if (total != 199990000u) {
        puts("skynet: the sum is wrong");
        return 1;
    }
    puts("skynet: the sum is right");
    return 0;
}
