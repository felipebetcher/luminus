/* many with one pthread per task: 20,000 tasks, at most 64 alive. Each
   task's argument is malloc'd at spawn and freed by the thread; the thread
   has its own stack besides. A task yields once with sched_yield and gives
   back its index. Seats are freed in spawn order: the root joins the
   oldest live thread, which is how a C program holds its handles. */
#include "bench_async.h"

#include <sched.h>

#define TOTAL 20000u
#define WINDOW 64u

struct job {
    uint64_t i;
};

static void *one(void *arg) {
    struct job *j = arg;
    uint64_t i = j->i;
    free(j);
    sched_yield();
    return (void *)(uintptr_t)i;
}

int main(void) {
    report_task_bytes(sizeof(struct job));
    pthread_t seat[WINDOW];
    uint64_t sum = 0, oldest = 0;
    for (uint64_t i = 0; i < TOTAL; i++) {
        if (i - oldest == WINDOW) {
            void *got;
            pthread_join(seat[oldest++ % WINDOW], &got);
            sum += (uintptr_t)got;
        }
        struct job *j = malloc(sizeof *j);
        j->i = i;
        if (pthread_create(&seat[i % WINDOW], NULL, one, j) != 0) {
            perror("pthread_create");
            return 1;
        }
    }
    while (oldest < TOTAL) {
        void *got;
        pthread_join(seat[oldest++ % WINDOW], &got);
        sum += (uintptr_t)got;
    }
    if (sum != 199990000u) {
        puts("many: the sum is wrong");
        return 1;
    }
    puts("many: the sum is right");
    return 0;
}
