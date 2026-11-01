/* yield_many with one pthread per task: 64 threads, each yields its core
   10,000 times with sched_yield and gives back 10,000; the main thread
   joins them all and sums. Each thread's argument is malloc'd at spawn and
   freed by the thread; the thread has its own stack besides. */
#include "bench_async.h"

#include <sched.h>

#define TASKS 64u
#define YIELDS 10000u

struct job {
    uint64_t yields;
};

static void *one(void *arg) {
    struct job *j = arg;
    uint64_t n = j->yields;
    free(j);
    for (uint64_t i = 0; i < n; i++) {
        sched_yield();
    }
    return (void *)(uintptr_t)n;
}

int main(void) {
    report_task_bytes(sizeof(struct job));
    pthread_t th[TASKS];
    for (uint64_t i = 0; i < TASKS; i++) {
        struct job *j = malloc(sizeof *j);
        j->yields = YIELDS;
        if (pthread_create(&th[i], NULL, one, j) != 0) {
            perror("pthread_create");
            return 1;
        }
    }
    uint64_t sum = 0;
    for (uint64_t i = 0; i < TASKS; i++) {
        void *got;
        pthread_join(th[i], &got);
        sum += (uintptr_t)got;
    }
    if (sum != 640000u) {
        puts("yield_many: the count of yields is wrong");
        return 1;
    }
    puts("yield_many: 640000 yields");
    return 0;
}
