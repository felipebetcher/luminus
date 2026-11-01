/* timers with one pthread per task: 10,000 tasks, at most 64 alive. Task
   i sleeps until t0 + i*10 us on its own thread, then gives 1. Each task's
   argument is malloc'd at spawn and freed by the thread; the thread has its
   own stack besides. The root joins the oldest live thread, which is how a
   C program holds its handles. */
#include "bench_async.h"

#define TOTAL 10000u
#define WINDOW 64u
#define STEP_NS 10000u

struct job {
    uint64_t at;
};

static void *one(void *arg) {
    struct job *j = arg;
    uint64_t at = j->at;
    free(j);
    sleep_until_ns(at);
    return (void *)(uintptr_t)1;
}

int main(void) {
    report_task_bytes(sizeof(struct job));
    uint64_t t0 = now_ns();
    pthread_t seat[WINDOW];
    uint64_t sum = 0, oldest = 0;
    for (uint64_t i = 0; i < TOTAL; i++) {
        if (i - oldest == WINDOW) {
            void *got;
            pthread_join(seat[oldest++ % WINDOW], &got);
            sum += (uintptr_t)got;
        }
        struct job *j = malloc(sizeof *j);
        j->at = t0 + i * STEP_NS;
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
    if (sum != TOTAL) {
        puts("timers: another count fired");
        return 1;
    }
    puts("timers: 10000 fired");
    return 0;
}
