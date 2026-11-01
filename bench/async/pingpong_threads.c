/* pingpong with one pthread per task: 20,000 rounds one after another.
   Each round the main thread mallocs a one-shot signal, a flag under a
   mutex with a condition variable, and starts the partner thread with a
   malloc'd argument that points at it. It sends the signal and joins the
   partner, which waits on the signal and ends giving 1; then it frees the
   signal, which nobody touches any more. */
#include "bench_async.h"

#define ROUNDS 20000u

struct signal {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int set;
};

struct job {
    struct signal *ping;
};

static void *partner(void *arg) {
    struct job *j = arg;
    struct signal *s = j->ping;
    free(j);
    pthread_mutex_lock(&s->mu);
    while (!s->set) {
        pthread_cond_wait(&s->cv, &s->mu);
    }
    pthread_mutex_unlock(&s->mu);
    return (void *)(uintptr_t)1;
}

int main(void) {
    report_task_bytes(sizeof(struct job));
    uint64_t rounds = 0;
    for (uint64_t i = 0; i < ROUNDS; i++) {
        struct signal *s = malloc(sizeof *s);
        pthread_mutex_init(&s->mu, NULL);
        pthread_cond_init(&s->cv, NULL);
        s->set = 0;
        struct job *j = malloc(sizeof *j);
        j->ping = s;
        pthread_t th;
        if (pthread_create(&th, NULL, partner, j) != 0) {
            perror("pthread_create");
            return 1;
        }
        pthread_mutex_lock(&s->mu);
        s->set = 1;
        pthread_cond_signal(&s->cv);
        pthread_mutex_unlock(&s->mu);
        void *got;
        pthread_join(th, &got);
        rounds += (uintptr_t)got;
        pthread_cond_destroy(&s->cv);
        pthread_mutex_destroy(&s->mu);
        free(s);
    }
    if (rounds != ROUNDS) {
        puts("pingpong: another count of rounds");
        return 1;
    }
    puts("pingpong: 20000 rounds");
    return 0;
}
