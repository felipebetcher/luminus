/* What the C async benchmarks share: the FIFO run queue of one thread, the
   clock, a min-heap of deadlines, and the 4-thread pool with its shared run
   queue under a mutex and a condition variable. Everything is static inline
   so each program stays one translation unit. */
#ifndef BENCH_ASYNC_H
#define BENCH_ASYNC_H

#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

/* BENCH_SIZES asks for the size of one task's state, on stderr only. */
static inline void report_task_bytes(size_t n) {
    if (getenv("BENCH_SIZES")) {
        fprintf(stderr, "task_bytes %zu\n", n);
    }
}

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

/* Blocks the thread until the monotonic clock reaches `at`. macOS has no
   clock_nanosleep, so it sleeps for the difference instead. */
static inline void sleep_until_ns(uint64_t at) {
#if defined(__APPLE__)
    uint64_t now = now_ns();
    if (at <= now) {
        return;
    }
    uint64_t d = at - now;
    struct timespec ts = {(time_t)(d / 1000000000u), (long)(d % 1000000000u)};
    nanosleep(&ts, NULL);
#else
    struct timespec ts = {(time_t)(at / 1000000000u), (long)(at % 1000000000u)};
    while (clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &ts, NULL) != 0) {
    }
#endif
}

/* ---- One thread: an intrusive FIFO of tasks. A task struct starts with
   `struct task`; `state` is the tag its program switches on. */
struct task {
    struct task *next;
    uint32_t state;
};

struct rq {
    struct task *head;
    struct task *tail;
};

static inline void rq_push(struct rq *q, struct task *t) {
    t->next = NULL;
    if (q->tail) {
        q->tail->next = t;
    } else {
        q->head = t;
    }
    q->tail = t;
}

static inline struct task *rq_pop(struct rq *q) {
    struct task *t = q->head;
    if (t) {
        q->head = t->next;
        if (!q->head) {
            q->tail = NULL;
        }
    }
    return t;
}

/* ---- A binary min-heap of (deadline, task), with a capacity fixed at
   creation so the measured loop never reallocates it. `task` is untyped so
   the pool's tasks fit too. */
struct timer {
    uint64_t at;
    void *task;
};

struct heap {
    struct timer *v;
    size_t n;
};

static inline void heap_init(struct heap *h, size_t cap) {
    h->v = malloc(cap * sizeof *h->v);
    h->n = 0;
}

static inline void heap_push(struct heap *h, uint64_t at, void *task) {
    size_t i = h->n++;
    while (i > 0) {
        size_t up = (i - 1) / 2;
        if (h->v[up].at <= at) {
            break;
        }
        h->v[i] = h->v[up];
        i = up;
    }
    h->v[i] = (struct timer){at, task};
}

static inline void *heap_pop(struct heap *h) {
    void *top = h->v[0].task;
    struct timer last = h->v[--h->n];
    size_t i = 0;
    for (;;) {
        size_t c = 2 * i + 1;
        if (c >= h->n) {
            break;
        }
        if (c + 1 < h->n && h->v[c + 1].at < h->v[c].at) {
            c++;
        }
        if (last.at <= h->v[c].at) {
            break;
        }
        h->v[i] = h->v[c];
        i = c;
    }
    if (h->n > 0) {
        h->v[i] = last;
    }
    return top;
}

/* ---- The pool: 4 threads share one run queue under `mu`. A task's `sched`
   word says whether it is idle (parked), queued, running, or running and
   woken meanwhile; a wake queues an idle task once and only marks a running
   one, so no wake is lost and no task runs on two threads. `refs` counts
   the task itself and every task that holds a pointer to wake it, so the
   last one out frees it. */
enum { P_IDLE, P_QUEUED, P_RUNNING, P_NOTIFIED };
enum { STEP_DONE, STEP_PENDING, STEP_YIELD };

struct ptask {
    struct ptask *next;
    _Atomic uint32_t sched;
    _Atomic uint32_t refs;
    uint32_t state;
};

#define POOL_THREADS 4

struct pool {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    struct ptask *head;
    struct ptask *tail;
    pthread_cond_t done_cv;
    int sleepers;
    int stop;
    int finished;
    int (*step)(struct ptask *);
    /* Deadlines, used only by the timer programs: one idle worker waits
       for the earliest, the others wait for work. */
    struct heap timers;
    int timer_waiter;
    uint64_t timer_wait_at;
};

static struct pool pool;

static inline void pool_push_locked(struct ptask *t) {
    t->next = NULL;
    if (pool.tail) {
        pool.tail->next = t;
    } else {
        pool.head = t;
    }
    pool.tail = t;
    if (pool.sleepers > 0) {
        pthread_cond_signal(&pool.cv);
    }
}

static inline void pool_push(struct ptask *t) {
    pthread_mutex_lock(&pool.mu);
    pool_push_locked(t);
    pthread_mutex_unlock(&pool.mu);
}

static inline void pool_task_init(struct ptask *t, uint32_t state, uint32_t refs) {
    atomic_init(&t->sched, P_QUEUED);
    atomic_init(&t->refs, refs);
    t->state = state;
}

static inline void pool_spawn(struct ptask *t) {
    pool_push(t);
}

/* Returns 1 when the caller must queue `t`. */
static inline int pool_mark_woken(struct ptask *t) {
    uint32_t s = atomic_load(&t->sched);
    for (;;) {
        if (s == P_IDLE) {
            if (atomic_compare_exchange_weak(&t->sched, &s, P_QUEUED)) {
                return 1;
            }
        } else if (s == P_RUNNING) {
            if (atomic_compare_exchange_weak(&t->sched, &s, P_NOTIFIED)) {
                return 0;
            }
        } else {
            return 0;
        }
    }
}

static inline void pool_wake(struct ptask *t) {
    if (pool_mark_woken(t)) {
        pool_push(t);
    }
}

static inline void pool_release(struct ptask *t) {
    if (atomic_fetch_sub(&t->refs, 1) == 1) {
        free(t);
    }
}

/* Called by a root task as it ends: pool_block_on returns. */
static inline void pool_finish(void) {
    pthread_mutex_lock(&pool.mu);
    pool.finished = 1;
    pthread_cond_broadcast(&pool.done_cv);
    pthread_mutex_unlock(&pool.mu);
}

/* Parks `t` until `at`; the step returns STEP_PENDING right after. */
static inline void pool_sleep_until(struct ptask *t, uint64_t at) {
    pthread_mutex_lock(&pool.mu);
    heap_push(&pool.timers, at, t);
    if (pool.sleepers > 0 && (!pool.timer_waiter || at < pool.timer_wait_at)) {
        pthread_cond_broadcast(&pool.cv);
    }
    pthread_mutex_unlock(&pool.mu);
}

static inline void pool_timed_wait(uint64_t at) {
    uint64_t now = now_ns();
    if (at <= now) {
        return;
    }
#if defined(__APPLE__)
    uint64_t d = at - now;
    struct timespec rel = {(time_t)(d / 1000000000u), (long)(d % 1000000000u)};
    pthread_cond_timedwait_relative_np(&pool.cv, &pool.mu, &rel);
#else
    struct timespec abs = {(time_t)(at / 1000000000u), (long)(at % 1000000000u)};
    pthread_cond_timedwait(&pool.cv, &pool.mu, &abs);
#endif
}

static inline void pool_fire_timers_locked(void) {
    uint64_t now = now_ns();
    while (pool.timers.n > 0 && pool.timers.v[0].at <= now) {
        struct ptask *t = heap_pop(&pool.timers);
        if (pool_mark_woken(t)) {
            pool_push_locked(t);
        }
    }
}

static inline void pool_run_one(struct ptask *t) {
    atomic_store(&t->sched, P_RUNNING);
    int s = pool.step(t);
    if (s == STEP_DONE) {
        /* `sched` stays RUNNING, so a late wake only marks it. */
        pool_release(t);
        return;
    }
    if (s == STEP_PENDING) {
        uint32_t expect = P_RUNNING;
        if (atomic_compare_exchange_strong(&t->sched, &expect, P_IDLE)) {
            return;
        }
    }
    /* Yielded, or woken while it ran: back to the end of the queue. */
    atomic_store(&t->sched, P_QUEUED);
    pool_push(t);
}

static inline void *pool_worker(void *arg) {
    (void)arg;
    pthread_mutex_lock(&pool.mu);
    while (!pool.stop) {
        if (pool.timers.n > 0) {
            pool_fire_timers_locked();
        }
        struct ptask *t = pool.head;
        if (t) {
            pool.head = t->next;
            if (!pool.head) {
                pool.tail = NULL;
            }
            pthread_mutex_unlock(&pool.mu);
            pool_run_one(t);
            pthread_mutex_lock(&pool.mu);
            continue;
        }
        pool.sleepers++;
        if (pool.timers.n > 0 && !pool.timer_waiter) {
            pool.timer_waiter = 1;
            pool.timer_wait_at = pool.timers.v[0].at;
            pool_timed_wait(pool.timer_wait_at);
            pool.timer_waiter = 0;
        } else {
            pthread_cond_wait(&pool.cv, &pool.mu);
        }
        pool.sleepers--;
    }
    pthread_mutex_unlock(&pool.mu);
    return NULL;
}

static pthread_t pool_threads[POOL_THREADS];

/* Starts POOL_THREADS workers that run tasks with `step`, the program's
   one dispatch on `state`. `timer_cap` sizes the deadline heap (0: none). */
static inline void pool_start(int (*step)(struct ptask *), size_t timer_cap) {
    pthread_mutex_init(&pool.mu, NULL);
    pthread_cond_init(&pool.done_cv, NULL);
#if defined(__APPLE__)
    pthread_cond_init(&pool.cv, NULL);
#else
    pthread_condattr_t ca;
    pthread_condattr_init(&ca);
    pthread_condattr_setclock(&ca, CLOCK_MONOTONIC);
    pthread_cond_init(&pool.cv, &ca);
    pthread_condattr_destroy(&ca);
#endif
    pool.step = step;
    if (timer_cap > 0) {
        heap_init(&pool.timers, timer_cap);
    }
    for (int i = 0; i < POOL_THREADS; i++) {
        pthread_create(&pool_threads[i], NULL, pool_worker, NULL);
    }
}

/* Queues `root` and blocks the calling thread, which is not a worker,
   until the root calls pool_finish. */
static inline void pool_block_on(struct ptask *root) {
    pthread_mutex_lock(&pool.mu);
    pool.finished = 0;
    pool_push_locked(root);
    while (!pool.finished) {
        pthread_cond_wait(&pool.done_cv, &pool.mu);
    }
    pthread_mutex_unlock(&pool.mu);
}

/* Stops the workers once they finish what they run; whatever is still
   queued stays there. */
static inline void pool_shutdown(void) {
    pthread_mutex_lock(&pool.mu);
    pool.stop = 1;
    pthread_cond_broadcast(&pool.cv);
    pthread_mutex_unlock(&pool.mu);
    for (int i = 0; i < POOL_THREADS; i++) {
        pthread_join(pool_threads[i], NULL);
    }
    free(pool.timers.v);
}

/* One root on a fresh pool, the shape of most programs. */
static inline void pool_run(int (*step)(struct ptask *), struct ptask *root, size_t timer_cap) {
    pool_start(step, timer_cap);
    pool_block_on(root);
    pool_shutdown();
}

#endif
