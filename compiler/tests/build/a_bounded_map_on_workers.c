/* The two C functions behind the bells of `std/driver.lus`, which the
   program links. A Bell is `state`, a 32-bit word, four bytes of padding,
   then `waiter`. `state` is 0 with no ring to take, 1 with one, and 2 while
   a waiter sleeps on the futex of the word. A wait takes a ring that is
   there by swapping 1 for 0; otherwise it swaps 0 for 2, sleeps while the
   word is 2, and takes the ring that woke it. A ring swaps in 1 and wakes
   only where the word was 2, so a ring with nobody asleep makes no system
   call, and two rings with no wait between them are one. A loop that runs
   several tasks on one thread never sleeps on the word: it takes a ring
   where one is there, and before it sleeps in its poller it marks the word
   2 with its doorbell in `waiter`, so that a ring that finds 2 and a
   `waiter` rings the doorbell, and one that finds 2 and no `waiter` wakes
   the futex. A thread that finds no ring spins first, as Rust's futex
   mutex does: up to 100 loads of the word, with the processor's spin hint
   between two, and takes a ring that comes in that time with no system
   call on either side. */
#include <stdatomic.h>
#include <stdint.h>
#include <sys/types.h>

struct bell {
    _Atomic uint32_t state;
    uint32_t pad;
    uint64_t waiter;
};

#if defined(__APPLE__)
extern int __ulock_wait(uint32_t operation, void *address, uint64_t value, uint32_t timeout);
extern int __ulock_wake(uint32_t operation, void *address, uint64_t wake_value);
#define COMPARE_AND_WAIT 1u
#define WAKE_ALL 0x100u
#include <sys/event.h>
#else
#include <limits.h>
#include <linux/futex.h>
#include <sys/eventfd.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif

/* The hint that the thread spins: `pause` on x86, which lets the other
   thread of the core run, and `isb` on arm64, which Rust's `spin_loop` uses
   there since `yield` does nothing on most cores. */
static void spin_hint(void) {
#if defined(__aarch64__)
    __builtin_arm_isb(15);
#else
    __builtin_ia32_pause();
#endif
}

/* How many loads a thread spins on the word before it sleeps: Rust's. */
#define SPINS 100

static void sleep_while_two(_Atomic uint32_t *word) {
#if defined(__APPLE__)
    __ulock_wait(COMPARE_AND_WAIT, (void *)word, 2, 0);
#else
    syscall(SYS_futex, (uint32_t *)word, FUTEX_WAIT_PRIVATE, 2, NULL, NULL, 0);
#endif
}

static void wake_all(_Atomic uint32_t *word) {
#if defined(__APPLE__)
    __ulock_wake(COMPARE_AND_WAIT | WAKE_ALL, (void *)word, 0);
#else
    syscall(SYS_futex, (uint32_t *)word, FUTEX_WAKE_PRIVATE, INT_MAX, NULL, NULL, 0);
#endif
}

void lus_wait_bell(struct bell *ev) {
    uint32_t seen = 1;
    if (atomic_compare_exchange_strong_explicit(&ev->state, &seen, 0, memory_order_acquire, memory_order_acquire)) {
        return;
    }
    /* A load spins where a compare and exchange would take the line of the
       cache from the thread that rings. */
    for (int spins = 0; spins < SPINS && atomic_load_explicit(&ev->state, memory_order_relaxed) == 0; spins++) {
        spin_hint();
    }
    seen = 1;
    if (atomic_compare_exchange_strong_explicit(&ev->state, &seen, 0, memory_order_acquire, memory_order_acquire)) {
        return;
    }
    /* A thread sleeps on the futex: a ring wakes it, not a loop's doorbell. */
    ev->waiter = 0;
    seen = 0;
    if (atomic_compare_exchange_strong_explicit(&ev->state, &seen, 2, memory_order_acquire, memory_order_acquire)) {
        while (atomic_load_explicit(&ev->state, memory_order_acquire) == 2) {
            sleep_while_two(&ev->state);
        }
    }
    /* A ring came: the word is 1, and only a wait takes it back to 0. */
    atomic_store_explicit(&ev->state, 0, memory_order_relaxed);
}

/* Rings the doorbell of a loop, `door` less one: the loop's eventfd on
   Linux, its kqueue on macOS, whose user event 0 is the doorbell. */
static void ring_door(uint64_t door) {
#if defined(__APPLE__)
    struct kevent change;
    EV_SET(&change, 0, EVFILT_USER, 0, NOTE_TRIGGER, 0, NULL);
    kevent((int)(door - 1), &change, 1, NULL, 0, NULL);
#else
    eventfd_write((int)(door - 1), 1);
#endif
}

void lus_ring_bell(struct bell *ev) {
    uint32_t old = atomic_exchange_explicit(&ev->state, 1, memory_order_acq_rel);
    if (old == 2) {
        uint64_t door = ev->waiter;
        if (door == 0) {
            wake_all(&ev->state);
        } else {
            ring_door(door);
        }
    }
}

/* `lus_take_ring` answers a `Maybe` of the language: 0 for `.Yes`, a ring
   was taken, and 1 for `.No`. The three others answer 1 where a ring is
   there, which they leave, and 0 where none is. */
uint64_t lus_take_ring(struct bell *ev) {
    uint32_t seen = 1;
    if (atomic_compare_exchange_strong_explicit(&ev->state, &seen, 0, memory_order_acquire, memory_order_relaxed)) {
        return 0;
    }
    return 1;
}

uint64_t lus_bell_rang(struct bell *ev) {
    return atomic_load_explicit(&ev->state, memory_order_relaxed) == 1;
}

uint64_t lus_arm_bell(struct bell *ev, uint64_t door) {
    ev->waiter = door;
    uint32_t seen = 0;
    if (atomic_compare_exchange_strong_explicit(&ev->state, &seen, 2, memory_order_acq_rel, memory_order_relaxed)) {
        return 0;
    }
    return 1;
}

uint64_t lus_disarm_bell(struct bell *ev) {
    uint32_t seen = 2;
    if (atomic_compare_exchange_strong_explicit(&ev->state, &seen, 0, memory_order_relaxed, memory_order_relaxed)) {
        ev->waiter = 0;
        return 0;
    }
    ev->waiter = 0;
    return seen == 1;
}
