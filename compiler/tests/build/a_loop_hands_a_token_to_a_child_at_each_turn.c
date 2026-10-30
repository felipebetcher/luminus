/* The two C functions behind the bells of `std/driver.lus`, which the
   program links. A Bell is `state`, a 32-bit word, four bytes of padding,
   then `waiter`. `state` is 0 before the ring, 1 after it, and 2 while a
   waiter sleeps on the futex of the word. A wait swaps 0 for 2 and sleeps
   while the word is 2; a ring swaps in 1 and wakes only where the word was
   2, so a ring with nobody asleep makes no system call. A ring that finds a
   `waiter` that is not 0 leaves the wake to the loop that wrote it there. */
#include <stdatomic.h>
#include <stdint.h>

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
#else
#include <limits.h>
#include <linux/futex.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif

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
    uint32_t seen = 0;
    if (!atomic_compare_exchange_strong_explicit(&ev->state, &seen, 2, memory_order_acquire, memory_order_acquire)
        && seen == 1) {
        return;
    }
    while (atomic_load_explicit(&ev->state, memory_order_acquire) == 2) {
        sleep_while_two(&ev->state);
    }
}

void lus_ring_bell(struct bell *ev) {
    uint32_t old = atomic_exchange_explicit(&ev->state, 1, memory_order_release);
    if (old == 2 && ev->waiter == 0) {
        wake_all(&ev->state);
    }
}
