/* The two C functions behind the bells of `std/driver.lus`, which the
   program links: `lus_wait_event` returns once the count of the bell is
   not zero, and `lus_wake_event` adds one to it and wakes every waiter.
   A Bell is two words, `count` then `waiter`; the futex of each machine
   waits on the low half of `count`, the first four bytes on both. */
#include <stdatomic.h>
#include <stdint.h>

struct bell {
    _Atomic uint64_t count;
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

void lus_wait_event(struct bell *ev) {
    while (atomic_load_explicit(&ev->count, memory_order_acquire) == 0) {
#if defined(__APPLE__)
        __ulock_wait(COMPARE_AND_WAIT, (void *)&ev->count, 0, 0);
#else
        syscall(SYS_futex, (uint32_t *)&ev->count, FUTEX_WAIT_PRIVATE, 0, NULL, NULL, 0);
#endif
    }
}

void lus_wake_event(struct bell *ev) {
    atomic_fetch_add_explicit(&ev->count, 1, memory_order_release);
#if defined(__APPLE__)
    __ulock_wake(COMPARE_AND_WAIT | WAKE_ALL, (void *)&ev->count, 0);
#else
    syscall(SYS_futex, (uint32_t *)&ev->count, FUTEX_WAKE_PRIVATE, INT_MAX, NULL, NULL, 0);
#endif
}
