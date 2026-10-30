/* The wait of a C event loop over io_uring, by liburing, in place of
   poller.h. The programs that include it make no request of the ring: a
   sleep and a yield are deadlines of their loop, so the ring only waits,
   with the deadline as its timeout, as the ring driver of Luminus does. */
#include <liburing.h>
#include <stdint.h>
#include <stdlib.h>

static struct io_uring poller_ring;

static void poller_open(void) {
    if (io_uring_queue_init(64, &poller_ring, 0) < 0) {
        exit(1);
    }
}

/* Waits for a completion or `timeout_ns` nanoseconds; -1 waits with no
   timeout, 0 only looks. */
static void poller_wait(int64_t timeout_ns) {
    struct io_uring_cqe *cqe;
    if (timeout_ns == 0) {
        if (io_uring_peek_cqe(&poller_ring, &cqe) == 0) {
            io_uring_cqe_seen(&poller_ring, cqe);
        }
        return;
    }
    if (timeout_ns < 0) {
        if (io_uring_wait_cqe(&poller_ring, &cqe) == 0) {
            io_uring_cqe_seen(&poller_ring, cqe);
        }
        return;
    }
    struct __kernel_timespec span = {
        .tv_sec = timeout_ns / 1000000000,
        .tv_nsec = timeout_ns % 1000000000,
    };
    if (io_uring_wait_cqe_timeout(&poller_ring, &cqe, &span) == 0) {
        io_uring_cqe_seen(&poller_ring, cqe);
    }
}

static void poller_close(void) {
    io_uring_queue_exit(&poller_ring);
}
