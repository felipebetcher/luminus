/* The OS poller under the evented loops: kqueue on macOS, epoll elsewhere.
   The programs that include it do no I/O, so no wait returns an event; the
   loop blocks here until its earliest deadline when the run queue is empty
   and polls with a zero timeout between passes over the queue, which is
   what an evented runtime pays. epoll_wait counts in milliseconds, so on
   Linux a timerfd in the set carries a timeout at nanosecond resolution. */
#ifndef POLLER_H
#define POLLER_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <sys/event.h>
#else
#include <sys/epoll.h>
#include <sys/timerfd.h>
#endif

static int poller_fd;

#if defined(__APPLE__)

static void poller_open(void) {
    poller_fd = kqueue();
    if (poller_fd < 0) {
        perror("kqueue");
        exit(1);
    }
}

/* Waits up to `timeout_ns`: -1 blocks with no timeout, 0 polls. */
static void poller_wait(int64_t timeout_ns) {
    struct kevent ev[64];
    struct timespec ts = {(time_t)(timeout_ns / 1000000000), (long)(timeout_ns % 1000000000)};
    kevent(poller_fd, NULL, 0, ev, 64, timeout_ns < 0 ? NULL : &ts);
}

#else

static int poller_timer;

static void poller_open(void) {
    poller_fd = epoll_create1(EPOLL_CLOEXEC);
    poller_timer = timerfd_create(CLOCK_MONOTONIC, TFD_NONBLOCK | TFD_CLOEXEC);
    struct epoll_event e = {.events = EPOLLIN, .data.fd = poller_timer};
    if (poller_fd < 0 || poller_timer < 0 || epoll_ctl(poller_fd, EPOLL_CTL_ADD, poller_timer, &e) < 0) {
        perror("epoll");
        exit(1);
    }
}

/* Waits up to `timeout_ns`: -1 blocks with no timeout, 0 polls. */
static void poller_wait(int64_t timeout_ns) {
    if (timeout_ns > 0) {
        struct itimerspec its = {{0, 0}, {(time_t)(timeout_ns / 1000000000), (long)(timeout_ns % 1000000000)}};
        timerfd_settime(poller_timer, 0, &its, NULL);
    }
    struct epoll_event ev[64];
    int n = epoll_wait(poller_fd, ev, 64, timeout_ns == 0 ? 0 : -1);
    for (int i = 0; i < n; i++) {
        if (ev[i].data.fd == poller_timer) {
            uint64_t ticks;
            if (read(poller_timer, &ticks, sizeof ticks) < 0) {
                /* Already drained: nothing to do. */
            }
        }
    }
}

#endif

static void poller_close(void) {
#if !defined(__APPLE__)
    close(poller_timer);
#endif
    close(poller_fd);
}

#endif
