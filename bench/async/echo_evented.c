/* echo on one thread over an event loop. The listener and each connection
   are state machines over the run queue; a connection is malloc'd when it
   is accepted and freed when it closes. Sockets are non-blocking and
   registered edge-triggered with kqueue (macOS) or epoll (Linux), as tokio
   registers them: readiness only queues the task, and the task reads or
   writes until the call would block. A task already queued is not queued
   again. Write readiness is asked for only after a write would block.
   The listener accepts 50 connections, at most 64 alive; after the 50th
   closes the program prints its line and ends. */
#include "bench_async.h"

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <sys/socket.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <sys/event.h>
#else
#include <sys/epoll.h>
#endif

#define CONNS 50u
#define WINDOW 64u
#define REQ 32u
#define EVENT_INTERVAL 61u

enum { LISTEN, CONN_READ, CONN_WRITE };

/* What both kinds of task start with: the run queue link, and whether the
   task is in the queue, so a burst of events queues it once. */
struct etask {
    struct task h;
    int fd;
    int queued;
};

struct listener {
    struct etask e;
    unsigned accepted, live, served;
    int parked;
};

struct conn {
    struct etask e;
    struct listener *l;
    uint32_t off;
    int want_write;
    char buf[REQ];
};

static struct rq rq;
static int poll_fd;

static void wake(struct etask *t) {
    if (!t->queued) {
        t->queued = 1;
        rq_push(&rq, &t->h);
    }
}

static void poll_open(void) {
#if defined(__APPLE__)
    poll_fd = kqueue();
#else
    poll_fd = epoll_create1(0);
#endif
    if (poll_fd < 0) {
        perror("poller");
        exit(1);
    }
}

/* Registers `t->fd` for read readiness, edge-triggered. */
static void poll_add(struct etask *t) {
#if defined(__APPLE__)
    struct kevent ev;
    EV_SET(&ev, t->fd, EVFILT_READ, EV_ADD | EV_CLEAR, 0, 0, t);
    int r = kevent(poll_fd, &ev, 1, NULL, 0, NULL);
#else
    struct epoll_event ev = {.events = EPOLLIN | EPOLLET, .data.ptr = t};
    int r = epoll_ctl(poll_fd, EPOLL_CTL_ADD, t->fd, &ev);
#endif
    if (r < 0) {
        perror("poll_add");
        exit(1);
    }
}

/* Asks for write readiness on `t->fd` (on), or stops asking (off). */
static void poll_want_write(struct etask *t, int on) {
#if defined(__APPLE__)
    struct kevent ev;
    EV_SET(&ev, t->fd, EVFILT_WRITE, on ? EV_ADD | EV_CLEAR : EV_DELETE, 0, 0, t);
    int r = kevent(poll_fd, &ev, 1, NULL, 0, NULL);
#else
    struct epoll_event ev = {.events = EPOLLIN | EPOLLET | (on ? EPOLLOUT : 0), .data.ptr = t};
    int r = epoll_ctl(poll_fd, EPOLL_CTL_MOD, t->fd, &ev);
#endif
    if (r < 0) {
        perror("poll_want_write");
        exit(1);
    }
}

/* Waits up to `timeout_ns` (-1: no limit) and queues every task found ready. */
static void poll_wait(int64_t timeout_ns) {
#if defined(__APPLE__)
    struct kevent ev[64];
    struct timespec ts = {(time_t)(timeout_ns / 1000000000), (long)(timeout_ns % 1000000000)};
    int n = kevent(poll_fd, NULL, 0, ev, 64, timeout_ns < 0 ? NULL : &ts);
    for (int i = 0; i < n; i++) {
        wake(ev[i].udata);
    }
#else
    struct epoll_event ev[64];
    int ms = timeout_ns < 0 ? -1 : (int)((timeout_ns + 999999) / 1000000);
    int n = epoll_wait(poll_fd, ev, 64, ms);
    for (int i = 0; i < n; i++) {
        wake(ev[i].data.ptr);
    }
#endif
}

static void set_nonblocking(int fd) {
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
}

static void fail(const char *what) {
    perror(what);
    exit(1);
}

/* Accepts until the listen queue is empty, the window is full, or all 50
   are in. A new connection is queued at once: its first request may have
   come before it was registered. */
static void run_listener(struct listener *l) {
    while (l->accepted < CONNS) {
        if (l->live == WINDOW) {
            l->parked = 1;
            return;
        }
        int fd = accept(l->e.fd, NULL, NULL);
        if (fd < 0) {
            if (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR) {
                return;
            }
            fail("accept");
        }
        set_nonblocking(fd);
        struct conn *c = malloc(sizeof *c);
        c->e.h.state = CONN_READ;
        c->e.fd = fd;
        c->e.queued = 0;
        c->l = l;
        c->off = 0;
        c->want_write = 0;
        l->accepted++;
        l->live++;
        poll_add(&c->e);
        wake(&c->e);
        if (l->accepted == CONNS) {
            close(l->e.fd);
        }
    }
}

static void conn_close(struct conn *c) {
    struct listener *l = c->l;
    close(c->e.fd);
    free(c);
    l->live--;
    l->served++;
    if (l->parked) {
        l->parked = 0;
        wake(&l->e);
    }
}

/* Reads until a request is in, writes it back, and so on until the call
   would block (wait for the next edge) or the peer closes. */
static void run_conn(struct conn *c) {
    for (;;) {
        if (c->e.h.state == CONN_READ) {
            ssize_t n = read(c->e.fd, c->buf + c->off, REQ - c->off);
            if (n > 0) {
                c->off += (uint32_t)n;
                if (c->off == REQ) {
                    c->off = 0;
                    c->e.h.state = CONN_WRITE;
                }
            } else if (n == 0) {
                conn_close(c);
                return;
            } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
                return;
            } else if (errno != EINTR) {
                fail("read");
            }
        } else {
            ssize_t n = write(c->e.fd, c->buf + c->off, REQ - c->off);
            if (n >= 0) {
                c->off += (uint32_t)n;
                if (c->off == REQ) {
                    c->off = 0;
                    c->e.h.state = CONN_READ;
                    if (c->want_write) {
                        c->want_write = 0;
                        poll_want_write(&c->e, 0);
                    }
                }
            } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
                if (!c->want_write) {
                    c->want_write = 1;
                    poll_want_write(&c->e, 1);
                }
                return;
            } else if (errno == EPIPE || errno == ECONNRESET) {
                conn_close(c);
                return;
            } else if (errno != EINTR) {
                fail("write");
            }
        }
    }
}

static int listen_on(void) {
    const char *p = getenv("ECHO_PORT");
    int port = p ? atoi(p) : 47001;
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) {
        fail("socket");
    }
    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons((uint16_t)port)};
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (bind(fd, (struct sockaddr *)&a, sizeof a) < 0) {
        fail("bind");
    }
    if (listen(fd, 128) < 0) {
        fail("listen");
    }
    set_nonblocking(fd);
    return fd;
}

int main(void) {
    report_task_bytes(sizeof(struct conn));
    signal(SIGPIPE, SIG_IGN);
    poll_open();
    struct listener l = {.e.h.state = LISTEN, .e.fd = listen_on()};
    poll_add(&l.e);
    wake(&l.e);
    unsigned tick = 0;
    while (l.served < CONNS) {
        struct task *t = rq_pop(&rq);
        if (!t) {
            poll_wait(-1);
            continue;
        }
        if (++tick == EVENT_INTERVAL) {
            tick = 0;
            poll_wait(0);
        }
        ((struct etask *)t)->queued = 0;
        if (t->state == LISTEN) {
            run_listener(&l);
        } else {
            run_conn((struct conn *)t);
        }
    }
    puts("echo: 50 connections served");
    return 0;
}
