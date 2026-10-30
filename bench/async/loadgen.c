/* The load generator of the echo servers: `loadgen PORT CONNS RATE SECONDS`.
   It opens CONNS connections to 127.0.0.1:PORT, retrying for 5 s while the
   server starts, and sends RATE*SECONDS requests of 32 bytes on an open-loop
   schedule: request k is due at t0 + k/RATE and goes to connection
   k % CONNS, which has at most one request in flight. Latency runs from the
   scheduled time, not the send time, so a server that stalls is charged for
   the requests that queued behind the stall (wrk2's correction of
   coordinated omission). One thread drives every connection with poll().
   poll() counts in milliseconds, so when the next send is less than about
   a millisecond away the loop polls with a zero timeout instead of
   sleeping past it. */
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#define REQ 32u
#define MS 1000000u

struct cn {
    int fd;
    int busy;
    uint64_t k;
    uint32_t sent, got;
    char out[REQ], in[REQ];
};

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

static uint64_t t0, rate, total, conns;
static uint64_t *lat;
static uint64_t nlat, errors, open_conns;

static uint64_t due(uint64_t k) {
    return t0 + k * 1000000000u / rate;
}

static int connect_to(int port, uint64_t until) {
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons((uint16_t)port)};
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    for (;;) {
        int fd = socket(AF_INET, SOCK_STREAM, 0);
        if (fd < 0) {
            perror("socket");
            exit(1);
        }
        if (connect(fd, (struct sockaddr *)&a, sizeof a) == 0) {
            int one = 1;
            setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
            fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
            return fd;
        }
        close(fd);
        if (now_ns() > until) {
            perror("connect");
            exit(1);
        }
        struct timespec ts = {0, 10 * MS};
        nanosleep(&ts, NULL);
    }
}

/* The connection broke: its request in flight and all it had left are lost. */
static void drop(struct cn *c) {
    close(c->fd);
    c->fd = -1;
    errors += (total - c->k + conns - 1) / conns;
    c->busy = 0;
    c->k = total;
    open_conns--;
}

static void send_rest(struct cn *c) {
    while (c->sent < REQ) {
        ssize_t n = write(c->fd, c->out + c->sent, REQ - c->sent);
        if (n > 0) {
            c->sent += (uint32_t)n;
        } else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
            return;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            drop(c);
            return;
        }
    }
}

static void start(struct cn *c) {
    for (uint32_t i = 0; i < REQ - 1; i++) {
        c->out[i] = (char)('a' + (c->k + i) % 26);
    }
    c->out[REQ - 1] = '\n';
    c->busy = 1;
    c->sent = 0;
    c->got = 0;
    send_rest(c);
}

static void receive(struct cn *c) {
    for (;;) {
        ssize_t n = read(c->fd, c->in + c->got, REQ - c->got);
        if (n > 0) {
            c->got += (uint32_t)n;
            if (c->got < REQ) {
                continue;
            }
            if (c->sent == REQ && memcmp(c->in, c->out, REQ) == 0) {
                lat[nlat++] = now_ns() - due(c->k);
            } else {
                errors++;
            }
            c->busy = 0;
            c->k += conns;
            if (c->k >= total) {
                open_conns--;
            }
            return;
        } else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
            return;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            drop(c);
            return;
        }
    }
}

static int by_value(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

/* Nearest rank: the smallest latency with at least per_mille/1000 of all
   latencies at or below it. */
static uint64_t rank_us(uint64_t per_mille) {
    if (nlat == 0) {
        return 0;
    }
    uint64_t i = (nlat * per_mille + 999) / 1000;
    return lat[i ? i - 1 : 0] / 1000;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: loadgen PORT CONNS RATE SECONDS\n");
        return 2;
    }
    int port = atoi(argv[1]);
    conns = strtoull(argv[2], NULL, 10);
    rate = strtoull(argv[3], NULL, 10);
    total = rate * strtoull(argv[4], NULL, 10);
    if (conns == 0 || rate == 0) {
        fprintf(stderr, "loadgen: CONNS and RATE must be positive\n");
        return 2;
    }
    signal(SIGPIPE, SIG_IGN);
    struct cn *cs = calloc(conns, sizeof *cs);
    struct pollfd *pf = malloc(conns * sizeof *pf);
    struct cn **pc = malloc(conns * sizeof *pc);
    lat = malloc((total ? total : 1) * sizeof *lat);
    uint64_t until = now_ns() + 5000u * MS;
    for (uint64_t i = 0; i < conns; i++) {
        cs[i].fd = connect_to(port, until);
        cs[i].k = i;
        if (i < total) {
            open_conns++;
        }
    }
    t0 = now_ns();
    while (open_conns > 0) {
        uint64_t now = now_ns();
        uint64_t next = UINT64_MAX;
        nfds_t n = 0;
        for (uint64_t i = 0; i < conns; i++) {
            struct cn *c = &cs[i];
            if (c->fd >= 0 && !c->busy && c->k < total) {
                uint64_t at = due(c->k);
                if (at <= now) {
                    start(c);
                } else if (at < next) {
                    next = at;
                }
            }
            if (c->fd >= 0 && c->busy) {
                pf[n] = (struct pollfd){c->fd, (short)(POLLIN | (c->sent < REQ ? POLLOUT : 0)), 0};
                pc[n++] = c;
            }
        }
        int timeout = -1;
        if (next != UINT64_MAX) {
            uint64_t d = next - now;
            timeout = d < 2 * MS ? 0 : (int)(d / MS - 1);
        }
        if (n == 0 && timeout == 0) {
            continue;
        }
        if (poll(pf, n, timeout) <= 0) {
            continue;
        }
        for (nfds_t i = 0; i < n; i++) {
            struct cn *c = pc[i];
            if (pf[i].revents & POLLOUT && c->fd >= 0 && c->sent < REQ) {
                send_rest(c);
            }
            if (pf[i].revents & (POLLIN | POLLHUP | POLLERR) && c->fd >= 0) {
                receive(c);
            }
        }
    }
    for (uint64_t i = 0; i < conns; i++) {
        if (cs[i].fd >= 0) {
            close(cs[i].fd);
        }
    }
    qsort(lat, nlat, sizeof *lat, by_value);
    printf("requests %llu\n", (unsigned long long)nlat);
    printf("p50_us %llu\n", (unsigned long long)rank_us(500));
    printf("p90_us %llu\n", (unsigned long long)rank_us(900));
    printf("p99_us %llu\n", (unsigned long long)rank_us(990));
    printf("p999_us %llu\n", (unsigned long long)rank_us(999));
    printf("max_us %llu\n", (unsigned long long)(nlat ? lat[nlat - 1] / 1000 : 0));
    printf("errors %llu\n", (unsigned long long)errors);
    return 0;
}
