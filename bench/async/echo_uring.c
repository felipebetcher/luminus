/* The echo server over io_uring, by liburing: each accept, read, write and
   close is an entry of the ring, and the loop waits only for completions.
   It listens on 127.0.0.1 at the port ECHO_PORT names (47001 by default),
   takes `conns` connections, and echoes each request of 32 bytes on its
   connection until the client closes it; then it closes its side. */
#include <arpa/inet.h>
#include <liburing.h>
#include <netinet/in.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <unistd.h>

enum { conns = 50, room = 64, request = 32 };

enum op { op_accept, op_read, op_write, op_close };

struct conn {
    int fd;
    int have;
    int sent;
    char buf[request];
};

static struct io_uring ring;
static struct conn table[room];
static int free_slots[room];
static int free_count;

static struct io_uring_sqe *entry(void) {
    struct io_uring_sqe *sqe = io_uring_get_sqe(&ring);
    if (!sqe) {
        io_uring_submit(&ring);
        sqe = io_uring_get_sqe(&ring);
    }
    return sqe;
}

static void ask(enum op op, int slot, struct io_uring_sqe *sqe) {
    io_uring_sqe_set_data64(sqe, ((uint64_t)slot << 8) | op);
}

static void read_more(int slot) {
    struct conn *c = &table[slot];
    struct io_uring_sqe *sqe = entry();
    io_uring_prep_recv(sqe, c->fd, c->buf + c->have, request - c->have, 0);
    ask(op_read, slot, sqe);
}

static void write_rest(int slot) {
    struct conn *c = &table[slot];
    struct io_uring_sqe *sqe = entry();
    io_uring_prep_send(sqe, c->fd, c->buf + c->sent, request - c->sent, 0);
    ask(op_write, slot, sqe);
}

static void accept_one(int listener) {
    struct io_uring_sqe *sqe = entry();
    io_uring_prep_accept(sqe, listener, NULL, NULL, 0);
    ask(op_accept, 0, sqe);
}

int main(void) {
    const char *port = getenv("ECHO_PORT");
    int listener = socket(AF_INET, SOCK_STREAM, 0);
    int one = 1;
    setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    struct sockaddr_in at = {
        .sin_family = AF_INET,
        .sin_port = htons(port ? atoi(port) : 47001),
        .sin_addr.s_addr = htonl(INADDR_LOOPBACK),
    };
    if (bind(listener, (struct sockaddr *)&at, sizeof at) < 0 || listen(listener, 128) < 0) {
        perror("echo");
        return 1;
    }
    if (io_uring_queue_init(256, &ring, 0) < 0) {
        return 1;
    }
    for (int i = 0; i < room; i++) {
        free_slots[free_count++] = room - 1 - i;
    }
    int accepted = 0;
    int closed = 0;
    accept_one(listener);
    while (closed < conns) {
        struct io_uring_cqe *cqe;
        if (io_uring_submit_and_wait(&ring, 1) < 0) {
            return 1;
        }
        unsigned head;
        unsigned seen = 0;
        io_uring_for_each_cqe(&ring, head, cqe) {
            seen++;
            uint64_t data = io_uring_cqe_get_data64(cqe);
            int slot = (int)(data >> 8);
            int res = cqe->res;
            struct conn *c = &table[slot];
            switch ((enum op)(data & 0xff)) {
            case op_accept:
                if (res < 0) {
                    return 1;
                }
                slot = free_slots[--free_count];
                table[slot] = (struct conn){.fd = res};
                read_more(slot);
                if (++accepted < conns) {
                    accept_one(listener);
                }
                break;
            case op_read:
                if (res <= 0) {
                    struct io_uring_sqe *sqe = entry();
                    io_uring_prep_close(sqe, c->fd);
                    ask(op_close, slot, sqe);
                    break;
                }
                c->have += res;
                if (c->have < request) {
                    read_more(slot);
                } else {
                    c->sent = 0;
                    write_rest(slot);
                }
                break;
            case op_write:
                if (res < 0) {
                    return 1;
                }
                c->sent += res;
                if (c->sent < request) {
                    write_rest(slot);
                } else {
                    c->have = 0;
                    read_more(slot);
                }
                break;
            case op_close:
                free_slots[free_count++] = slot;
                closed++;
                break;
            }
        }
        io_uring_cq_advance(&ring, seen);
    }
    close(listener);
    io_uring_queue_exit(&ring);
    puts("echo: 50 connections served");
    return 0;
}
