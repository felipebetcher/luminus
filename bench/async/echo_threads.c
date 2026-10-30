/* echo with one pthread per connection and blocking I/O. The main thread
   accepts 50 connections; each gets a malloc'd argument holding its socket
   and its request buffer, freed by its thread, and a thread with its own
   stack besides. The thread reads until 32 bytes are in, writes them back,
   and closes at EOF. 50 connections never exceed the window of 64 alive,
   so the accept loop needs no seat count. The main thread joins all 50. */
#include "bench_async.h"

#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <signal.h>
#include <sys/socket.h>
#include <unistd.h>

#define CONNS 50u
#define REQ 32u

struct conn {
    int fd;
    char buf[REQ];
};

static void *serve(void *arg) {
    struct conn *c = arg;
    for (;;) {
        uint32_t off = 0;
        while (off < REQ) {
            ssize_t n = read(c->fd, c->buf + off, REQ - off);
            if (n > 0) {
                off += (uint32_t)n;
            } else if (n == 0 || errno != EINTR) {
                goto done;
            }
        }
        off = 0;
        while (off < REQ) {
            ssize_t n = write(c->fd, c->buf + off, REQ - off);
            if (n >= 0) {
                off += (uint32_t)n;
            } else if (errno != EINTR) {
                goto done;
            }
        }
    }
done:
    close(c->fd);
    free(c);
    return NULL;
}

static void fail(const char *what) {
    perror(what);
    exit(1);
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
    return fd;
}

int main(void) {
    report_task_bytes(sizeof(struct conn));
    signal(SIGPIPE, SIG_IGN);
    int lfd = listen_on();
    pthread_t th[CONNS];
    for (unsigned i = 0; i < CONNS; i++) {
        int fd = accept(lfd, NULL, NULL);
        if (fd < 0) {
            if (errno == EINTR) {
                i--;
                continue;
            }
            fail("accept");
        }
        struct conn *c = malloc(sizeof *c);
        c->fd = fd;
        if (pthread_create(&th[i], NULL, serve, c) != 0) {
            fail("pthread_create");
        }
    }
    close(lfd);
    for (unsigned i = 0; i < CONNS; i++) {
        pthread_join(th[i], NULL);
    }
    puts("echo: 50 connections served");
    return 0;
}
