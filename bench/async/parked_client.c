/* The client of the parked servers: `parked_client PORT CONNS`. It opens
   CONNS connections to 127.0.0.1:PORT, retrying for 5 s while the server
   starts, and sends nothing until every one is open, so every task of the
   server waits on its read at once. Then it sends 32 bytes on each, and
   waits for the server to close each. */
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

static int open_one(int port) {
    struct sockaddr_in to;
    memset(&to, 0, sizeof to);
    to.sin_family = AF_INET;
    to.sin_port = htons((unsigned short)port);
    to.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    for (int tries = 0; tries < 500; tries++) {
        int fd = socket(AF_INET, SOCK_STREAM, 0);
        if (fd < 0) return -1;
        if (connect(fd, (struct sockaddr *)&to, sizeof to) == 0) return fd;
        close(fd);
        struct timespec pause = {0, 10000000};
        nanosleep(&pause, NULL);
    }
    return -1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: parked_client PORT CONNS\n");
        return 2;
    }
    int port = atoi(argv[1]);
    int conns = atoi(argv[2]);
    struct rlimit lim;
    if (getrlimit(RLIMIT_NOFILE, &lim) == 0) {
        lim.rlim_cur = lim.rlim_max;
        setrlimit(RLIMIT_NOFILE, &lim);
    }
    int *fds = calloc((size_t)conns, sizeof *fds);
    if (fds == NULL) return 1;
    for (int k = 0; k < conns; k++) {
        fds[k] = open_one(port);
        if (fds[k] < 0) {
            fprintf(stderr, "parked_client: connection %d: %s\n", k, strerror(errno));
            return 1;
        }
    }
    fprintf(stderr, "parked_client: %d open\n", conns);
    char out[32];
    memset(out, 'x', sizeof out);
    for (int k = 0; k < conns; k++) {
        if (write(fds[k], out, sizeof out) != (ssize_t)sizeof out) {
            fprintf(stderr, "parked_client: write %d: %s\n", k, strerror(errno));
            return 1;
        }
    }
    fprintf(stderr, "parked_client: %d sent\n", conns);
    int closed = 0;
    for (int k = 0; k < conns; k++) {
        char in[64];
        while (read(fds[k], in, sizeof in) > 0) {
        }
        close(fds[k]);
        closed++;
    }
    printf("parked_client: %d closed\n", closed);
    return 0;
}
