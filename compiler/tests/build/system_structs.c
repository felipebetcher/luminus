/* What `system_structs/main.lus` declares as records, checked against the
   structs of the system's headers: their layout here, and each field the
   program hands over. */
#include <netinet/in.h>
#include <poll.h>
#include <stddef.h>
#include <stdint.h>
#include <time.h>

_Static_assert(sizeof(struct timespec) == 16, "timespec");
_Static_assert(offsetof(struct timespec, tv_nsec) == 8, "tv_nsec");
_Static_assert(sizeof(struct pollfd) == 8, "pollfd");
_Static_assert(offsetof(struct pollfd, events) == 4, "events");
_Static_assert(offsetof(struct pollfd, revents) == 6, "revents");
_Static_assert(sizeof(struct sockaddr_in) == 16, "sockaddr_in");
_Static_assert(offsetof(struct sockaddr_in, sin_port) == 2, "sin_port");
_Static_assert(offsetof(struct sockaddr_in, sin_addr) == 4, "sin_addr");
_Static_assert(offsetof(struct sockaddr_in, sin_zero) == 8, "sin_zero");

int32_t time_is(struct timespec time) {
    return time.tv_sec == 5 && time.tv_nsec == 7;
}

int32_t watched_is(struct pollfd watched) {
    return watched.fd == 1 && watched.events == POLLOUT && watched.revents == 0;
}

int32_t address_is(struct sockaddr_in address) {
#ifdef __APPLE__
    if (address.sin_len != sizeof address) {
        return 0;
    }
#endif
    return address.sin_family == AF_INET && address.sin_port == htons(80) &&
           address.sin_addr.s_addr == htonl(INADDR_LOOPBACK);
}

struct timespec time_of(void) {
    struct timespec time = {.tv_sec = 5, .tv_nsec = 7};
    return time;
}
