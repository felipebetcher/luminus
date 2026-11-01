/* prodcons over io_uring: the program of prodcons_evented.c, whose loop
   waits on the ring instead of epoll. */
#define POLLER "poller_uring.h"
#include "prodcons_evented.c"
