/* pingpong over io_uring: the program of pingpong_evented.c, whose loop
   waits on the ring instead of epoll. */
#define POLLER "poller_uring.h"
#include "pingpong_evented.c"
