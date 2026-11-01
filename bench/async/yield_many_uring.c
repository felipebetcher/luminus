/* yield_many over io_uring: the program of yield_many_evented.c, whose loop
   waits on the ring instead of epoll. */
#define POLLER "poller_uring.h"
#include "yield_many_evented.c"
