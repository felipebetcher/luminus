/* many over io_uring: the program of many_evented.c, whose loop
   waits on the ring instead of epoll. */
#define POLLER "poller_uring.h"
#include "many_evented.c"
