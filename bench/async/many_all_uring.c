/* many_all over io_uring: the program of many_all_evented.c, whose loop
   waits on the ring instead of epoll. */
#define POLLER "poller_uring.h"
#include "many_all_evented.c"
