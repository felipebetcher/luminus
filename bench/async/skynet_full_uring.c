/* skynet_full over io_uring: the program of skynet_full_evented.c, whose loop
   waits on the ring instead of epoll. */
#define POLLER "poller_uring.h"
#include "skynet_full_evented.c"
