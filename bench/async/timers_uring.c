/* timers over io_uring: the program of timers_evented.c, whose loop
   waits on the ring instead of epoll. */
#define POLLER "poller_uring.h"
#include "timers_evented.c"
