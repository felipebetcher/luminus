/* How deep the cycle goes: deep enough that a call that used the stack
   would overflow it. */
#include <stdint.h>

uint64_t seed(void) { return 10000000; }
