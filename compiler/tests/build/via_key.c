/* The C side of `via_key/main.lus`: `flip` gives `.up`, tag 0, and `.down`,
   tag 1, in turn, so two calls that run give two values. */
#include <stdint.h>

uint64_t flip(uint64_t n) {
    static uint64_t calls;
    calls += n;
    return calls % 2 == 1 ? 0 : 1;
}
