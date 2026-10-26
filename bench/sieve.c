// sieve.c
// The sieve of Eratosthenes over the numbers below 2^21, 150 times, as
// sieve.lus.

#include "bench.h"

static uint64_t sieve(uint8_t *flags, uint64_t count) {
    for (uint64_t i = 0; i < count; i++) {
        flags[i] = 1;
    }
    for (uint64_t i = 2; i * i < count; i++) {
        if (flags[i] == 1) {
            for (uint64_t j = i * i; j < count; j += i) {
                flags[j] = 0;
            }
        }
    }
    uint64_t primes = 0;
    for (uint64_t i = 2; i < count; i++) {
        if (flags[i] == 1) {
            primes++;
        }
    }
    return primes;
}

int main(void) {
    uint64_t count = 2097152;
    uint64_t passes = 150;
    uint8_t *flags = malloc(count);
    if (flags == NULL) {
        return 1;
    }
    random_u8(flags, count, 1);
    uint64_t total = 0;
    for (uint64_t r = 0; r < passes; r++) {
        total += sieve(flags, count);
    }
    free(flags);
    print_hex(total);
    return 0;
}
