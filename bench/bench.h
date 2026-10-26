// bench.h
// What the C programs share: the generator of data.lus, and the report of
// report.lus, which prints the result as sixteen hex digits, one to a line.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static inline uint64_t next(uint64_t x) {
    return x * 6364136223846793005u + 1442695040888963407u;
}

static void random_u64(uint64_t *values, uint64_t count, uint64_t seed) {
    uint64_t x = seed;
    for (uint64_t i = 0; i < count; i++) {
        x = next(x);
        values[i] = x;
    }
}

static void random_u8(uint8_t *values, uint64_t count, uint64_t seed) {
    uint64_t x = seed;
    for (uint64_t i = 0; i < count; i++) {
        x = next(x);
        values[i] = (uint8_t)(x >> 56);
    }
}

static void random_u32(uint32_t *values, uint64_t count, uint64_t seed) {
    uint64_t x = seed;
    for (uint64_t i = 0; i < count; i++) {
        x = next(x);
        values[i] = (uint32_t)(x >> 32);
    }
}

static void print_hex(uint64_t value) {
    static const char *const digits[16] = {"0", "1", "2", "3", "4", "5", "6", "7",
                                           "8", "9", "a", "b", "c", "d", "e", "f"};
    for (int k = 0; k < 16; k++) {
        puts(digits[(value >> (60 - 4 * k)) % 16]);
    }
}
