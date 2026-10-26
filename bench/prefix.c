// prefix.c
// Prefix sums: 12,000 passes over a block of 65,536 words of 32 bits, as
// prefix.lus.

#include "bench.h"

static void prefix(uint64_t *sums, const uint32_t *values, uint64_t count) {
    uint64_t total = 0;
    for (uint64_t i = 0; i < count; i++) {
        total += values[i];
        sums[i] = total;
    }
}

int main(void) {
    uint64_t count = 65536;
    uint64_t passes = 12000;
    uint32_t *values = malloc(count * sizeof *values);
    uint64_t *sums = malloc(count * sizeof *sums);
    if (values == NULL || sums == NULL) {
        return 1;
    }
    random_u32(values, count, 1);
    random_u64(sums, count, 2);
    uint64_t total = 0;
    for (uint64_t r = 0; r < passes; r++) {
        prefix(sums, values, count);
        uint64_t at = r * 7919 % count;
        total ^= sums[at];
        values[at] = (uint32_t)r;
    }
    free(values);
    free(sums);
    print_hex(total);
    return 0;
}
