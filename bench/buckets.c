// buckets.c
// Counting: 2,000 passes over 65,536 keys, as buckets.lus. Every width is a
// power of two, so the remainder by it is a mask.

#include "bench.h"

static void count_by(const uint64_t *keys, uint64_t count, uint64_t *counters, uint64_t width) {
    for (uint64_t i = 0; i < count; i++) {
        counters[keys[i] & (width - 1)] += 1;
    }
}

int main(void) {
    uint64_t count = 65536;
    uint64_t tables = 64;
    uint64_t passes = 2000;
    uint64_t *keys = malloc(count * sizeof *keys);
    uint64_t *table = malloc(tables * sizeof *table);
    uint64_t *counters = malloc(2048 * sizeof *counters);
    if (keys == NULL || table == NULL || counters == NULL) {
        return 1;
    }
    random_u64(keys, count, 1);
    uint64_t x = 2;
    for (uint64_t i = 0; i < tables; i++) {
        x = next(x);
        table[i] = (uint64_t)256 << (x >> 62);
    }
    for (uint64_t i = 0; i < 2048; i++) {
        counters[i] = 0;
    }
    uint64_t total = 0;
    for (uint64_t r = 0; r < passes; r++) {
        count_by(keys, count, counters, table[r % tables]);
        total += counters[r * 7 % 2048];
    }
    free(keys);
    free(table);
    free(counters);
    print_hex(total);
    return 0;
}
