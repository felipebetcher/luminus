// windows.c
// Window sums: 2,000 passes over 4,096 windows of 64 numbers each, as
// windows.lus. Offsets and indices are 32-bit words.

#include "bench.h"

static uint64_t sums(const uint64_t *values, uint32_t width, const uint32_t *table, uint64_t count) {
    uint64_t total = 0;
    for (uint64_t j = 0; j < count; j++) {
        uint32_t start = table[j];
        uint64_t sum = 0;
        for (uint32_t i = 0; i < width; i++) {
            sum += values[start + i];
        }
        total += sum;
    }
    return total;
}

int main(void) {
    uint64_t size = 65536;
    uint64_t count = 4096;
    uint64_t passes = 2000;
    uint32_t width = 64;
    uint64_t *values = malloc(size * sizeof *values);
    uint32_t *table = malloc(count * sizeof *table);
    if (values == NULL || table == NULL) {
        return 1;
    }
    random_u64(values, size, 1);
    uint64_t x = 2;
    for (uint64_t i = 0; i < count; i++) {
        x = next(x);
        table[i] = (uint32_t)((x >> 33) % (size - width));
    }
    uint64_t total = 0;
    for (uint64_t r = 0; r < passes; r++) {
        total += sums(values, width, table, count);
        values[r % size] += r;
    }
    free(values);
    free(table);
    print_hex(total);
    return 0;
}
