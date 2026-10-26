// search.c
// Binary search: ten million searches in a sorted block of 65,536 numbers,
// as search.lus.

#include "bench.h"

static uint64_t find(const uint64_t *values, uint64_t count, uint64_t key) {
    uint64_t lower = 0;
    uint64_t upper = count;
    while (lower < upper) {
        uint64_t mid = lower + (upper - lower) / 2;
        if (values[mid] < key) {
            lower = mid + 1;
        } else {
            upper = mid;
        }
    }
    return lower;
}

int main(void) {
    uint64_t count = 65536;
    uint64_t searches = 10000000;
    uint64_t *values = malloc(count * sizeof *values);
    if (values == NULL) {
        return 1;
    }
    for (uint64_t i = 0; i < count; i++) {
        values[i] = 3 * i + 1;
    }
    uint64_t x = 1;
    uint64_t total = 0;
    for (uint64_t k = 0; k < searches; k++) {
        x = next(x);
        total += find(values, count, (x >> 33) % 196610);
    }
    free(values);
    print_hex(total);
    return 0;
}
