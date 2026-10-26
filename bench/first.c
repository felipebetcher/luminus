// first.c
// Linear search: 200,000 searches in an unsorted block of 4,096 numbers, as
// first.lus.

#include "bench.h"

static uint64_t first(const uint64_t *values, uint64_t count, uint64_t key) {
    for (uint64_t i = 0; i < count; i++) {
        if (values[i] == key) {
            return i;
        }
    }
    return count;
}

int main(void) {
    uint64_t count = 4096;
    uint64_t searches = 200000;
    uint64_t *values = malloc(count * sizeof *values);
    if (values == NULL) {
        return 1;
    }
    random_u64(values, count, 1);
    uint64_t x = 7;
    uint64_t total = 0;
    for (uint64_t k = 0; k < searches; k++) {
        x = next(x);
        total += first(values, count, values[(x >> 33) % count]);
    }
    free(values);
    print_hex(total);
    return 0;
}
