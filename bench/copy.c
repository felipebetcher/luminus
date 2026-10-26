// copy.c
// Copy and set: 20,000 passes over two blocks of 65,536 words, as copy.lus.

#include "bench.h"

static void set(uint64_t *values, uint64_t count, uint64_t value) {
    for (uint64_t i = 0; i < count; i++) {
        values[i] = value;
    }
}

static void copy(uint64_t *target, const uint64_t *source, uint64_t count) {
    for (uint64_t i = 0; i < count; i++) {
        target[i] = source[i];
    }
}

int main(void) {
    uint64_t count = 65536;
    uint64_t passes = 20000;
    uint64_t *source = malloc(count * sizeof *source);
    uint64_t *target = malloc(count * sizeof *target);
    if (source == NULL || target == NULL) {
        return 1;
    }
    random_u64(source, count, 1);
    random_u64(target, count, 2);
    uint64_t total = 0;
    for (uint64_t r = 0; r < passes; r++) {
        set(target, count, r);
        uint64_t a = target[r % count];
        copy(target, source, count);
        uint64_t b = target[r * 7 % count];
        total = total ^ a ^ b;
    }
    free(source);
    free(target);
    print_hex(total);
    return 0;
}
