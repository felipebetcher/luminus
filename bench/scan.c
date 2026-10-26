// scan.c
// A byte scan: 1,000 passes over a block of 1 MiB of random bytes, as
// scan.lus.

#include "bench.h"

static uint64_t count_of(const uint8_t *values, uint64_t count, uint8_t byte) {
    uint64_t found = 0;
    for (uint64_t i = 0; i < count; i++) {
        if (values[i] == byte) {
            found++;
        }
    }
    return found;
}

int main(void) {
    uint64_t count = 1048576;
    uint64_t passes = 1000;
    uint8_t *values = malloc(count);
    if (values == NULL) {
        return 1;
    }
    random_u8(values, count, 1);
    uint64_t total = 0;
    for (uint64_t r = 0; r < passes; r++) {
        total += count_of(values, count, (uint8_t)(r % 256));
    }
    free(values);
    print_hex(total);
    return 0;
}
