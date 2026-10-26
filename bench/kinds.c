// kinds.c
// Postage: 2,000 passes over 65,536 parcels, as kinds.lus. A class is held
// in a word, as the tag of kinds.lus is.

#include "bench.h"

enum class { LETTER, SMALL, LARGE, FREIGHT };

static uint64_t postage(const uint64_t *values, uint64_t count, uint64_t from) {
    uint64_t total = 0;
    for (uint64_t i = from; i < count; i++) {
        uint64_t price = 0;
        switch (values[i]) {
        case LETTER: price = 3; break;
        case SMALL: price = 5; break;
        case LARGE: price = 7; break;
        case FREIGHT: price = 11; break;
        }
        total += price;
    }
    return total;
}

int main(void) {
    uint64_t count = 65536;
    uint64_t passes = 2000;
    uint64_t *values = malloc(count * sizeof *values);
    if (values == NULL) {
        return 1;
    }
    uint64_t x = 1;
    for (uint64_t i = 0; i < count; i++) {
        x = next(x);
        values[i] = x >> 62;
    }
    uint64_t total = 0;
    for (uint64_t r = 0; r < passes; r++) {
        total += postage(values, count, r % 8);
    }
    free(values);
    print_hex(total);
    return 0;
}
