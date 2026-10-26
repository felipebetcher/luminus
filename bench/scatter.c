// scatter.c
// A shuffle: 1,000 rounds over 65,536 words, as scatter.lus. The block holds
// the words in two halves.

#include "bench.h"

static void round_of(const uint64_t *from, const uint64_t *table, uint64_t *to, uint64_t count) {
    for (uint64_t i = 0; i < count; i++) {
        uint64_t x = from[i];
        to[table[i]] = x ^ (x >> 7);
    }
}

int main(void) {
    uint64_t count = 65536;
    uint64_t turns = 500;
    uint64_t *words = malloc(2 * count * sizeof *words);
    uint64_t *table = malloc(count * sizeof *table);
    if (words == NULL || table == NULL) {
        return 1;
    }
    uint64_t *low = words, *high = words + count;
    random_u64(high, count, 2);
    random_u64(low, count, 1);
    for (uint64_t i = 0; i < count; i++) {
        table[i] = i * 40503 % count;
    }
    uint64_t total = 0;
    for (uint64_t r = 0; r < turns; r++) {
        round_of(low, table, high, count);
        round_of(high, table, low, count);
        total += low[r % count];
    }
    free(words);
    free(table);
    print_hex(total);
    return 0;
}
