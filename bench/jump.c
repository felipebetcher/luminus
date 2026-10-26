// jump.c
// Pointer jumping: 1,000 rounds over 65,536 nodes, as jump.lus. Each block
// holds two generations, one in each half.

#include "bench.h"

static void links(uint64_t *values, uint64_t count, uint64_t seed) {
    uint64_t x = seed;
    for (uint64_t i = 0; i < count; i++) {
        x = next(x);
        values[i] = (x >> 33) % count;
    }
}

static void round_of(const uint64_t *weight, const uint64_t *next, uint64_t *weight2, uint64_t *next2,
                     uint64_t count) {
    for (uint64_t i = 0; i < count; i++) {
        uint64_t k = next[i];
        weight2[i] = weight[i] + weight[k];
        next2[i] = next[k];
    }
}

int main(void) {
    uint64_t count = 65536;
    uint64_t turns = 500;
    uint64_t *weights = malloc(2 * count * sizeof *weights);
    uint64_t *successors = malloc(2 * count * sizeof *successors);
    if (weights == NULL || successors == NULL) {
        return 1;
    }
    uint64_t *weight = weights, *weight2 = weights + count;
    uint64_t *next = successors, *next2 = successors + count;
    random_u64(weight2, count, 2);
    random_u64(weight, count, 1);
    links(next2, count, 4);
    links(next, count, 3);
    uint64_t total = 0;
    for (uint64_t r = 0; r < turns; r++) {
        round_of(weight, next, weight2, next2, count);
        round_of(weight2, next2, weight, next, count);
        total += weight[r % count];
    }
    free(weights);
    free(successors);
    print_hex(total);
    return 0;
}
