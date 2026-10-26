// sort.c
// Heapsort of 65,536 random words, 150 times, as sort.lus.

#include "bench.h"

static void sift(uint64_t *values, uint64_t start, uint64_t end) {
    uint64_t root = start;
    for (;;) {
        uint64_t child = 2 * root + 1;
        if (child >= end) {
            return;
        }
        uint64_t larger = child;
        if (child + 1 < end && values[child] < values[child + 1]) {
            larger = child + 1;
        }
        uint64_t top = values[root];
        uint64_t under = values[larger];
        if (top >= under) {
            return;
        }
        values[root] = under;
        values[larger] = top;
        root = larger;
    }
}

static void heap_sort(uint64_t *values, uint64_t count) {
    for (uint64_t k = count / 2; k > 0; k--) {
        sift(values, k - 1, count);
    }
    for (uint64_t end = count; end > 1; end--) {
        uint64_t top = values[0];
        values[0] = values[end - 1];
        values[end - 1] = top;
        sift(values, 0, end - 1);
    }
}

int main(void) {
    uint64_t count = 65536;
    uint64_t passes = 150;
    uint64_t *values = malloc(count * sizeof *values);
    if (values == NULL) {
        return 1;
    }
    random_u64(values, count, 1);
    uint64_t total = 0;
    for (uint64_t p = 0; p < passes; p++) {
        random_u64(values, count, p);
        heap_sort(values, count);
        total = total ^ values[p * 7919 % count] ^ values[count / 2];
    }
    free(values);
    print_hex(total);
    return 0;
}
