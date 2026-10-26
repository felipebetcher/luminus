// matmul.c
// Dense matrix product: 128 by 128 words, 600 times, as matmul.lus.

#include "bench.h"

enum { N = 128 };

static void product(uint64_t *out, const uint64_t *left, const uint64_t *right) {
    for (uint64_t i = 0; i < N * N; i++) {
        out[i] = 0;
    }
    for (uint64_t i = 0; i < N; i++) {
        for (uint64_t k = 0; k < N; k++) {
            uint64_t factor = left[i * N + k];
            for (uint64_t j = 0; j < N; j++) {
                out[i * N + j] += factor * right[k * N + j];
            }
        }
    }
}

int main(void) {
    uint64_t count = N * N;
    uint64_t passes = 600;
    uint64_t *left = malloc(count * sizeof *left);
    uint64_t *right = malloc(count * sizeof *right);
    uint64_t *out = malloc(count * sizeof *out);
    if (left == NULL || right == NULL || out == NULL) {
        return 1;
    }
    random_u64(left, count, 1);
    random_u64(right, count, 2);
    random_u64(out, count, 3);
    uint64_t total = 0;
    for (uint64_t p = 0; p < passes; p++) {
        product(out, left, right);
        total ^= out[p * 7919 % count];
        left[p % count] = total;
    }
    free(left);
    free(right);
    free(out);
    print_hex(total);
    return 0;
}
