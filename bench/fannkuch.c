// fannkuch.c
// Fannkuch-redux of the Benchmarks Game at n = 10, one thread, as
// fannkuch.lus: every permutation of 10 items is flipped by its first item
// until the first is 0, and the program reports the checksum and the most
// flips.

#include "bench.h"

static void fannkuch(uint64_t n, int64_t *checksum, uint64_t *most) {
    uint8_t perm[16];
    uint8_t perm1[16];
    uint64_t count[16];
    for (uint64_t i = 0; i < n; i++) {
        perm1[i] = (uint8_t)i;
    }
    uint64_t r = n;
    uint64_t permutations = 0;
    *checksum = 0;
    *most = 0;
    for (;;) {
        while (r != 1) {
            count[r - 1] = r;
            r--;
        }
        for (uint64_t i = 0; i < n; i++) {
            perm[i] = perm1[i];
        }
        uint64_t flips = 0;
        uint64_t k;
        while ((k = perm[0]) != 0) {
            uint64_t half = (k + 1) >> 1;
            for (uint64_t i = 0; i < half; i++) {
                uint8_t t = perm[i];
                perm[i] = perm[k - i];
                perm[k - i] = t;
            }
            flips++;
        }
        if (flips > *most) {
            *most = flips;
        }
        *checksum += permutations % 2 == 0 ? (int64_t)flips : -(int64_t)flips;
        for (;;) {
            if (r == n) {
                return;
            }
            uint8_t first = perm1[0];
            for (uint64_t i = 0; i < r; i++) {
                perm1[i] = perm1[i + 1];
            }
            perm1[r] = first;
            count[r]--;
            if (count[r] > 0) {
                break;
            }
            r++;
        }
        permutations++;
    }
}

int main(void) {
    int64_t checksum;
    uint64_t most;
    fannkuch(10, &checksum, &most);
    print_hex((uint64_t)checksum);
    print_hex(most);
    return 0;
}
