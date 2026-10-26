// crc.c
// CRC-32 of 1 MiB of random bytes, 150 times, as crc.lus.

#include "bench.h"

static void fill_table(uint32_t *table) {
    for (uint32_t n = 0; n < 256; n++) {
        uint32_t c = n;
        for (int k = 0; k < 8; k++) {
            c = (c & 1) ? 0xedb88320u ^ (c >> 1) : c >> 1;
        }
        table[n] = c;
    }
}

static uint32_t crc32(const uint8_t *values, uint64_t count, const uint32_t *table) {
    uint32_t crc = 0xffffffffu;
    for (uint64_t i = 0; i < count; i++) {
        crc = table[(crc ^ values[i]) & 0xff] ^ (crc >> 8);
    }
    return crc ^ 0xffffffffu;
}

int main(void) {
    uint32_t table[256];
    fill_table(table);
    uint64_t count = 1048576;
    uint64_t passes = 150;
    uint8_t *values = malloc(count);
    if (values == NULL) {
        return 1;
    }
    random_u8(values, count, 1);
    uint64_t total = 0;
    for (uint64_t r = 0; r < passes; r++) {
        total = total * 31 + crc32(values, count, table);
        values[r] = (uint8_t)(r % 256);
    }
    free(values);
    print_hex(total);
    return 0;
}
