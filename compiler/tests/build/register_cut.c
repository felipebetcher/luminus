/* The registers `register_cut/main.lus` reads and writes: an array of eight
   and a block of two, with what each starts with. `left` says what the
   program left in them. */
#include <stdint.h>
#include <stdio.h>

uint32_t REGS[8] = {10, 11, 12, 13, 14, 15, 16, 17};

struct block {
    uint32_t status;
    uint32_t data;
};

struct block BLOCK = {5, 9};

__attribute__((destructor)) static void left(void) {
    printf("C reads");
    for (int i = 0; i < 8; i++) {
        printf(" %u", REGS[i]);
    }
    printf(", %u and %u\n", BLOCK.status, BLOCK.data);
}
