/* The block of registers `held_register/main.lus` writes, and a reader of
   its last word. */
#include <stdint.h>

uint64_t BLOCK[5000];

uint64_t block_last(void) {
    return BLOCK[4999];
}
