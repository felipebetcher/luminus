// The C side of variant_bytes.rir: the two variants of that program as the C
// compiler of the target lays them out. A variant in memory is a tag of one
// byte, which holds the number of either constructor, and then the leaves of
// one constructor where their alignment puts them (lang.md 5), which is this
// struct. What C writes here the program reads with `load`, and what the
// program writes with `store` C reads here, so the two layouts have to be the
// same byte for byte.

#include <stdint.h>

struct OptionI64 {
    uint8_t tag;
    union {
        uint64_t some;
    } payload;
};

struct Mixed {
    uint8_t tag;
    union {
        struct {
            uint64_t left;
            void *right;
        } both;
        struct {
            void *left;
            uint64_t right;
        } swapped;
    } payload;
};

uint64_t c_option_size(void) {
    return (uint64_t)sizeof(struct OptionI64);
}

// `none` leaves the payload as it found it, which is what the program has to
// read without looking at it.
void c_option_write(void *place, uint64_t tag, uint64_t word) {
    struct OptionI64 *option = (struct OptionI64 *)place;
    option->tag = tag;
    if (tag == 0) {
        option->payload.some = word;
    }
}

uint64_t c_option_tag(void *place) {
    return ((struct OptionI64 *)place)->tag;
}

uint64_t c_option_word(void *place) {
    return ((struct OptionI64 *)place)->payload.some;
}

uint64_t c_mixed_size(void) {
    return (uint64_t)sizeof(struct Mixed);
}

void c_mixed_write_both(void *place, uint64_t left, void *right) {
    struct Mixed *mixed = (struct Mixed *)place;
    mixed->tag = 0;
    mixed->payload.both.left = left;
    mixed->payload.both.right = right;
}

void c_mixed_write_swapped(void *place, void *left, uint64_t right) {
    struct Mixed *mixed = (struct Mixed *)place;
    mixed->tag = 1;
    mixed->payload.swapped.left = left;
    mixed->payload.swapped.right = right;
}

uint64_t c_mixed_tag(void *place) {
    return ((struct Mixed *)place)->tag;
}

uint64_t c_mixed_both_left(void *place) {
    return ((struct Mixed *)place)->payload.both.left;
}

void *c_mixed_both_right(void *place) {
    return ((struct Mixed *)place)->payload.both.right;
}

void *c_mixed_swapped_left(void *place) {
    return ((struct Mixed *)place)->payload.swapped.left;
}

uint64_t c_mixed_swapped_right(void *place) {
    return ((struct Mixed *)place)->payload.swapped.right;
}
