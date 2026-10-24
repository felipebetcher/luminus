/* The record `Tail` of `empty_array_field/main.lus`, laid out as C lays
   out a struct that ends in an array of no element: the array takes no
   byte and aligns the struct to its element. */
#include <stdint.h>

struct tail {
    uint8_t a;
    uint64_t rest[0];
};

struct outer {
    struct tail tail;
    uint8_t b;
};

_Static_assert(sizeof(struct tail) == 8, "tail is 8 bytes");
_Static_assert(_Alignof(struct tail) == 8, "tail is aligned to 8");
_Static_assert(sizeof(struct outer) == 16, "outer is 16 bytes");

uint64_t outer_sum(struct outer outer) {
    return (uint64_t)outer.tail.a + 256 * (uint64_t)outer.b;
}

struct outer outer_of(uint8_t a, uint8_t b) {
    struct outer made;
    made.tail.a = a;
    made.b = b;
    return made;
}
