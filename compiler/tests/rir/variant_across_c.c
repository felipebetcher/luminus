// variant_across_c.c
// The C side of variant_across_c.rir. The harness compiles this file and
// links it with that program.
//
// A variant with fields crosses as the struct of lang.md 5: a tag of one
// byte, which holds the number of either constructor, then the leaves of one
// constructor where their alignment puts them, which is the tagged union
// below.
// `option` and `either` are two words and travel in registers under both C
// ABIs; `wide` is three and travels through memory. The members of each union
// stand in the order the constructors do, which is what decides the LLVM type
// of a word two constructors disagree on.

#include <stdint.h>

struct option {
    uint8_t tag;
    union {
        uint64_t some;
    } payload;
};

struct either {
    uint8_t tag;
    union {
        uint64_t word;
        void *address;
    } payload;
};

struct wide {
    uint8_t tag;
    union {
        struct {
            uint64_t a;
            void *b;
        } both;
        struct {
            void *a;
            uint64_t b;
        } swapped;
    } payload;
};

// `some(n)` comes back as `some(n + 1)`, and `none` as `some(100)`.
struct option lus_option(struct option o) {
    struct option out;
    out.tag = 0;
    if (o.tag == 0) {
        out.payload.some = o.payload.some + 1;
    } else {
        out.payload.some = 100;
    }
    return out;
}

// The word of the first constructor, or 1007 for the second, so that the tag
// and the payload both have to arrive.
uint64_t lus_either_word(struct either e) {
    if (e.tag == 0) {
        return e.payload.word;
    }
    return 1000 + (e.payload.address == 0 ? 0 : 7);
}

// Builds an `either` on the C side: `word(w)` for tag 0 and `address(p)` for
// tag 1.
struct either lus_either_make(uint64_t which, void *p, uint64_t w) {
    struct either out;
    out.tag = which;
    if (which == 0) {
        out.payload.word = w;
    } else {
        out.payload.address = p;
    }
    return out;
}

// Turns the two constructors of a `wide` around, keeping both fields.
struct wide lus_wide(struct wide s) {
    struct wide out;
    if (s.tag == 0) {
        out.tag = 1;
        out.payload.swapped.a = s.payload.both.b;
        out.payload.swapped.b = s.payload.both.a;
    } else {
        out.tag = 0;
        out.payload.both.a = s.payload.swapped.b;
        out.payload.both.b = s.payload.swapped.a;
    }
    return out;
}
