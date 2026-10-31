// caller.c
// The C side of library.rir, which holds `main`: it calls every export of
// that program with the prototype C has for it and prints what comes back.
// A word the entry of an export puts in the wrong place shows up in what
// this prints.

#include <stdint.h>
#include <stdio.h>

struct pair {
    uint64_t a;
    uint64_t b;
};

struct triple {
    uint64_t a;
    uint64_t b;
    uint64_t c;
};

struct small {
    uint8_t a;
    uint16_t b;
};

struct mixed {
    const uint64_t *at;
    uint32_t n;
    uint8_t tag;
};

struct wide {
    uint64_t first;
    uint64_t rows[5000];
};

// A variant with fields: a tag of one byte, which holds the number of
// either constructor, then the leaves of the largest constructor where
// their alignment puts them (lang.md 5).
struct shape {
    uint8_t tag;
    struct {
        uint64_t width;
        uint64_t height;
    } box;
};

uint64_t lus_add(uint64_t a, uint64_t b);
uint64_t lus_sum(uint64_t a, uint64_t b);
struct pair lus_swap(struct pair p);
struct triple lus_rotate(struct triple t);
struct small lus_bump(struct small s);
int16_t lus_halve(int16_t n);
uint64_t lus_below(uint64_t a, uint64_t b);
uint64_t lus_pick(uint64_t which, uint64_t a, uint64_t b);
uint64_t lus_area(struct shape s);
struct shape lus_square(uint64_t side);
struct mixed lus_through(struct mixed m);
uint64_t lus_seven(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e,
                   uint64_t f, struct pair last);
void lus_nothing(void);
uint64_t lus_wide_last(struct wide w);
struct wide lus_wide_of(uint64_t n);
struct pair lus_pair_flip(struct pair p);

static struct wide wide;

int main(void) {
    printf("add %llu\n", (unsigned long long)lus_add(40, 2));
    printf("sum %llu\n", (unsigned long long)lus_sum(1, 2));

    struct pair p = lus_swap((struct pair){1, 2});
    printf("swap %llu %llu\n", (unsigned long long)p.a, (unsigned long long)p.b);

    struct triple t = lus_rotate((struct triple){1, 2, 3});
    printf("rotate %llu %llu %llu\n", (unsigned long long)t.a,
           (unsigned long long)t.b, (unsigned long long)t.c);

    struct small s = lus_bump((struct small){255, 65535});
    printf("bump %u %u\n", (unsigned)s.a, (unsigned)s.b);

    printf("halve %d\n", (int)lus_halve(-10));

    // The first constructor of `Dec` is `yes`, tag 0.
    printf("below %llu %llu\n", (unsigned long long)lus_below(1, 2),
           (unsigned long long)lus_below(2, 1));
    printf("pick %llu %llu\n", (unsigned long long)lus_pick(0, 10, 20),
           (unsigned long long)lus_pick(1, 10, 20));

    struct shape box = {1, {6, 7}};
    struct shape dot = {0, {9, 9}};
    printf("area %llu %llu\n", (unsigned long long)lus_area(box),
           (unsigned long long)lus_area(dot));
    struct shape made = lus_square(5);
    printf("square %llu %llu %llu\n", (unsigned long long)made.tag,
           (unsigned long long)made.box.width,
           (unsigned long long)made.box.height);

    uint64_t cell = 30;
    struct mixed m = lus_through((struct mixed){&cell, 12, 9});
    printf("through %d %u %u\n", m.at == &cell, (unsigned)m.n, (unsigned)m.tag);

    printf("seven %llu\n",
           (unsigned long long)lus_seven(1, 2, 3, 4, 5, 6, (struct pair){50, 8}));

    lus_nothing();

    wide.first = 40;
    wide.rows[4999] = 2;
    printf("wide_last %llu\n", (unsigned long long)lus_wide_last(wide));
    wide = lus_wide_of(7);
    printf("wide_of %llu %llu\n", (unsigned long long)wide.first,
           (unsigned long long)wide.rows[4999]);
    struct pair flipped = lus_pair_flip((struct pair){3, 4});
    printf("pair_flip %llu %llu\n", (unsigned long long)flipped.a,
           (unsigned long long)flipped.b);
    // The alias is the very function. The addresses are read at run time,
    // since the compiler takes two names for two functions.
    void *volatile first = (void *)lus_add;
    void *volatile second = (void *)lus_sum;
    printf("alias %d\n", first == second);
    return 0;
}
