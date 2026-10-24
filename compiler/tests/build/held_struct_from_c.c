/* The C side of `held_struct_from_c/main.lus`: it calls each `pub`
   function of the program with a struct that holds an array of more leaves
   than a value of the program lists, or a union of the fields of one
   constructor, and reads back what it gives. It says what it found, and
   gives back how many checks went right. */
#include <stdint.h>
#include <stdio.h>

struct pair {
    uint64_t a[3000];
    uint64_t b[3000];
};

struct counted {
    uint64_t count;
    uint64_t items[5000];
};

/* `Pick`: `.Wide` of two words or `.Narrow` of one `uint32_t`, at the
   same offset, and no tag. */
union pick {
    struct {
        uint64_t low;
        uint64_t high;
    } wide;
    struct {
        uint32_t small;
    } narrow;
};

uint64_t pair_ends(struct pair pair);
struct pair pair_of(uint64_t seed);
uint64_t counted_last(struct counted counted);
struct counted counted_of(uint64_t count);
uint64_t wide_sum(union pick pick);
union pick narrow_of(uint32_t small);

static struct pair pair;
static struct counted counted;

static uint64_t say(int right, const char *what) {
    printf("%s %s\n", what, right ? "is right" : "is wrong");
    return right ? 1 : 0;
}

uint64_t drive(void) {
    uint64_t right = 0;
    pair.a[2999] = 40;
    pair.b[2999] = 2;
    right += say(pair_ends(pair) == 42, "a record held whole C hands over");
    pair = pair_of(5);
    right += say(pair.a[0] == 5 && pair.a[2999] == 5 && pair.b[2999] == 7,
                 "a record held whole C takes back");
    counted.count = 40;
    counted.items[4999] = 2;
    right += say(counted_last(counted) == 42, "a record that holds a held array C hands over");
    counted = counted_of(9);
    right += say(counted.count == 9 && counted.items[0] == 9 && counted.items[4999] == 9,
                 "a record that holds a held array C takes back");
    union pick wide = {.wide = {40, 2}};
    right += say(wide_sum(wide) == 42, "a pick C hands over");
    union pick narrow = narrow_of(8);
    right += say(narrow.narrow.small == 8, "a pick C takes back");
    return right;
}
