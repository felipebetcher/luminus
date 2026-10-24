/* The functions `held_tagless_to_c/main.lus` hands values of a type with
   no tag to and takes them back from. Such a type is the fields of its
   constructor at offset 0, laid out as a C union lays its members out. */
#include <stdint.h>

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

uint64_t wide_sum(union pick pick) {
    return pick.wide.low + pick.wide.high;
}

union pick narrow_of(uint32_t small) {
    union pick made;
    made.wide.low = 0;
    made.wide.high = 0;
    made.narrow.small = small + 1;
    return made;
}

struct counted {
    uint64_t count;
    union pick pick;
};

uint64_t counted_sum(struct counted counted) {
    return counted.count + counted.pick.wide.low + counted.pick.wide.high;
}
