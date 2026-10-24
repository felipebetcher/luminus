/* The functions `held_struct_to_c/main.lus` hands structs to and takes
   structs back from. Each struct holds an array of more leaves than a value
   of the program lists, laid out as C lays it out. A function that takes
   one writes its copy, which the caller does not see. */
#include <stdint.h>

struct pair {
    uint64_t a[3000];
    uint64_t b[3000];
};

uint64_t pair_sum(struct pair pair) {
    uint64_t sum = pair.a[2999] + pair.b[2999];
    pair.a[2999] = 0;
    return sum;
}

struct pair pair_of(uint64_t seed) {
    struct pair made;
    for (int i = 0; i < 3000; i++) {
        made.a[i] = seed;
        made.b[i] = seed + 1;
    }
    return made;
}

struct counted {
    uint64_t count;
    uint64_t items[5000];
};

uint64_t counted_last(struct counted counted) {
    uint64_t last = counted.items[counted.count];
    counted.items[counted.count] = 0;
    return last;
}

struct counted counted_of(uint64_t count) {
    struct counted made;
    made.count = count;
    for (int i = 0; i < 5000; i++) {
        made.items[i] = (uint64_t)i;
    }
    return made;
}

/* `Option(Array(u64, 5000))`: the tag word, 0 for `.None` and 1 for
   `.Some`, then the array. */
struct option {
    uint64_t tag;
    uint64_t value[5000];
};

uint64_t option_last(struct option rows) {
    if (rows.tag == 1) {
        return rows.value[4999];
    }
    return 0;
}

struct option option_of(uint64_t value) {
    struct option made;
    made.tag = 1;
    for (int i = 0; i < 5000; i++) {
        made.value[i] = value;
    }
    return made;
}
