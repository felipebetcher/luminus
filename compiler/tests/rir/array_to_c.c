// array_to_c.c
// The C functions array_to_c.rir calls. The harness compiles this file and
// links it with that program.
//
// Each struct holds an array and nothing else, so it is the layout of the same
// name in the RIR: `Pair` is two words in registers under both C ABIs,
// `Addresses` is two addresses, which arm64 passes as `[2 x ptr]`, and
// `Triple` is three words, which both ABIs pass through memory.

struct lus_pair {
    long long a[2];
};

struct lus_addresses {
    const char *a[2];
};

struct lus_triple {
    long long a[3];
};

// A struct with an array argument by value.
long long lus_pair_sum(struct lus_pair p) {
    return p.a[0] + p.a[1];
}

// A struct with an array, as argument and as result.
struct lus_pair lus_pair_swap(struct lus_pair p) {
    struct lus_pair out;
    out.a[0] = p.a[1];
    out.a[1] = p.a[0];
    return out;
}

// 1 when the second address is the first one plus eight bytes.
long long lus_addresses_in_order(struct lus_addresses p) {
    return (unsigned long long)p.a[1] == (unsigned long long)p.a[0] + 8;
}

// A struct with an array too large for registers.
long long lus_triple_sum(struct lus_triple p) {
    return p.a[0] + p.a[1] + p.a[2];
}
