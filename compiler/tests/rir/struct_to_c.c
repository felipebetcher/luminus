// struct_to_c.c
// The two C functions struct_to_c.rir calls. The harness compiles this file
// and links it with that program.
//
// `struct lus_pair` is two `long long`, so it is the layout `Pair` of the RIR:
// two i64 leaves, size 16 and alignment 8 on both first targets. It is small
// enough to travel in registers under both C ABIs, which is the point: the
// emitter has to build it from its leaves and take it apart again.

struct lus_pair {
    long long a;
    long long b;
};

// A struct argument by value.
long long lus_pair_sum(struct lus_pair p) {
    return p.a + p.b;
}

// A struct argument and a struct result.
struct lus_pair lus_pair_swap(struct lus_pair p) {
    struct lus_pair out;
    out.a = p.b;
    out.b = p.a;
    return out;
}
