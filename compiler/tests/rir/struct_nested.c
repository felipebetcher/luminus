// struct_nested.c
// The C side of struct_nested.rir. The harness compiles this file and links it
// with that program.
//
// `struct cell` is the layout `Cell` of the RIR: a word and an address, two
// words in registers under both C ABIs, and the second of them is a pointer.
// `struct nest` holds a word and a whole `cell`, which is three words and
// travels through memory. C reads through the address it is given, so an
// address the emitter turned into a word on the way would not survive.

struct cell {
    long long a;
    long long *b;
};

struct nest {
    long long a;
    struct cell in;
};

// Reads through the address in the struct and adds the word beside it.
long long lus_read_cell(struct cell c) {
    return c.a + *c.b;
}

// A nested struct in and out: the word is the sum of both words, and the cell
// carries the value read through the address, with the address itself kept.
struct nest lus_nest(struct nest n) {
    struct nest out;
    out.a = n.a + n.in.a;
    out.in.a = *n.in.b;
    out.in.b = n.in.b;
    return out;
}
