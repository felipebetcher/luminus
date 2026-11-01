// struct_after_six.c
// The C side of struct_after_six.rir. The harness compiles this file and
// links it with that program.
//
// These three prototypes are the register counting of the C ABI: a struct of
// two words after six word arguments, one after five, and two of them that
// compete for the last registers with a word after them. Each function reads
// every argument it is given, so an argument the emitter puts in the wrong
// place shows up in what the program prints.

struct pair {
    long long a;
    long long b;
};

// Six words fill the integer registers of x86-64, so the pair goes through
// memory there and stays whole on arm64.
long long lus_after_six(long long a, long long b, long long c, long long d,
                        long long e, long long f, struct pair p) {
    return a + b + c + d + e + f + p.a + p.b;
}

// Five words leave one register free, and the pair wants two.
long long lus_after_five(long long a, long long b, long long c, long long d,
                         long long e, struct pair p) {
    return a + b + c + d + e + p.a + p.b;
}

// The first pair takes the last two registers, the second does not fit, and
// `g` is passed after both of them.
long long lus_compete(long long a, long long b, long long c, long long d,
                      struct pair p, struct pair q, long long g) {
    return a + b + c + d + p.a + p.b + q.a + q.b + g;
}

// A struct of ONE eightbyte after six words. C does not put it through
// memory: the one eightbyte lands on the stack as a plain word. The three
// below are a number, an address, and the tag of one byte of a variant with
// no field (lang.md 5).

struct one {
    long long a;
};

struct cell {
    long long *a;
};

struct flag {
    unsigned char tag;
};

long long lus_one_after_six(long long a, long long b, long long c, long long d,
                            long long e, long long f, struct one s) {
    return a + b + c + d + e + f + s.a;
}

// The address has to arrive as an address, whatever LLVM type it crossed in.
long long lus_cell_after_six(long long a, long long b, long long c, long long d,
                             long long e, long long f, struct cell s) {
    return a + b + c + d + e + f + *s.a;
}

long long lus_flag_after_six(long long a, long long b, long long c, long long d,
                             long long e, long long f, struct flag s) {
    return a + b + c + d + e + f + (long long)s.tag;
}
