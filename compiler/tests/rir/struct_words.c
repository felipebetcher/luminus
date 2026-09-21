// struct_words.c
// The C side of struct_words.rir. The harness compiles this file and links it
// with that program.
//
// Each struct is as many `long long` as the layout of the same name in the
// RIR, so it is that layout byte for byte on both first targets. One and two
// words travel in registers under both C ABIs; three and four travel through
// memory, both as an argument and as a result. Each function reads every
// field it was given and writes every field it gives back, so a word the
// emitter puts in the wrong place shows up in what the program prints.

struct w1 {
    long long a;
};

struct w2 {
    long long a;
    long long b;
};

struct w3 {
    long long a;
    long long b;
    long long c;
};

struct w4 {
    long long a;
    long long b;
    long long c;
    long long d;
};

// One word in registers, one word back.
struct w1 lus_w1(struct w1 s) {
    struct w1 out;
    out.a = s.a + 1;
    return out;
}

// Two words in registers, two words back, turned around.
struct w2 lus_w2(struct w2 s) {
    struct w2 out;
    out.a = s.b;
    out.b = s.a;
    return out;
}

// Three words: through memory both ways.
struct w3 lus_w3(struct w3 s) {
    struct w3 out;
    out.a = s.c;
    out.b = s.b;
    out.c = s.a;
    return out;
}

// Four words, with the sum of them all in the first.
struct w4 lus_w4(struct w4 s) {
    struct w4 out;
    out.a = s.a + s.b + s.c + s.d;
    out.b = s.b;
    out.c = s.c;
    out.d = s.d;
    return out;
}
