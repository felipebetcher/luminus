/* The functions `floats_across_c/main.lus` hands floats to and takes
   floats back from, alone and in structs, as C declares them. */
#include <stdint.h>

float scale(float x, float by) {
    return x * by;
}

/* Integers and floats beside each other: each takes a register of its own
   kind. */
double mix(double a, uint64_t n, float b, double c) {
    return a + (double)n + (double)b + c;
}

struct pair {
    float a;
    float b;
};

struct pair swap(struct pair p) {
    struct pair r = {p.b, p.a};
    return r;
}

struct triple {
    double a;
    double b;
    double c;
};

struct triple shift(struct triple t, double by) {
    struct triple r = {t.a + by, t.b + by, t.c + by};
    return r;
}

struct mixed {
    double d;
    uint64_t w;
};

struct mixed twice(struct mixed m) {
    struct mixed r = {m.d * 2.0, m.w * 2};
    return r;
}

struct counted {
    float f;
    uint32_t n;
};

struct counted next(struct counted c) {
    struct counted r = {c.f + 1.0f, c.n + 1};
    return r;
}

/* Eight doubles take every vector register, so the struct after them goes
   on the stack. */
double after_eight(double a, double b, double c, double d, double e, double f, double g,
                   double h, struct mixed m) {
    return a + b + c + d + e + f + g + h + m.d + (double)m.w;
}
