// with_c.c
// The C file that with_c.ll calls. It prints, so the test sees both the
// standard output and the status of a program built from two files.

#include <stdio.h>

long long lus_add_and_show(long long a, long long b) {
    long long sum = a + b;
    printf("sum %lld\n", sum);
    return sum;
}
