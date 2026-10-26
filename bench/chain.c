// chain.c
// A linked stack: a million numbers pushed and popped, 15 times, as
// chain.lus.

#include "bench.h"

struct node {
    uint64_t item;
    struct node *next;
};

int main(void) {
    uint64_t count = 1000000;
    uint64_t passes = 15;
    uint64_t total = 0;
    for (uint64_t p = 0; p < passes; p++) {
        struct node *head = NULL;
        for (uint64_t k = 0; k < count; k++) {
            struct node *fresh = malloc(sizeof *fresh);
            if (fresh == NULL) {
                return 1;
            }
            fresh->item = k;
            fresh->next = head;
            head = fresh;
        }
        uint64_t sum = 0;
        while (head != NULL) {
            struct node *top = head;
            sum += top->item;
            head = top->next;
            free(top);
        }
        total += sum;
    }
    print_hex(total);
    return 0;
}
