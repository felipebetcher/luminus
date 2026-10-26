// trees.c
// Binary trees: a perfect tree of depth 16 made node by node, counted and
// freed, 160 times, as trees.lus.

#include "bench.h"

struct node {
    struct node *left;
    struct node *right;
};

static struct node *make(uint64_t depth) {
    struct node *node = malloc(sizeof *node);
    if (node == NULL) {
        exit(1);
    }
    if (depth == 0) {
        node->left = NULL;
        node->right = NULL;
    } else {
        node->left = make(depth - 1);
        node->right = make(depth - 1);
    }
    return node;
}

static uint64_t check(const struct node *node) {
    if (node == NULL) {
        return 0;
    }
    return check(node->left) + check(node->right) + 1;
}

static void release(struct node *node) {
    if (node == NULL) {
        return;
    }
    struct node *left = node->left;
    struct node *right = node->right;
    free(node);
    release(left);
    release(right);
}

int main(void) {
    uint64_t depth = 16;
    uint64_t passes = 160;
    uint64_t total = 0;
    for (uint64_t p = 0; p < passes; p++) {
        struct node *tree = make(depth);
        total += check(tree);
        release(tree);
    }
    print_hex(total);
    return 0;
}
