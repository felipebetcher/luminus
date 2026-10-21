// struct_from_block.c
// The C functions struct_from_block.rir calls. The harness compiles this file
// and links it with that program.
//
// `struct big` is the layout `Big`: a word, then an array of 5000 words. Both
// C ABIs pass it through memory and give it back through memory.

struct big {
    long long count;
    long long items[5000];
};

// The last word of the array, and a write to the copy C was given.
long long big_last(struct big big) {
    long long last = big.items[4999];
    big.items[4999] = 0;
    return last;
}

// A struct whose count is `count` and whose words are their own index.
struct big big_of(long long count) {
    struct big out;
    out.count = count;
    for (int i = 0; i < 5000; i++) {
        out.items[i] = i;
    }
    return out;
}
