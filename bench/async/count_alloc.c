/* Counts the heap allocations of a program it is loaded into: on macOS as a
   dylib with DYLD_INSERT_LIBRARIES, on Linux as a shared object with
   LD_PRELOAD. Every allocating call (malloc, calloc, realloc when it
   allocates anew or moves, the aligned ones) adds one to the count and its
   requested size to the bytes. Live bytes follow the allocator's usable size
   of each block, added at allocation and taken off at free, and the peak of
   them is kept. All counters are atomic, so threads may allocate at once.
   At exit the three numbers go to stderr through write(2), formatted by
   hand, since printf could allocate while the counters are read.

   macOS: the replacements are listed in __DATA,__interpose, so dyld routes
   every image's calls to them while calls made inside this image reach the
   real functions. Linux: this object defines the functions and finds the
   real ones with dlsym(RTLD_NEXT). glibc's dlsym may call calloc before the
   real one is known; those few calls are served from a static buffer whose
   blocks are never freed. */
#define _GNU_SOURCE
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <malloc/malloc.h>
#else
#include <dlfcn.h>
#include <malloc.h>
#endif

static _Atomic uint64_t count, bytes, live, peak;

static void note_live(size_t usable) {
    uint64_t now = atomic_fetch_add_explicit(&live, usable, memory_order_relaxed) + usable;
    uint64_t top = atomic_load_explicit(&peak, memory_order_relaxed);
    while (now > top &&
           !atomic_compare_exchange_weak_explicit(&peak, &top, now, memory_order_relaxed,
                                                  memory_order_relaxed)) {
    }
}

static void note_alloc(size_t asked, size_t usable) {
    atomic_fetch_add_explicit(&count, 1, memory_order_relaxed);
    atomic_fetch_add_explicit(&bytes, asked, memory_order_relaxed);
    note_live(usable);
}

static void note_free(size_t usable) {
    atomic_fetch_sub_explicit(&live, usable, memory_order_relaxed);
}

static void put(const char *name, uint64_t v) {
    char buf[64];
    size_t n = strlen(name);
    memcpy(buf, name, n);
    buf[n++] = ' ';
    char digits[24];
    size_t d = 0;
    do {
        digits[d++] = (char)('0' + v % 10);
        v /= 10;
    } while (v);
    while (d) {
        buf[n++] = digits[--d];
    }
    buf[n++] = '\n';
    ssize_t w = write(2, buf, n);
    (void)w;
}

__attribute__((destructor)) static void report(void) {
    put("alloc_count", atomic_load(&count));
    put("alloc_bytes", atomic_load(&bytes));
    put("alloc_peak_live_bytes", atomic_load(&peak));
}

#if defined(__APPLE__)

static size_t usable(void *p) {
    return p ? malloc_size(p) : 0;
}

static void *my_malloc(size_t n) {
    void *p = malloc(n);
    if (p) {
        note_alloc(n, usable(p));
    }
    return p;
}

static void *my_calloc(size_t k, size_t n) {
    void *p = calloc(k, n);
    if (p) {
        note_alloc(k * n, usable(p));
    }
    return p;
}

static void my_free(void *p) {
    if (p) {
        note_free(usable(p));
    }
    free(p);
}

/* Counted as an allocation when it makes a new block or moves the old one;
   live bytes follow the size either way. */
static void *my_realloc(void *old, size_t n) {
    size_t was = usable(old);
    void *p = realloc(old, n);
    if (!p) {
        return p;
    }
    note_free(was);
    if (p != old) {
        note_alloc(n, usable(p));
    } else {
        note_live(usable(p));
    }
    return p;
}

/* reallocf frees the old block when it fails; the real one calls the real
   realloc and free inside libc, out of sight, so it is accounted here. */
static void *my_reallocf(void *old, size_t n) {
    size_t was = usable(old);
    void *p = reallocf(old, n);
    note_free(was);
    if (!p) {
        return p;
    }
    if (p != old) {
        note_alloc(n, usable(p));
    } else {
        note_live(usable(p));
    }
    return p;
}

static int my_posix_memalign(void **out, size_t align, size_t n) {
    int r = posix_memalign(out, align, n);
    if (r == 0) {
        note_alloc(n, usable(*out));
    }
    return r;
}

static void *my_aligned_alloc(size_t align, size_t n) {
    void *p = aligned_alloc(align, n);
    if (p) {
        note_alloc(n, usable(p));
    }
    return p;
}

static void *my_valloc(size_t n) {
    void *p = valloc(n);
    if (p) {
        note_alloc(n, usable(p));
    }
    return p;
}

#define INTERPOSE(mine, real)                                                         \
    __attribute__((used)) static const struct {                                       \
        const void *replacement;                                                      \
        const void *replacee;                                                         \
    } interpose_##real __attribute__((section("__DATA,__interpose"))) = {            \
        (const void *)(uintptr_t)&mine, (const void *)(uintptr_t)&real}

INTERPOSE(my_malloc, malloc);
INTERPOSE(my_calloc, calloc);
INTERPOSE(my_free, free);
INTERPOSE(my_realloc, realloc);
INTERPOSE(my_reallocf, reallocf);
INTERPOSE(my_posix_memalign, posix_memalign);
INTERPOSE(my_aligned_alloc, aligned_alloc);
INTERPOSE(my_valloc, valloc);

#else

static void *(*real_malloc)(size_t);
static void *(*real_calloc)(size_t, size_t);
static void *(*real_realloc)(void *, size_t);
static void (*real_free)(void *);
static int (*real_posix_memalign)(void **, size_t, size_t);
static void *(*real_aligned_alloc)(size_t, size_t);
static void *(*real_memalign)(size_t, size_t);
static void *(*real_valloc)(size_t);

/* Blocks handed out while dlsym runs. Never freed, never counted. */
static _Alignas(16) char early[4096];
static _Atomic size_t early_used;
/* initial-exec: a dynamic TLS access may itself call malloc. */
static __thread int resolving __attribute__((tls_model("initial-exec")));

static int is_early(void *p) {
    return (char *)p >= early && (char *)p < early + sizeof early;
}

static void *early_alloc(size_t n) {
    size_t at = atomic_fetch_add(&early_used, (n + 15) & ~(size_t)15);
    if (at + n > sizeof early) {
        return NULL;
    }
    return early + at;
}

static void resolve(void) {
    if (real_free) {
        return;
    }
    resolving = 1;
    real_malloc = dlsym(RTLD_NEXT, "malloc");
    real_calloc = dlsym(RTLD_NEXT, "calloc");
    real_realloc = dlsym(RTLD_NEXT, "realloc");
    real_posix_memalign = dlsym(RTLD_NEXT, "posix_memalign");
    real_aligned_alloc = dlsym(RTLD_NEXT, "aligned_alloc");
    real_memalign = dlsym(RTLD_NEXT, "memalign");
    real_valloc = dlsym(RTLD_NEXT, "valloc");
    real_free = dlsym(RTLD_NEXT, "free");
    resolving = 0;
}

static size_t usable(void *p) {
    return p ? malloc_usable_size(p) : 0;
}

void *malloc(size_t n) {
    if (resolving) {
        return early_alloc(n);
    }
    resolve();
    void *p = real_malloc(n);
    if (p) {
        note_alloc(n, usable(p));
    }
    return p;
}

void *calloc(size_t k, size_t n) {
    if (resolving) {
        return early_alloc(k * n); /* static memory is already zero */
    }
    resolve();
    void *p = real_calloc(k, n);
    if (p) {
        note_alloc(k * n, usable(p));
    }
    return p;
}

void free(void *p) {
    if (!p || is_early(p)) {
        return;
    }
    resolve();
    note_free(usable(p));
    real_free(p);
}

/* Counted as an allocation when it makes a new block or moves the old one;
   live bytes follow the size either way. A block from the static buffer
   moves to the real heap. */
void *realloc(void *old, size_t n) {
    if (resolving) {
        return early_alloc(n);
    }
    resolve();
    if (is_early(old)) {
        void *p = malloc(n);
        if (p) {
            size_t room = (size_t)(early + sizeof early - (char *)old);
            memcpy(p, old, n < room ? n : room);
        }
        return p;
    }
    size_t was = usable(old);
    void *p = real_realloc(old, n);
    if (!p) {
        if (old && n == 0) {
            note_free(was);
        }
        return p;
    }
    note_free(was);
    if (p != old) {
        note_alloc(n, usable(p));
    } else {
        note_live(usable(p));
    }
    return p;
}

int posix_memalign(void **out, size_t align, size_t n) {
    resolve();
    int r = real_posix_memalign(out, align, n);
    if (r == 0) {
        note_alloc(n, usable(*out));
    }
    return r;
}

void *aligned_alloc(size_t align, size_t n) {
    resolve();
    void *p = real_aligned_alloc(align, n);
    if (p) {
        note_alloc(n, usable(p));
    }
    return p;
}

void *memalign(size_t align, size_t n) {
    resolve();
    void *p = real_memalign(align, n);
    if (p) {
        note_alloc(n, usable(p));
    }
    return p;
}

void *valloc(size_t n) {
    resolve();
    void *p = real_valloc(n);
    if (p) {
        note_alloc(n, usable(p));
    }
    return p;
}

#endif
