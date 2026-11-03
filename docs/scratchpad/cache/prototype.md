# The cache of checking as built

`design.md` is the design; this is what stands in the tree now, how it was
checked, and what it costs. `docs/compiler.md` 3.10 says what a reader of
the compiler needs.

## What is built

| Layer | Where | State |
|---|---|---|
| The store: SQLite per compiler, WAL, read-only stores, stat rows, locks, GC | `lus_cache` | done, 17 tests |
| Identity of the compiler: BLAKE3 of the sources that check a program | `lus_elab/build.rs` | done |
| A whole `check`: what it wrote, by the questions it asked of the file system | `lus_cli/src/runs.rs` | done; `LUS_CACHE=verify` compares |
| A lock on the sources of a check, so a second process waits and takes | `runs::claim` | done |
| The body of a definition, by its tokens, reads in slots under a one-to-one binding | `lus_elab/src/cache/` | done |
| A statement whole: its declaration, its globals and the tables that hold something of them made again from the entry | `cache::take_whole`, `apply_whole`, `record_whole`; the journal of `Signature` | done; 2468 of 2470 statements of std and examples, type formers and the parts of async functions included |
| Decided holes by their problem | `lus_elab/src/decisions.rs`, `cache::decision_*` | done; kept only by a check whose store held entries |
| Verdicts of the kernel | `lus_kernel/src/verdict.rs`, `cache::verdict_*`, `lus_cli/src/pipeline.rs` | done |
| Terms read when asked (a base layer of the store) | branch `worktree-agent-ae6c34e80a5305d64` | written, not merged |

Every read is noted where it is made. The body of a global is private
behind `GlobalDecl::body()`; the parts of the table of builtins are behind
accessors that note each part as a table of its own, so a verdict or an
entry of the prelude holds in a program whose first thread differs.

## Evidence

- std and examples with no cache are byte for byte what they were before
  any of this: one error, the known refusal of `std.poller.clear_doorbell`.
  The check with no cache, the check writing the store, the check taking
  from it, the whole check written again: the same diagnostics. The core of
  vec, evented, rounding, channel, memory and `examples/widths` is the same.
- Two renames of a local of `std.vec.lend`, a comment added at the end of
  `std/vec.lus`: the same diagnostics as with no cache.
- A second and a third check from the same store take the same entries:
  nothing kept by one check makes another statement miss in the next.
- A fault found this way: a rewrite of the writes of the equations of the
  builtins went to a copy, and four errors appeared in std and examples. A
  check with no cache was compared only with the check with a cache, which
  both had the fault; now every comparison includes the output from before.
- Faults found by the comparison of cores and of what each check takes:
  - a statement taken whole under an entry of another name printed the
    other name (`no_seat` as `most`). The key masked the own name; it no
    longer does, since names a statement makes (a symbol of an `extern`,
    the name of a loop) come from it and no mark can tell which.
  - a definition of a type declared by an earlier statement (`SpawnOp:
    Type;` then `SpawnOp = type {...}`) counted what it made up to the end
    of the declaration, so it named its own type former by an anchor that
    never holds.
  - the shape of a type numbered the things outside it among the names, so
    two names of one text with two ids moved every place after them, and a
    decision taken from the store made `std.uring.unmap` read otherwise.

## Times

4-core machine, std and examples (`check --root std=std std examples`),
a store written by the first line:

| Case | Time |
|---|--:|
| no cache | 25.2 s |
| first check, writing the store | 31.8 s |
| the same check again | 0.01 s |
| the same check, its whole check left out (`LUS_CACHE_RUNS=off`) | 4.6 s |
| a local of `std.vec.lend` renamed (against 18.4 s with no cache) | 5.1 s |
| `std/vec.lus` alone, from that store | 0.42 s |
| `std/evented.lus` alone | 1.78 s |
| `examples/hello.lus` | 0.46 s |

The first check costs more than one with no cache since it keeps every
statement whole and writes its terms out.

Of a check with every statement and verdict taken, the kernel is 0 ms.
The rest is the elaborator going through every statement: checking its
reads (about a third), the passes over pieces whose bodies were taken
(a fifth), and the steps every statement still runs: the declaration, the
recursion check of the attempts, the compaction of the store.

## Left

- The parts of async functions, the 1.75 s of the 1.8 s a warm check still
  spent elaborating, are taken whole. A part elaborated after a plain
  function taken whole is built from what the plain function kept, and a
  part taken after a plain function elaborated holds while what it saw
  hashes the same: both checked by forcing each case, with the same
  diagnostics and the same runtime IR of five async programs.
- The passes of a group or a type former kept as those of one body are.
- Reads checked once for a module instead of once for each statement.
- The default: the cache is on only with `LUS_CACHE=on` or
  `LUS_CACHE_DIR`.
