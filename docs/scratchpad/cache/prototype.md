# The cache of checking as built

`design.md` is the design; this is what stands in the tree now, how it was
checked, and what it costs. `docs/compiler.md` 3.10 says what a reader of
the compiler needs.

## What is built

| Layer | Where | State |
|---|---|---|
| The store: SQLite per compiler, WAL, read-only stores, stat rows, locks, GC; an XXH3 sum on every row, rows asked 256 keys or key-and-sum pairs at a time, one record a key, the rows a record stands for marked with it | `lus_cache` | done, 21 tests |
| Entries and the kernel's bytes of verdicts in rows of their own, named by their sums from the rows of their reads | `Table::Entry`, `cache::entry_named` | done |
| A piece read into the store as its image is read: ops last, nodes and lists with no op made, each place once | `PieceImage`, `TermStore::import_image` | done |
| Identity of the compiler: BLAKE3 of the sources that check a program | `lus_elab/build.rs` | done |
| A whole `check`: what it wrote, by the questions it asked of the file system | `lus_cli/src/runs.rs` | done; `LUS_CACHE=verify` compares |
| A lock on the sources of a check, so a second process waits and takes | `runs::claim` | done |
| The body of a definition, by its tokens, reads in slots under a one-to-one binding | `lus_elab/src/cache/` | done |
| A statement whole: its declaration, its globals and the tables that hold something of them made again from the entry | `cache::take_whole`, `apply_whole`, `record_whole`; the journal of `Signature` | done; 2468 of 2470 statements of std and examples, type formers and the parts of async functions included |
| Decided holes by their problem | `lus_elab/src/decisions.rs`, `cache::decision_*` | done; kept only by a check whose store held entries |
| Verdicts of the kernel | `lus_kernel/src/verdict.rs`, `cache::verdict_*`, `lus_cli/src/pipeline.rs` | done; what the thread accepted before a refusal is kept |
| Records by prefix: the statements of a module, the passes over a piece (its groups, and which took their passes from entries), the verdicts of a piece and of the end of a run, each taken with no read checked | `cache::prefixes`, `module_begins`, `passes_groups`, `recorded_offers` | done; 2458 of 2825 statements of std and examples by the records of modules |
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
| no cache | 28.8 s |
| first check, writing the store | 36.0 s |
| the same check again | 0.01 s |
| the same check, its whole check left out (`LUS_CACHE_RUNS=off`) | 1.0 s |
| a binding of `std.vec` renamed but at one use, an error (22.7 s with no cache) | 2.2 s |
| `std/vec.lus` alone, from that store | 0.19 s |
| `std/evented.lus` alone | 0.54 s |
| `examples/hello.lus` | 0.07 s |

The machine was slower than when the first times were taken: the check
with no cache went from 25.2 s to 27.9 s with no change to it.

The first check costs more than one with no cache since it keeps every
statement whole and writes its terms out.

A warm check of `examples/hello.lus` is 397 M instructions (524 M before
the records of modules, passes and verdicts). Of it, taking the 569
statements is 72 M, a third of which is the store's own adding of terms;
reading rows is 17 M for the records of modules and 9 M for verdicts.
The rest is the parser, the regions each statement runs in, and the
kernel's own replay of what a verdict left.

The edit above costs 2.2 s for the elaborator, which elaborates the two
statements again and reports the error: 9.3 G of its 14.9 G instructions.

A first check of `std/vec.lus` costs 21 % more than one with no cache
(27 % before hashing in runs and exporting entries with no hash of each
op). Most of what is left is the shapes of what reads read, a BLAKE3 of
each op of each value, and noting the reads. A check whose kernel refuses a global, as std
and examples do, checks the whole at the end, and takes those verdicts
from the record of the end of the run.

## Left

- A module after a statement not kept whole, still taken by its record:
  it needs every id the statement makes to be the one it made when the
  record was written, which a statement taken as its body only does not
  promise.
- The shapes of a first check: BLAKE3 on one small block for each op is
  most of their cost; hashing the ops of a level together, many lanes at
  once, would take it down.
- The default: the cache is on only with `LUS_CACHE=on` or
  `LUS_CACHE_DIR`.
