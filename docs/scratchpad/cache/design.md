# The cache of checking, by content, for the whole machine

This is the design that replaces the prototype of `prototype.md`. The
measurements it rests on are at the end, with the scripts in `bench/`.

## What it must do

1. A check reuses what any earlier check on this machine made, in any
   worktree and for any program, when what that result read is the same now.
2. The output is the same as a check with no cache, byte for byte:
   diagnostics, `dump core`, `dump holes`, what `build` writes.
3. Many processes at once share one store: worktrees, editors, CI jobs,
   agents. Two of them do not compute the same thing at the same time.
4. A program that uses a library reads only the part of the library it
   uses. It does not open the library's source when the library is fixed.
5. Nothing is computed twice that was computed once: a statement, a
   declaration, a decided hole, a verdict of the kernel.

## What it trusts

The verdict of the kernel is cached, so a hit is trusted. The store is as
trusted as the compiler binary. The kernel guarantees that a term is well
typed, not that it is the term its source elaborates to, so a wrong entry
can change what a program does.

- Only this user's processes write the local store. Its directory is mode
  0700. A store is never shared between users of a machine.
- A store made elsewhere (std's, shipped next to the compiler; a team's,
  downloaded) is read only and signed by whoever made it. It is made only
  from commits that were reviewed: a store filled by a build of an
  unreviewed branch is how a build cache is poisoned.
- `LUS_CACHE=verify` elaborates and checks everything again, compares with
  what the store holds, and fails on a difference. The compiler's CI runs
  it.
- Hashes are BLAKE3 at 256 bits. Collision resistance is 128 bits, so no
  collision is found by chance or by search.

## Hash

The `blake3` crate (BLAKE3 1.8), the full 256-bit output. Each kind of
thing hashed has its own context through `derive_key`: `luminus cache 1
item`, `... type`, `... body`, `... interface`, `... problem`, `...
verdict`, `... file`. Two things of different kinds never get the same hash.

Measured below: hashing is 0.3% of a cold check of std and under 3 ms of a
check with everything taken. A 128-bit output would cost the same time, and
gives 64 bits of collision resistance, which a search can reach: the first
chosen-prefix collision of SHA-1 cost 2^63.4 hashes and about US$75k in
2020. Our own hashes were faster on small nodes, but are not
collision-resistant, and the time they save does not show in a check.

## The store

- One SQLite file per compiler identity and schema, in `$LUS_CACHE_DIR`,
  else the user's cache directory (`~/.cache/luminus`, `~/Library/Caches/
  luminus`, `%LOCALAPPDATA%\luminus`).
- The compiler identity is the BLAKE3 of the sources that build the
  compiler (every `.rs` of the crates, `Cargo.lock`, the profile), made by
  the build script and kept in the binary. A compiler built from other
  sources gets a new file, so a change to the checker never meets entries
  of the old checker.
- The read-only stores are opened after the local one with `ATTACH` and
  `immutable=1`. A lookup asks the local store first, then each read-only
  store in order. A hit in a read-only store is not copied.
- Pragmas: `journal_mode=WAL`; `synchronous=NORMAL` (a power loss may lose
  the last entries, never break the file); `busy_timeout=30000`;
  `journal_size_limit=64 MiB`; `mmap_size=256 MiB`.
- `rusqlite` with SQLite bundled, so every platform runs the same SQLite.
  The dependency is a decision for `docs/compiler.md`.

## Identity of content

### Entities and slots

The entities of a run are its globals, type formers, constructors,
universe levels and decided holes, by id. A thing kept in the store never
names an entity by id, and never by name. It names it by a slot: a small
number local to that thing, given in the order of first occurrence. A term
kept is a shape, with slots, and the list of what each slot stands for.

The shape hash is the hash of the shape. The names of entities are not in
it. The names of the binders of the term are not in it either: variables
are de Bruijn indices.

A Merkle hash, where a reference is replaced by the hash of what it
refers to, would be wrong here, because type formers are nominal. An
example: `g : T1 -> Nat` and `k : Nat -> T2`, where `T1` and `T2` are
declared alike in two modules and so hash alike. `f = g(k(1))` is ill
typed. Its Merkle key is the key of the same `f` in a program where `g`
and `k` share one type `T`, where it is well typed. Unison has the same
problem and solves it with `unique type`: the type gets a random id, kept
in its codebase, and hashed with it. Luminus keeps no such id in its
source, and a qualified name as the id would make every rename and every
move of a type invalidate its readers.

### Reads under a binding

An entry records each read it made outside itself:

- the kind: a declaration, a body, whether there is a body, a type former,
  a constructor, a name and what it reached, a table query, a builtin, a
  derived fact (`check::closed`);
- the slot it read;
- the shape hash of what it found;
- the slots of what that value names, in order.

To take an entry, the check builds a binding from its slots to the
entities of the run. Each name read binds a slot to what the name reaches
now. Each other read finds its slot bound, reads the current value of that
entity, compares the shape hash, and binds the slots of the value or
checks them. The binding must stay one to one: two slots that were two
entities must still be two entities. The entry is taken when every read
holds under one binding.

When it holds, the elaboration read the same shapes and made the same
comparisons of identity as when the entry was written, so it makes the
same result up to the binding. Then:

- the same text in two programs or two libraries shares one entry;
- a renamed or moved entity keeps its entry, and its readers' reads of it
  still hold;
- two types declared alike stay two types.

Each entity of the run has its current values ready, made once when the
entity is made or taken: for its declaration, its body and each derived
fact, the shape hash and the entities it names. A read is checked by
comparing hashes and a few ids.

### Keys

- **A statement.** Its tokens without comments, whitespace or positions,
  its own name replaced by a mark, every other identifier as written,
  literals by value. A statement's text is read as text, so a key needs no
  name resolution, and a rename of what it calls changes its key, as it
  changes its text. A key may hold several entries: the same text in
  several contexts. Each is tried until one holds.
- **A group.** Statements that refer to each other are one entry, keyed by
  their keys in the order of the source. Unison names the members `#x.n`.
- **A module.** Its path and the hash of its tokens.
- **A decided hole.** The problem as the decision reads it, with slots:
  the goal, the hypotheses, what the decision may unfold, and its options.
- **A verdict.** The shape hashes of the type and of the body the kernel
  checks.

Places are kept as tokens, not bytes: a span is its first and last token,
counted from the first token of the statement. They are mapped through the
current tokens when they are used, so whitespace, a comment or a CRLF inside
the statement does not move a diagnostic.

## What is kept

All hashes are 32-byte blobs. Small rows are `WITHOUT ROWID` tables.

| table | key | holds |
|---|---|---|
| `stat` | path in a worktree | device, inode, size, mtime, ctime, the hash of its tokens, when the row was written |
| `module` | module key | its statements in order, by entry; the reads of all its statements, without repeats; its diagnostics |
| `entry` | statement key, number | the reads; what the statement made, in order; the pieces of its types and bodies by hash; its universe levels and constraints; its fuels; what the passes found; its diagnostics; when it was last used |
| `interface` | entry, number of the entity | kind, name, the names of the binders, roles, defaults, the names of fields, flags; the shape hashes of the declaration and of the body; whether it has a body; the hash of each derived fact |
| `name` | module key, name | entry, number |
| `piece` | hash of its bytes | a term as a portable piece (`lus_core::store::portable`), shared by every entry that holds the same piece |
| `verdict` | verdict key | the reads of the kernel; a row means accepted |
| `hole` | problem key, number | the decision and its evidence, by piece; the reads of the decision |
| `meta` | name | schema, compiler identity, when GC last ran |

A proof's body is not in its interface: its readers see its type and
whether it has a body. A definition's body is in its interface by its
shape hash only: the term itself is a piece, read when someone unfolds it.

A refusal of the kernel is not kept: it is checked again each run, and
says what it says.

## A run

1. **The store.** Open it, or run without one when it is off, on a read-only
   or network file system, or broken (it is moved aside and a new one
   made). About 1 ms.
2. **The files.** Each file the check reaches is stat'ed. A row that
   matches gives the hash of the file's tokens without reading the file.
   Else the file is read, lexed and hashed: 2.3 MB of std lex in about
   0.1 s and hash in 0.4 ms. A file whose mtime is not older than its row
   by the granularity of the clock is read again (git's racy-clean rule).
   A fixed library skips this step: std of this compiler, or a package
   installed by checksum into a read-only directory, is known by its
   identity, and its files are not opened.
3. **The modules**, in the order of their imports. A module whose entry is
   found and whose reads all hold is done. Its entities become entities of
   the run with their interface and their hashes, and no term; the binding
   its reads built names what their types and bodies refer to. Its
   diagnostics are kept for the output. In std, a module has a median of
   526 distinct reads; checking all 34 modules this way is 25,836 reads,
   against 312,818 for the statements one by one.
4. **The statements** of a module whose entry does not hold. Each looks up
   its entries by key and checks their reads. A hit makes its entities
   from the interface rows, and a body only when the run needs it. A miss
   is elaborated, and each of its holes looks up the `hole` table first:
   an edit inside a statement keeps the decisions of the holes it did not
   touch, and two holes of one problem are decided once, in one statement
   or in two programs.
5. **The kernel.** A global whose verdict is found and whose reads hold
   is not checked again. Else the kernel checks it, reading types and
   bodies as it needs them, and an acceptance is written.
6. **The output.** `check` writes the diagnostics, kept and new, in the
   order a run with no cache writes them. `dump core` and `dump holes` read
   every piece. `build` reads the bodies the backend reaches.
7. **The writes.** What a module made is written in one transaction when
   the module is done, so a process waiting for it takes it at once. The
   dates of use are written at the end of the run, once a day for a row.

Early cutoff: a statement elaborated again that makes the same shape
hashes leaves every read of it as it was, so the modules that read it stay
at step 3.

What a module reads that is not a read of one entity must still be a query
of its own, with the hash of its answer. Three kinds need work:

- A scan over every global. `std.device`'s `Device` reads the declaration
  of all 720 globals it reaches. It becomes a query of an index (the
  globals with a given flag), and a read of that index.
- A search over lemmas or instances. It goes through an index by head
  symbol, as Lean keeps its `simp` lemmas in discrimination trees in its
  `.olean`. The read is the bucket asked.
- A table read whole (statics, devices, actions, builtins). It is read by
  the entry asked, as builtins already are.

## Libraries: names and signatures apart from bodies

The `interface` table is the answer. A program asks a library for names,
then declarations, then a few bodies. Each comes from its own row or piece,
when it is asked.

Measured on std at 80533e06a, each module taken as the program and the
modules it reaches as its library (`bench/usage.py`): a module reads 17% of
the globals it reaches (2% to 36%, and 100% for `std.device`, the scan
above), and unfolds the bodies of 1% to 24% of them. With the verdicts kept,
the kernel reads none of the library. A small program over std loads the
interface rows of a few hundred entities and a few hundred bodies, instead
of the 2,703 statements of std.

The library is not read at all when its identity is fixed and every module
of the program holds at step 3. Then a check reads the store and the
program's own files.

Others do this too:

- rustc's `rmeta` keeps its tables as `LazyTable`, decoded by `DefId` when
  asked.
- GHC typechecks the declarations of an interface lazily, and decides
  whether to compile a module again from the hashes, kept in the `.hi`, of
  what the module used.
- Lean's module system: proofs are private, a `def`'s body is private
  unless `@[expose]`, and a change to private data rebuilds only its file.
  64% of mathlib4's data is private, and `import Mathlib` uses 48% less
  memory. Lake is getting a content-addressed cache, local and remote, that
  hits when transitive inputs differ but what was read did not.
- Coq's `.vos` holds the statements and skips opaque proofs.
- salsa's durability (rust-analyzer): queries that read only std are not
  checked again when the user's files change. Without it that check took
  about 300 ms per edit.

## Many processes at once

- **SQLite in WAL mode.** Readers never wait. One writer writes at a time.
  A write is a short `BEGIN IMMEDIATE` transaction per module. A deferred
  transaction that reads and then writes can fail with
  `SQLITE_BUSY_SNAPSHOT`, which the busy handler does not retry.
- **Short reads.** A run never keeps a read transaction open across
  modules. A reader that is always active stops a checkpoint from
  resetting the WAL, which then grows without bound (sqlite.org/wal.html).
  Measured below: 204 MB of WAL after eight processes. At the end of a run
  the writer asks for a passive checkpoint, and `journal_size_limit`
  truncates the file.
- **Work in progress.** A process that is about to elaborate a module takes
  an exclusive `flock` on one of 1024 lock files, chosen by the module key.
  A second process that reaches a module with the same key finds the lock
  held. It waits for it, with a time limit, then looks the module up again
  and takes what the first one wrote.
  - The system releases the lock of a process that dies.
  - A process holds at most one lock and waits only while it holds none,
    so no cycle of waits can form. Nix found such deadlocks when processes
    waited while holding, and polls since 2009.
  - Two modules that share a lock file cost a wait, never a wrong result.
  - The lock files are never deleted, so there is no race between unlink
    and lock.

  Nix (`waiting for lock on ...`) and Zig (a lock on each manifest of its
  global cache) do the same.
- **Threads.** Inside one process, each thread has its own read
  connection, and one thread writes.
- **GC.** At most once a day, by the process that finds the GC lock free
  without waiting, as Cargo does with its SQLite tracker of
  `~/.cargo`:
  1. delete the entries, holes and verdicts not used for 30 days, or the
     oldest past a size limit;
  2. delete the pieces no row names;
  3. run an incremental vacuum.

  A store whose compiler was not run for 30 days is deleted whole.

## Use cases

Base times: a check of std alone on this 4-core machine takes 26 s with no
cache. With the prototype's cache and every statement found, it takes
8.9 s: 5.4 s in the kernel, 1.5 s in the statements taken and 1.2 s in the
statements the prototype does not keep, declarations among them. The estimates add
what the steps above leave: the elaboration and kernel time of what is
done again, from the probe's times, and the costs measured below.

| case | no cache | prototype | this design, estimated |
|---|--:|--:|---|
| check again, nothing changed | 26 s | 8.9 s | under 0.1 s: stat, 34 module rows, 25,836 reads |
| a body changes, its type stays | 26 s | about 9 s | median 7 ms; under 0.1 s for 73% of the statements of std, under 1 s for 92%, over 10 s for 1% |
| a declaration changes | 26 s | 9 s or more | median 76 ms; under 0.1 s for 53%, under 1 s for 82%, over 10 s for 3% |
| a new worktree at a commit checked anywhere on the machine | 26 s | 8.9 s | as nothing changed, plus lexing every file once: 0.1 to 0.3 s |
| a branch switch, a rebase, a bisect | 26 s | 8.9 s and up | the statements that differ, and their readers |
| N worktrees checking the same commit, cold, at once | N × 26 s of CPU on 4 cores | the same | about 26 s once; the others wait at each module and take it |
| a program over std | std's time first | std from the cache | std's files never opened; the interface rows it reads and the bodies it unfolds |
| CI on a fresh machine with the team's store | 26 s | 26 s | as a new worktree |
| `dump core` | 26 s | 9 s | about 1 s: every piece read, no kernel |
| a new compiler build | 26 s | 26 s | 26 s: a new store; `verify` is for this |

The two rows of an edit come from a script over the probe's files, gone
since and kept in git, over every statement of std at 80533e06a: the
statement and each statement that read what it made are elaborated and
checked by the kernel again, and their share of the probe's time is taken
of a 26 s check. The statements that
read only those, and everything else, stay as in the first row. Before the
holes are kept; with them, a statement done again keeps the decisions of
the problems that did not change, about half of its time.

The costly edits are the definitions the checker computes with inside
types. A change to the body of `Lt`, `Not`, `u64`, `sub`, `append` or
`length` reaches 350 to 990 readers that unfold it; a change to the
declaration of `Unit`, `Eq`, `Nat`, `Le` or `Width`, 1,100 to 2,700
readers. Each of them changes what the types of its readers mean, so every
checker of dependent types must check them again. A proof whose body
changes has no reader done again: its readers see its type.

## Edge cases

Source and keys:

- Whitespace, comments, blank lines, CRLF, tabs: the key holds, and places
  are tokens.
- A statement moved within its module, or new statements around it: the
  key has no position.
- Two statements of the same text under two names: one entry, two
  entities.
- A file renamed or a module moved: its statements keep their keys, and
  the name reads of their readers decide.
- Unicode identifiers: the key holds the bytes the lexer gives.
- A statement with a diagnostic: kept with its diagnostics, and its key
  also holds its module's path and its own name, since the messages
  write names. It is not shared between programs.
- A doc comment: a comment, out of the key. If tools show it, it is in the
  interface row.

What a statement reads:

- A new name that shadows: the name read holds what the name reached, and
  a lookup that found nothing is a read too.
- Members and fields: read by the type they are asked of.
- Builtins, statics, devices, actions: by the entry asked.
- A scan or a search over the library: through an index, as above.
- Universe levels: an entry keeps its own levels and constraints. A read of
  the global constraints is a read.
- Fuels: counted, never timed. Nothing in a check may depend on a clock.
- The target (`--target`) and options that change a check: each is a read,
  so two worktrees on two targets share a store.
- What is chosen at compile time (`lang.md` 2.15) is computed from terms
  only. A computation that reads a file or the environment would have to be
  a read of its own.
- A statement that makes several globals (the parts of an `async`
  function, a record and its fields, a type and its constructors): the
  entry lists them all in order.
- A global whose id is taken while its own body is made: the entry names
  it by its slot.
- A body that differs only in the names of binders: the same shape hash.

The store:

- Locked for long by a stuck process: after `busy_timeout` the run goes on
  and writes nothing.
- A full disk, a read-only directory, no home directory, a build sandbox:
  the run goes on with no writes, and says so once.
- A broken file (`SQLITE_CORRUPT`): moved aside, and a new one made.
- A network file system: WAL needs memory shared on one host
  (sqlite.org/wal.html), so the store is off there. `statfs` tells.
- Containers on one host sharing a directory: WAL works. Containers on
  two hosts: they must not share it.
- A process killed in a write: the transaction rolls back.
- A pid reused: nothing uses pids; locks are `flock`.
- The clock set back: only GC reads dates, and it only deletes later.
- A schema change: in the file name, so a new file.
- A large piece (a table of a megabyte): a blob, read when asked.

## Hashers measured

`bench/hashbench`, on the Xeon of this machine at 2.8 GHz, with AES-NI and
AVX-512 and no SHA extensions. Nanoseconds per hash of a distinct message:

| hasher | 16 B | 64 B | 256 B | 1 KB | 1 MB, GB/s |
|---|--:|--:|--:|--:|--:|
| std `DefaultHasher` (SipHash-1-3, 64 bits; the prototype) | 18.8 | 29.7 | 75.9 | 262 | 4.1 |
| SipHash-1-3, 128 bits (rustc's fingerprints) | 16.9 | 29.1 | 77.5 | 273 | 3.9 |
| SHA-256, no SHA extensions | 260 | 511 | 1222 | 4132 | 0.27 |
| BLAKE3, the crate | 75.8 | 59.3 | 244 | 901 | 6.4 |
| XXH3-128 | 4.9 | 7.4 | 20.2 | 32.6 | 55.6 |
| GxHash-128 (AES) | 3.2 | 3.8 | 8.1 | 19.9 | 40.9 |
| BLAKE3, one block, ours, scalar | 106 | 136 | – | – | – |
| BLAKE3, one block, ours, 16 messages per AVX-512 call | – | 25.5 | – | – | – |
| AES rounds, one per 16 bytes, ours | – | 1.6 | – | – | – |

A DAG of hash-consed nodes, each hashed from a tag, a payload and the
hashes of up to four children; nanoseconds per node:

| hasher | 256K nodes, in cache | 4M nodes | collision-resistant |
|---|--:|--:|---|
| std `DefaultHasher` | 37.7 | 64.4 | no |
| BLAKE3, the crate | 105.8 | 127.6 | yes |
| BLAKE3, ours, 16 nodes of a level per AVX-512 call | 40.4 | 98.8 | yes, the same output |
| XXH3-128 | 19.8 | 47.3 | no |
| GxHash-128 | 19.2 | 35.3 | no |
| AES rounds, ours | 10.4 | 26.8 | no |

What this says:

- On a node, BLAKE3 costs about 100 ns and the fast hashes 10 to 20 ns.
  A hash of our own with AES rounds is the fastest, and whoever knows its
  constants can steer its state: it finds no collision by chance and
  stops none on purpose.
- BLAKE3's own trick, many inputs side by side in SIMD, applied to the
  independent nodes of one level, gives BLAKE3's exact output (the bench
  checks it against the crate) 2.6 times faster in cache. It would be code
  of our own for 0.3% of a cold check, so it is not taken.
- A cold check of std ends with 695,529 terms in the store. Hashing all of
  them with the crate is about 75 ms of 26 s. A check with everything
  found hashes only the tokens of changed files.
- The SHA extensions are missing here, as on many servers, and SHA-256 is
  then 8 to 23 times slower than BLAKE3. Bazel offers BLAKE3 in place of
  SHA-256 for its digests.

## SQLite measured

`bench/sqlite.py` (Python's `sqlite3`, so each call carries about 1 µs of
Python), the 2,285 entries of the prototype for std and examples: 50.5 MB,
a median of 10 KB, 35% of that with zlib at level 1.

- A point read by a 32-byte key: 4.0 µs. With its 10 KB blob: 15.8 µs. The
  same blob from a file of its own: 11.6 µs.
- Existence of 2,000 keys, 500 to a statement: 4.8 ms.
- A write: 115 µs an entry, in one transaction of 30,000.
- 1, 4 and 8 processes, each doing 50 modules of 200 reads and a
  transaction of 20 writes: 0.34 s, 0.54 s and 1.07 s of wall time; 0 s,
  0.11 s and 1.78 s waiting for the write lock, summed over the processes.
  The WAL reached 204 MB, with no checkpoint able to reset it.

The store is not where the time goes: a check with everything found reads
a few thousand rows.

## Order of building

Each step keeps the evidence of `prototype.md`. Diagnostics and core dumps
must be the same as with no cache, over std and examples, the three edit
pairs and the tests of `lus_elab` and `lus_core`. Each step says what it
gives.

1. **The base.** A crate `lus_cache` holds the store and knows only bytes
   and hashes: SQLite through `rusqlite` (bundled), BLAKE3, the schema,
   the connections, one transaction per module, the read-only stores, and
   the locks (`std::fs::File::lock`, in std since Rust 1.89). `lus_core`
   gets `Hash` and a hasher with a context for each kind, in place of
   `DefaultHasher`. Places are kept as tokens. `LUS_CACHE=verify` comes
   now, since it is what finds a missed read in every later step. Gives
   the prototype in one store shared by every process of the machine.
2. **Verdicts of the kernel.** `lus_kernel` reads the signature and the
   terms of other globals through a record of its own: type, body, whether
   there is a body, type former, constructor, the entry in the table of
   actions. `check_program` gives each global's reads and takes the
   globals whose verdict was found. A cycle is one verdict. The key is the
   shape hashes of type and body and the hash of what `CheckInfo` holds
   of the global. The checks of the whole program (levels, `main`) run
   every time over what the entries keep. Gives std with everything found
   in about 3.5 s instead of 8.9 s.
3. **Declarations and statements with diagnostics** in entries. Gives
   about 2.3 s.
4. **Modules.** The module row with the reads of its statements, the
   `stat` table, the std of the compiler as a fixed library. A module that
   holds makes its entities from the interface rows, with their types and
   no bodies. The first statement of the run that has to be elaborated
   brings in the bodies of what it can reach, as the prototype does now
   (about 0.34 s for all of std). Gives a check with nothing changed
   under 0.1 s, and an edit at about 0.4 s plus its own work.
5. **Slots and the binding.** Reads and pieces name entities by slot, and
   an entry is taken under a one-to-one binding. Gives the same entry to
   the same text in any program, renames and moves that keep their
   entries, and two types declared alike kept apart.
6. **Locks for work in progress.** Gives N worktrees on one commit at the
   cost of one.
7. **Decided holes** by their problem, keyed in `lus_decide`'s canonical
   form, with the definitions the decision unfolded and the lemmas it
   asked. Gives about half of what an edit elaborates again.
8. **Bodies when asked.** Pieces read into a base layer of the store:
   ids of their own, added through a shared reference, never undone by a
   rewind, so the evaluator can bring a body in while it runs. Gives a
   program over a library the cost of what it reads, not of the library.
9. **GC.**

## Sources

- Lean module system: https://lean-lang.org/doc/reference/latest/The-Module-System
  and Sebastian Ullrich, 2026: https://lean-lang.org/presentations/20260424_INRIA/
- lean4 issue 416, signatures apart: https://github.com/leanprover/lean4/issues/416
- GHC recompilation and ABI hash: https://tweag.io/blog/2022-11-03-blog_recompilation/
- GHC lazy interface declarations: `GHC.IfaceToCore`,
  https://hackage.haskell.org/package/ghc-9.8.2/docs/src/GHC.IfaceToCore.html
- rustc `rmeta`: https://doc.rust-lang.org/nightly/nightly-rustc/rustc_metadata/rmeta/index.html
- rustc's `DefPathHash` and its check for collisions: https://doc.rust-lang.org/nightly/nightly-rustc/rustc_hir_id/definitions/struct.DefPathHash.html
- Coq `.vos`: https://docs.rocq-prover.org/v8.11/api/coq/Coqcargs/index.html
- salsa durability: https://rust-analyzer.github.io/blog/2023/07/24/durable-incrementality.html
- Unison unique types: https://unison-lang.org/docs/language-reference/unique-types
- Cargo's tracker of its global cache: https://doc.rust-lang.org/nightly/nightly-rustc/src/cargo/core/global_cache_tracker.rs.html
- Zig's cache manifests and locks: https://github.com/ziglang/zig/issues/1416
- Nix, two builds of one path: https://github.com/NixOS/nix/blob/00a567588e43b51944a9b91c1e890bda27773aed/doc/manual/expressions/simple-building-testing.xml
- SQLite WAL: https://www.sqlite.org/wal.html
- BLAKE3 output length and security: https://github.com/BLAKE3-team/BLAKE3/issues/168
- Bazel's BLAKE3 digest: https://github.com/bazelbuild/bazel/pull/18658
- SHA-1 chosen-prefix collision: https://eprint.iacr.org/2020/014.pdf
- mathlib's cache by hash of file and imports: https://github.com/leanprover-community/mathlib4/commit/01a2153b1daa21e2a309e795c3d259bba5e77a27
