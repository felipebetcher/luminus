# Round: classes

`lang.md`, `rationale.md`, `std/` and `examples/` are in the language of this
round: classes on types, cells and contents, places, lends, `Const`, modules
as values, traits as records, `Host`. The compiler is not there yet. The
round closes when it is. The notes this file replaced are in git at 22e6b4f.

## Done when

- `compiler/check.sh` passes, with no ignored test and no entry in a `LATER`
  list.
- `lus check --root std=std --root examples=examples std examples` reports
  nothing, in under a second in release, the kernel included.
- Every program of `examples/` and `compiler/tests/build/` builds and prints
  its `.expected`, with and without attributes. The differential test and
  the mutants pass: no mutant that must be refused is accepted.
- The hot loop of `binary_search.lus` is at most 10 instructions on arm64
  and 12 on x86-64, measured again.
- `compiler.md` says what the code is, and this folder is deleted.

## Where it stands

Measured at 22e6b4f. Measure again before trusting it.

- `compiler/check.sh` fails: 6 tests fail, 4560 pass, 109 are ignored. About
  91 of the ignored wait for lends (`lang.md` 2.10, 4.6), 68 of them in the
  backend.
- One of the six is a soundness hole: the kernel accepts the next turn's
  read of a cell a loop changed and did not carry
  (`lus_kernel/tests/contents.rs`).
- `lus check` on the library gives 12 errors in 0.5 s. LUS3002 at
  `vec.lus` 55, 90, 115, 254, 271, 284, `chain.lus` 71 and
  `binary_search.lus` 165; LUS9001 at `vec.lus` 176 and `chain.lus` 133;
  LUS2001 at `chain.lus` 100; LUS9003 at `binary_search.lus` 128.
- No program of `examples/` builds: each stops at `vec.lus` 55.

## What is left

1. **Contents and lends** in the elaborator, the core and the kernel: the
   six tests, the twelve library errors, the tests that wait for lends.
   Known to be missing in the elaborator: a twin empty at both ends of a
   loop is not carried; a local given as `mut x` is not rebound to the value
   the writer leaves; a call that writes cannot be the scrutinee of a
   `match` (`vec.lus` 176); a pattern on a lend takes one constructor, and
   more branches, `as` on a writer and a scrutinee that is not a variable
   are LUS9001; `Mut e -> U` on a field, a binding or a result. Each proof
   the library got wrong is fixed in the `.lus`; a rule never bends for it.
2. **The backend**: `main` lending the `Host`, the examples built and run,
   the programs the build refuses (LUS6005, LUS6008), the `pub` definitions
   of the root module as C symbols with a re-export as an alias, a data
   symbol for an `extern` value with a size, `const` over a key computed at
   the instance (LUS9003 today), an owned parameter given back in place
   (`lang.md` 5).
3. **The corpus**: every ignored test and `LATER` entry gone or reported
   with the rule that keeps it out, the dump snapshots made again and read,
   the differential generator writing every shape in the current syntax,
   every mutant that must be refused refused, the known disagreements of
   the two checkers read again, parity measured and its files blessed.
4. **The close**: `compiler.md` against the code, what is owed written
   where the next round finds it, the speed, this folder deleted.

## For the owner to decide

- Which allocation identity a `Ptr` field of a `type` has, as `Vec.buf`.
  Today the elaborator makes no identity: the lend pass and the kernel read
  one when a `Ptr` type carries it, and only hand-built terms do.
- How a cell known full only by a fact is read (`vec.lus` 90, 115, 254,
  `chain.lus` 100): a twin full on entry in the value shape, or "a read of
  a cell full of `v` is `v`".
- Which parameter a function gives back in place (`lang.md` 5).
- Whether a local that shadows a global is LUS2032.

Where the documents disagree, found while they were shortened and left as
written:

- `lang.md` 2.5 says `self` in a lambda is the enclosing function; the
  LUS5002 row says it is the loop; 2.14 says the innermost of the two.
- 2.6 has a pattern follow the class of the value it takes apart; 2.3 and
  2.4 key the form on the class of the constructor's type. They differ for
  `x: 0 Option(u64)`.
- 2.3 calls `Option(T)` a runtime callee and lists `Option(u64)` under the
  erased ones.
- A write in a loop: 2.7 and 2.14 speak of a variable from outside, 2.10 of
  a cell from outside, which also covers a pointee and an array cell.
- How a writer is passed: 5 says as an owned parameter that comes back, and
  also as the address; 4.6 and `rationale.md` 5 say the address.
- 2.5 says a function type carries no mark on its binders; 1.2 and 2.3 have
  them.
- 5 names a twin and a `Place`, which `lang.md` defines nowhere.
- `rationale.md` 2.12 describes integers `lang.md` does not have: `Int`,
  `*`, `%`, `add_wrap_u64`, `mul_u64_checked`.
- `rationale.md` 4.6 rejects a lend of class `1`; `lang.md` 4.6 has `Mut e
  -> U` of class `1`, which may die unused.
- `rationale.md` 2.10 says no record has fields that disagree; `lang.md`
  2.7 lets a local record be invalid in the middle of a change.
- `rationale.md` 3.1 says the arithmetic search has no limit; the code has a
  budget of work, and past it the hole is LUS9003.
- A kernel test cites 1.2 for "`1` before a type of a class not known is
  accepted", which 1.2 does not say.
- The code still names the old plan in `compiler/Cargo.toml`,
  `lus_cli/tests/robustness.rs`, `lus_backend/src/llvm/facts.rs` and
  `lus_backend/src/rir/parse.rs`.

## Reported, not confirmed

From the reports of earlier work. Some are fixed since. Each one that still
reproduces becomes a test before anything else is built on it.

Sound or not:

- The core accepts a record given back with an emptied pointer, and a block
  branch that empties a cell and then gives its pointer back.
- A record that lends into itself, moved out of its heap cell.
- The kernel misses a cell beside `ref s.p.deref` when the root is a `Ptr`
  cell at its allocation. The core and the kernel disagree on the root.
- A local recursive type function that names an outer cell directly.
- The promise of a `Mut e -> U` kept where the lend ends (LUS4011).
- A stored pointer that is not a variable is not checked.

Refused and should pass:

- A lambda that writes a captured array and reads it (LUS4004, LUS2002).
- `mut x = 1` and `mut r.item = 5` (LUS2002).
- A result type that states a pointee (LUS9003); a stated content passed to
  a callee (LUS2001).
- A recursive function with writers on a fuel: no exit tuple.
- Branches nested in a block that each fill a cell, with an empty message.
- A ghost reader locks the whole cell. A type whose arguments grow at each
  nesting ends at the walk's limit. A reader of `s.p.deref` is LUS4013.
- A fuel inferred across a cycle of forward declarations (LUS5001), and a
  call by the forward name in a function that has a label.
- `Mut Const u64` is LUS9001 where LUS4015 is due.
- A twin a `match` leaves does not convert with itself where the pointer is
  given back.
- An array with `update`s of stuck contents is not settled. Twins keyed by
  an index are decided apart only by variable.

Smaller:

- Hole goals print without module paths; pass errors print the wrong
  module; twins print as `_`; the core printer writes `n: const u64` and
  `p.val`.
- A tuple index against a tuple index is not split. A let-bound tuple is
  still defined as `(x, y)` in the kernel.
- `abort` counts as an exit. A stack pointer in a loop state is reported by
  both passes. A loop's own result is not checked in the kernel, and a whole
  local array moved inside a block gets no twin.
- `Value` drops by recursion. `const count_down(n = 100000)` takes 1.8 s.
  No test compares the step counts of the two evaluators.
- `lus check --root case=.` prints "lus: : not found".
- Names from before `Content`: `cell_ty`, `full_cell`, `lus_decide::cells`.
  `FreeArray` and `ERASED_*` in the backend. Stale dump snapshots of
  `prelude` and `machine`.
- The mutant "used binding at `0`" needs a new shape: mutate what the
  binding writes in the term.

## Out of this round

`lang.md` states these, and the compiler refuses them in the words of the
language.

- Threads and runtimes: `Thread`, `spawn`, `join`, `Runtime`. The C ABI of
  a generic `spawn` is not decided.
- `Ref Const e` on anything but a string literal (LUS9004), constants that
  change, the checker's memory, functions with a `Const` result.
- `files`, `File`, `fopen`, `fclose`: `i32` does not exist.
- `[a, ..rest]` as a pattern.

## Under discussion

Not rules yet.

- **Address and permission apart.** `Addr(p)` at runtime and copyable,
  `Own(p, c)` and `Free(p, id)` ghost and linear, `Ptr` their junction.
  Open: where the `Own`s live, number and address conversions, how the
  content facts move.
- **Freezing the heap.** `Ref Const` over a result that holds `Ptr`s: the
  blocks moved into static data and the tokens consumed there (C++ P1974).
- **Integers.** An `Int(w)` family in `machine.lus`, the externs generic in
  the width and lowered per width, `pow2(w)` in 3.1, one `Ord` instance and
  one `sum` for every width, the wrapping operations, `mul`, `div`, `mod`.
  Whether a string literal may also be a `List(Char)` waits for `Char`.
- **`rc.lus` and `pool.lus`.** The one place a reader count is written:
  `Ptr(T, id, out = k)` with `k` counted handles out, `share` and `unshare`
  as `0 function` externs to `succ(k)` and back, `free` asking `k = 0`, a
  `count: u64` field tied to `k` by an `Eq`. It adds a parameter to `Ptr`.
- **Lazy iterators.** An `Iterator(I)` record whose `next` carries the
  termination evidence, and `map`, `filter`, `count` as functions over it.
  A cursor holds a reader, `view: Ref Array(T, n)`, with an index and its
  bound; `next` gives the item and the cursor back; the reader dies when
  the cursor is taken apart.
- **A runtime library.** `Event`, `Step(S, T)`, the `threads` instance, and
  I/O operations that move a buffer's permission into the operation and
  give it back with the completion. Readers of one buffer, one per thread,
  kept in an `Array` of handles: the buffer is read-only until `join_all`
  consumes it. Whether the checker's memory gives its `Heap` through a
  `Host` it owns.
- **Types from data.** `Record(tele)` and `Inductive(ctors)` behind the
  tuple type and `type { }`, a `Tele` in the prelude, `field(r, name)` with
  a closed name, no `match` on `Type`.
- **A typed `print`.** `fmt: Const List(Char)` and the fields as keys, the
  `Display` instances passed in a record. Needs the two above.
- **An instance by value as an expansion**: whether a definition compiled
  per key is inlined at the call. For `lang.md` 5.
- **The closure of 3.2 and definitions.** Two calls convertible only after
  unfolding are two leaves. Whether to unfold once, and at what cost.
- **`pop` for `Vec`**, and a lint for `*` on a field that holds a resource.
