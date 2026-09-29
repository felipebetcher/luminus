# ME1a1b: the rest of places and twins in the elaborator

Your WP finishes ME1a1 (`briefs/me1a1.md`), which stopped at its budget.
Read `briefs/me1a1.md` whole (your items are among its own), the row
ME1a1 of `plan.md` section 7 (what is built and what is owed), `c3.md`
section 1, `c5.md` 3.1, `lang.md` 2.10 and 2.11, and the code ME1a1
wrote: `lus_elab/src/{places,twins}.rs` and their wiring in
`block.rs`, `expr.rs`, `call.rs`, `function.rs`, `ctx.rs`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **Literals and the `Content` coercions** (`me1a1.md`, "Literals"):
   `[a, b]`, `[e; n]`, `[]` by the expected type; `.Uninit` only where a
   `Content(T)` is expected; a `T` or a constructor of `T` there is its
   `.Init`; a `List(T)` where `List(Content(T))` is expected is
   `contents(items)`; a ghost `Array(T, n)` is its content, so
   `array_len` in `std/memory.lus` types (LUS2001 at `memory.lus:64`
   today).
2. **Local arrays**: a local `Array(T, n)` bound by a binding gets its
   twin (`contents` of the literal); reads and writes of its cells as
   for a parameter's.
3. **Twins of `Ptr` fields** of constructors and tuple types (the hidden
   twin field right after the field), bound with it by a pattern; this
   is the LUS9003 at `chain.lus:28` today.
4. **The `Decided` records** between two indices of one array, and the
   rule of `c5.md` 3.1 "Twins of array cells" (an index twin only where
   the index is decided apart); the kernel checks it (row MK1a).
5. **`Ptr`'s hidden fourth parameter** (`c3.md` 1.2): the allocation
   identity, made fresh by an `extern` that returns a `Ptr`, printed
   never.
6. The small items of the row ME1a1: a read of a `1` field inside a
   pointee rebinds the twin; the rebind of a function's tail expression
   is kept; `fill_twins` for an argument that is a path, not only a
   variable.
7. **`strict.rs` on twins**, and `lus_backend/tests/facts_lowered.rs`'s
   old programs rewritten or deleted with the reason.
8. **Fixtures** `compiler/tests/holes/ok/cells_*`: a `u64` cell behind a
   `Ptr` written and read, an array filled by writes and summed, a
   pointer to a pointer, a record in memory written by field, `x[i]`
   with its hole, a local array.

## Tests

`lus_elab/tests/elab_cells.rs`: one accept and one refuse per item.
Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples` reports no LUS2001 at `memory.lus:64` and no LUS9003 at
`chain.lus:28`, and every error left names what it waits for (paste
it).

## Owns

`lus_elab/src/{places,twins}.rs`, `lus_elab/src/{expr,block,call,matching,pattern,function,inductive,tuple,top,path,ctx}.rs`
for these parts, `lus_core/src/strict.rs` for twins,
`lus_elab/tests/elab_cells.rs`, `lus_backend/tests/facts_lowered.rs`,
`compiler/tests/holes/ok/cells_*`. Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
