# MK1b: the kernel's content discipline

Your WP is MK1b of `c3.md` (read `c3.md` 1.1, 1.4 and MK1b), with
`c5.md` 3.1 (the rebinding after a block, a `match` and a loop: "How a
change leaves a block, a `match` or a loop"). Read `reviews/mk1c.md` 5
(a twin holding any value is accepted today), the rows MK1a to MK1f,
ME1a1d to ME1a1h of `plan.md` section 7, `lang.md` 2.10, and
`docs/scratchpad/compiler/m7.md` "Why a second checker" (the kernel
reads neither `lus_core/src/check` nor `lus_elab`). Read the core terms
the elaborator makes today: `lus check` with the dump of a few programs
of `lus_elab/tests/elab_cells.rs` shows each operation and the twin
bound after it.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

`lus_kernel/src/contents.rs`, a pass over each body in order with the
twin map, hooked beside the others:

1. **A twin rebound to what its operation prescribes, and nothing
   else** (`c3.md` 1.1 "Every operation rebinds the twin"): after a
   write, `.Init(e)` or `update(twin, nat(i), .Init(e))` or the record
   with the field replaced; after a `1` read, `.Uninit`; after a call
   with `m = mut place`, the callee's `m_out`; after a block, a `match`
   or a loop, the projection of its tuple (`c5.md` 3.1); a parameter's
   twin as its signature states. Any other `Let` of a twin is refused.
   This closes `reviews/mk1c.md` 5.
2. **A runtime read** needs the twin's content `.Init` (the closure of
   the facts in scope, with the lemmas the elaborator applied as its
   proof); **a write** to a `One` cell needs it `.Uninit`; **a field
   write** needs the record full.
3. **At `}` and at `free`**, a cell's content `.Uninit` or of class
   `Many`; a forget only on a `Many` cell.
4. **A `static` cell** has no twin; a `Ptr(T, stack)` does not leave its
   frame.
5. `tests/mutants.rs`: `DropTwinRebind`, `TwinToUninit` (must refuse),
   `ForgetMany` (may accept).

Where the elaborator makes a twin in a shape this list does not name,
report it with the program, do not accept it.

## Tests

`tests/refuse/contents.rs` (new, with the fixture of
`tests/refuse/cells.rs`) and `tests/contents.rs`: a refusal and a
control per item. Acceptance: `compiler/check.sh` passes; `lus check`
on `std` and `examples` gives no new error, and every accepted case of
`lus_elab/tests/elab_cells.rs` you run through `lus check` still passes.

## Owns

`lus_kernel/src/contents.rs` (new), `lus_kernel/src/lib.rs` for the
hook and new `Why`s, `lus_kernel/tests/{contents,mutants}.rs`,
`lus_kernel/tests/refuse/contents.rs`, `lus_kernel/tests/refuse/main.rs`
for the new module.
Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
