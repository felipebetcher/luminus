# MK1f: the kernel's cells, fixed

Your WP fixes the findings of `reviews/mk1c.md` in `lus_kernel`, as
each one's decision says. Read `reviews/mk1c.md` and `reviews/mk1a.md`,
the rows MK1a, MK1c, MK1d, MK1e and MK2c of `plan.md` section 7,
`c5.md` 3.1, `lang.md` 2.10, 2.12 and 4.6, and
`docs/scratchpad/compiler/m7.md` "Why a second checker" (the kernel
reads neither `lus_core/src/check` nor `lus_elab`). The reviewer's
probes are in the path `reviews/mk1c.md` gives: start from them.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. Finding 3, the time of a stuck read (`eval.rs`, `conv.rs`, `value.rs`).
2. Finding 1, `[e; n]` with an item of class `1` (`marks.rs`).
3. Finding 2, the layout-relevant parameters (`cells.rs`).
4. Finding 4, no twin through a `Ptr` into `static`.
5. Finding 6, a field of class 0 by its type out of the layout.
6. From the row MK2c: a dependent tuple value's field that names an
   earlier field's cell (`Place::Cell` of it) is typed by that field's
   value, so `(q, ref q.deref)` checks against `(p: Ptr(u64), r:
   Ref(u64, p.deref))`.
7. Finding 8, if it fits.

Then write the core's side of 3 and 1 as `.lus` programs (or core
terms through `lus_core`'s own tests, run, not added) and report
whether the core accepts them: you do not fix the core.

## Tests

`tests/refuse/cells.rs` (and `tests/cells.rs` where it fits): one
refusal and one accepted control per finding, and finding 7's pairs
(a lend and a twin key past the bound, refused; within it, accepted).

## Owns

`lus_kernel/src/{cells,marks,typing,eval,conv,value}.rs`,
`lus_kernel/src/lib.rs` for a new `Why`,
`lus_kernel/tests/{cells,refuse/cells}.rs`. Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
