# MK2d: the kernel's lends, against the core's review

Your WP checks the kernel's rule of lends (`lus_kernel/src/lends.rs`)
against the findings of `reviews/ml1.md` (a review of the core's pass,
written apart from the kernel), fixes the ones the kernel has, and
builds what the row MK2c of `plan.md` section 7 owes. Read
`reviews/ml1.md`, `reviews/mk2.md`, the rows MK2, MK2b, MK2c of
`plan.md` section 7, `c5.md` 3.2, `lang.md` 2.10 and 4.6, and
`docs/scratchpad/compiler/m7.md` "Why a second checker" (the kernel
reads neither `lus_core/src/check` nor `lus_elab`).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. For each of `reviews/ml1.md` 1 to 6 and 8, write the reviewer's case
   as a kernel term (`tests/refuse/lends.rs` shows how) and run it.
   Fix, as the decision says, each one the kernel gets wrong; report
   each one it gets right, with the test that pins it.
2. From the row MK2c: a record that lends into itself (P10, allowed
   when built in place in a heap cell) moved out of its heap cell is
   refused (LUS4013); a reader in a ghost position of a type's argument
   locks nothing (`lang.md` 2.10), so `Ends(ref table)` leaves `table`
   writable.

LUS4011 is not yours: it needs the `mut` parameter's exit twin, which
the elaborator does not make yet.

## Tests

`tests/refuse/lends.rs`: one refusal and one accepted control per item.
Acceptance: `compiler/check.sh` passes.

## Owns

`lus_kernel/src/lends.rs`, `lus_kernel/src/lib.rs` for a new `Why`,
`lus_kernel/tests/{lends,refuse/lends}.rs`. Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
