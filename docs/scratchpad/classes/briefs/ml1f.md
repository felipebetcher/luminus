# ML1f: the core's lends, against the kernel's parity round

Read the rows ML1b to ML1e and MK3 of `plan.md` section 7 (MK3 lists
what the core owes), `lang.md` 4.6 and 5, and
`lus_core/src/check/lends.rs`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.
   Another agent writes `lus_core/src/check/{contents,mod}.rs`: do not
   touch them.

## What to build

1. A lend of a local passed to a tail call of the global itself or of a
   global in its cycle is LUS4013 (today the core checks loops and local
   functions only: soundness). Tail positions as `lang.md` 5 and 2.14.
2. The cell behind a `Ptr` is rooted at its allocation argument in the
   core and at the path in the kernel: root it so both agree. A lend of
   `a` and `ref s.p.deref` with `s.p: Ptr(u64, heap, a)` overlap, and
   returning a reader of `s.p.deref` is not LUS4013 when `s` is a
   parameter (row ML1e: too strict today).
3. A `Place` argument of an opaque or extern type function: cite it as
   a writer (it is a place the type may lend either way), as a stuck
   type's places are.

## Tests

`lus_core/tests/lends.rs`: a refusal and a control per item.
Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples` gives no new error.

## Owns

`lus_core/src/check/lends.rs`, `lus_core/tests/lends.rs`. Nothing else.
