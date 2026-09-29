# MK1e: the kernel takes the runtime index of a place

A review of places in the elaborator (`reviews/me1a1.md` finding 3)
found that the kernel refuses every array read and write the elaborator
makes: the place carries the index as written, a `u64`, and the kernel
checks it against `Nat`. Decided: a place carries the runtime index as
written, a `u64`; the checkers compare indices, and ask for bounds and
apartness, through `nat(i)`; the kernel takes an index of type `u64` in
a place that runs, and a `Nat` in an erased one. Read the review's
finding 3, the rows MK1a, MK1c and MK1d of `plan.md` section 7, and
`lang.md` 2.10 ("Arrays"). You build the kernel apart from the checker
(`docs/scratchpad/compiler/m7.md`): do not read `lus_core/src/check/*`
or `lus_elab`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to build

In `lus_kernel/src/cells.rs`: an `Index` step's term is a `u64` where
the place runs and a `u64` or a `Nat` where it is erased; bounds
(`in_bounds`: a local `Lt(nat(i), n)`, or both closed and decided) and
apartness (a local `Not(Eq(Nat, nat(i), nat(j)))`, or two different
closed numbers) read `nat(i)` of a `u64` index; two places convert when
their indices do, `i` against `i`.

## Tests

`lus_kernel/tests/refuse/cells.rs`: a read and a write at a `u64` index
with its bound in scope accepted and without refused; the program of the
review, `x = buf[2]` with `buf: Array(u64, 4)` as a parameter, accepted;
apartness of two `u64` indices by a proof over `nat`. The existing tests
with a `Nat` index keep passing where the place is erased, or move to
`u64`. Acceptance: `compiler/check.sh` passes, and `lus check --root
case=DIR --root std=../std DIR/main.lus` on a program that reads and
writes an array parameter at a closed index reports nothing (paste it).

## Owns

`lus_kernel/src/cells.rs`, `lus_kernel/tests/{cells,refuse/cells}.rs`.
Nothing else.

## Budget

About 100k tokens. If you launch an agent to build, write or fix, launch
it on Opus; a reviewer or a helper that searches runs on Sonnet; tell it
this rule.
