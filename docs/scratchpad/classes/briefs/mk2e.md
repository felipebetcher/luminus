# MK2e: a lend lent on, and dependent tuples, in the kernel

Read the rows MK1f, MK2c and MK2d of `plan.md` section 7 (the decision
on lending on is in MK2d's row), `reviews/mk2.md`, `reviews/ml1.md`,
`lang.md` 2.10 and 4.6 ("Passing a lend on", "The body"), and
`docs/scratchpad/compiler/m7.md` "Why a second checker" (the kernel
reads neither `lus_core/src/check` nor `lus_elab`).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **Lending on** (`lus_kernel/src/lends.rs`): a lend whose place goes
   through a lend variable (`s = mut w.deref`, `r = ref w.deref`, and a
   lend of a place under them) lends `w`'s cell on. An access through
   `s` is through `w` as well, so `w`'s own cite does not block it; a use
   of `w` (read, write, lend, passed on) while `s` is alive is refused as
   now. Cases: `s = mut w.deref; write s.deref = 1; w` passes; the same
   with `read w.deref` before `s`'s last use is refused; a chain `t = mut
   s.deref` from `s` from `w` too.
2. **Dependent tuples** (`typing.rs`, `matching.rs`): a `match` on a read
   of a dependent tuple `T = (p: u64, r: Ref(u64, p))` with a hypothesis
   `Eq(T, read q.deref, (p, r))` is `Mismatch` today, and a catch-all
   branch on a tuple is `Malformed`; both type as `lang.md` 2.10 and 2.6
   say. Find the cause (likely the dependent field's `Place::Cell` of an
   earlier field, row MK1f) and fix it.

## Tests

`tests/refuse/lends.rs` and `tests/refuse/cells.rs` (or `tests/matching.rs`):
one refusal and one accepted control per item.

## Owns

`lus_kernel/src/{lends,typing,matching,value,eval}.rs`,
`lus_kernel/tests/{lends,matching,refuse/lends,refuse/cells}.rs`.
Nothing else.

## Budget

About 200k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
