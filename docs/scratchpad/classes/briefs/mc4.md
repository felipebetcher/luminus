# MC4: the core's lends and contents, what is owed

Read the rows MC3 and ML1f of `plan.md` section 7 (each lists what is
owed), `lang.md` 2.10, 4.6 and 5, and
`lus_core/src/check/{contents,lends,usage,erased,mod}.rs`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.
   Another agent writes `lus_elab/**` and
   `lus_core/src/{quote,eval,value}.rs`, `check/{typing,closed}.rs`;
   another writes `lus_kernel/**`: do not touch them.

## What to build

1. The row MC3's owed: after a `match` whose branches leave different
   contents, a read is accepted when every branch left the cell full
   (decide fullness per branch, not on the stuck projection); an
   `abort` (or any call that does not return) as a block's last term is
   no exit for LUS4006; a twin nothing prescribes is a user error
   (LUS7xxx is the kernel's; pick the code of `lang.md` 6 that fits, or
   LUS9001 naming what is not built), not LUS9003.
2. The row ML1f's owed: `lends::check_body` takes the definition's id
   and cycle from its caller (`usage.rs`, `erased.rs`) instead of
   scanning globals; a `Ptr(T, stack)` passed to a tail call is LUS4013
   in the lends pass too; `allocation()` takes a place value as the
   allocation, not only a variable.

## Tests

`lus_core/tests/{contents,lends}.rs`: a refusal and a control per item.
Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples` gives no new error.

## Owns

`lus_core/src/check/{contents,lends,usage,erased,mod}.rs`,
`lus_core/tests/{contents,lends}.rs`, `lus_elab/src/passes.rs` for the
hook's arguments only. Nothing else.
