# ML1c: citing through a stuck type, and parameters lent on

Read the rows ML1b and MK2e of `plan.md` section 7 and
`lus_core/src/check/lends.rs`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build

1. The row ML1b's decision: the limit of 8 unfoldings goes. A type
   stuck on a variable (an application that does not reduce) is not
   unfolded; it cites every place its arguments name and every cell the
   types of the variables in it cite. The three `lus_cli` tests that
   unfolded until LUS9002 pass; a place named only deep in a stuck type
   is cited (a test that the old limit missed).
2. A parameter whose type names another parameter's `.deref` is lent
   on from it (the row MK2e: the kernel lacks it too; do the core's
   side): an access through it is through that parameter as well.
3. The apartness of two indices shared with `lus_core/src/check/typing.rs`
   instead of copied: make `typing.rs`'s `decided_apart` and its helper
   `pub(crate)` and call them (that one edit of `typing.rs` is yours).

## Tests

`lus_core/tests/lends.rs`: a refusal and a control per item.
Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples` gives no new error (15 LUS9001).

## Owns

`lus_core/src/check/lends.rs`, `lus_core/src/check/typing.rs` for item
3, `lus_core/tests/lends.rs`. Nothing else.

## Budget

About 150k tokens, a hard limit.
