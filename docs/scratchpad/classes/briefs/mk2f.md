# MK2f: the kernel's lends, against the review of both checkers

Fix `reviews/lends2.md` 1 and 4 in `lus_kernel/src/lends.rs`, as their
decisions say. Read `reviews/lends2.md`, the rows MK2c to MK2e and ML1b
of `plan.md` section 7, `lang.md` 2.10 and 4.6, and
`docs/scratchpad/compiler/m7.md` "Why a second checker". The
reviewer's kernel probes (`k1.rs`, `k5.rs`) are in the path the review
gives.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## Tests

`tests/refuse/lends.rs`: a refusal and a control per item (depth 0, 1,
2 and a type that holds itself for 1).

## Owns

`lus_kernel/src/lends.rs`, `lus_kernel/src/lib.rs` for a new `Why`,
`lus_kernel/tests/{lends,refuse/lends}.rs`. Nothing else.

## Budget

About 120k tokens, a hard limit.
