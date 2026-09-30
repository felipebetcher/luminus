# MC5: the core's content discipline, after its phase review

Fix `reviews/contents.md` 1, 2, 5, 7 and 9 in the core, as each one's
decision says, with finding 12's tests; and 8's acceptance once the
elaborator makes that shape (write the checker's side now from the
decision, with core-term tests). Read `reviews/contents.md`, the rows
MC3, MC4, MK4 and ME1a2 of `plan.md` section 7, `c3.md` 1.1 and 1.4,
`c5.md` 3.1, `lang.md` 2.10, 2.14 and 4.6. The reviewer's probes are in
the path the review gives.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.
   Others write `lus_elab/**`, `lus_core/src/{quote,eval,value}.rs`,
   `check/{typing,closed}.rs` and `lus_kernel/**`: do not touch them.

## Owns

`lus_core/src/check/{contents,lends,mod}.rs`, `lus_core/tests/contents.rs`,
`compiler/tests/check/fail/cells_*`. Nothing else.
