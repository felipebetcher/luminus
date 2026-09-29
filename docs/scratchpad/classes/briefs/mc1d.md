# MC1d: the tests the fix of the core's memory terms left owed

The fix of the core's memory terms (commit `350580a`, row MC1c of
`plan.md` section 7) left four tests unwritten. Read
`docs/scratchpad/classes/reviews/mc1a.md` findings 1, 4 and 5, the row
MC1c of `plan.md` section 7, and `c3.md` section 1.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Up to three agents share this machine (4 cores, 15 GB). Run every
   cargo command, `check.sh` included, with `export CARGO_BUILD_JOBS=2`
   in the same shell command.

## What to write

- Finding 4: a test of the branch walk of `lus_core/src/conv.rs`: two
  stuck `match`es whose branch binds a twin field convert when their
  bodies read the twin alike, and do not when they read it differently.
- Findings 1 and 4 through a variable index: the twin of `p[i]` with `i`
  a variable, hidden by a newer twin of `p` and kept beside a twin of
  `p[j]` (`same_index` in `lus_core/src/value.rs` or where it lives).
- Finding 5: the printer with its `implicits` option on a call with a
  twin argument: the twin stays hidden.
- `lus_elab/src/roles.rs` `occurs` (N6) under `Array`, `Ref` and `Mut`:
  a binder that occurs only under one of them is implicit.

Each test is run once against the code before commit `350580a` if it
can be (`git stash` the test onto `350580a^`), and the report says which
failed there. A test that finds a bug: fix it if the fix is in the lines
the test covers, and report it otherwise.

## Owns

`lus_core/tests/{conv,eval,print}.rs`, `lus_elab/tests/*` for the N6
test, and the least fix a test finds in `lus_core/src/{conv,value,print}.rs`
or `lus_elab/src/roles.rs`. Nothing else.

## Budget

About 150k tokens; this WP is small.
