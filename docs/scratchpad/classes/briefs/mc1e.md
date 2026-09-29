# MC1e: the core's memory terms held to the kernel's findings

A review of the kernel's memory terms (`reviews/mk1a.md`) found holes
that the core's typing and evaluation may share: the core is the
checker the elaborator's output goes through first, and the kernel's
twin. For each finding, find whether the core has it, and fix it as the
decision under it says, on the core's side. Read the review, the rows
MC1a to MC2 and ME1a1 of `plan.md` section 7, `c3.md` section 1, `c5.md`
3.1, and `lang.md` 2.10, 4.6 and 5. Do not read `lus_kernel`: the two
checkers stay apart.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to do

For findings 1 to 9 of the review, in that order: write the review's
case as a core term in `lus_core/tests/{typing,eval,usage}.rs` (the
`testing::Builder` builds them), run it, and
- if the core refuses it as the decision asks, keep the test;
- if the core accepts it, fix the core (`check/typing.rs`,
  `check/usage.rs`, `value.rs`, `eval.rs`, `class.rs`) and keep the test.

Finding 9's decision applies to the core's `Env::twin` too: a lookup of a
place finds nothing when a twin keyed at an extension of it is newer.
Finding 3 is the rule of `plan.md` 3.1, "How a `Read` counts in usage",
as ME1a1 wrote it in `usage.rs`: check that a read of a local with no
twin is a use at the class of its content.

## Tests

One test per finding, each saying in its name what it checks; the report
says for each finding whether the core had it. Acceptance:
`compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_core/src/{value,eval,class}.rs` and `lus_core/src/check/{typing,usage}.rs`
for these fixes, `lus_core/tests/{typing,eval,usage}.rs`. Nothing else.
Another agent works in `lus_elab` and `lus_core/src/strict.rs` now.

## Budget

About 200k tokens, a hard limit. If you launch an agent for real work,
launch it on Opus; Sonnet only for helpers that search, and tell it this
rule.
