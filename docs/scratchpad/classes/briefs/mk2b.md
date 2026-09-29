# MK2b: the kernel's lends fixed

Your WP fixes the five soundness holes a review of the kernel's lends
found: `docs/scratchpad/classes/reviews/mk2.md` findings 1 to 6, each
with the orchestrator's decision under it. Read the review, the probes it
names (your first tests), the rows MK2 and MK1c of `plan.md` section 7,
and `lang.md` 2.7 and 4.6. You build the kernel apart from the checker
(`docs/scratchpad/compiler/m7.md`, "Why a second checker"): do not read
`lus_core/src/check/*` or `lus_elab`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to fix

Findings 1 to 6, in the order 1, 2, 4, 5, 3, 6, in
`lus_kernel/src/lends.rs`. The weaker cases at the end of the review
are not yours.

## Tests

Every probe of the review becomes a refusal test of
`lus_kernel/tests/refuse/lends.rs` with its `Why` and an accepted
control beside it; the two tests of finding 1 are turned around.
Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports no LUS7001 (paste it).

## Owns

`lus_kernel/src/lends.rs`, `lus_kernel/tests/{lends,refuse/lends,refuse/cells}.rs`.
Nothing else.

## Budget

About 200k tokens, a hard limit: past two thirds of it, finish the
finding you are on and stop where `check.sh` passes. If you launch an
agent to build, write or fix, launch it on Opus; a reviewer or a helper
that searches runs on Sonnet; tell it this rule.
