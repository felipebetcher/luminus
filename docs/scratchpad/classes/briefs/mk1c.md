# MK1c: the kernel's memory terms fixed

Your WP fixes what a review of the kernel's memory terms found: the nine
findings of `docs/scratchpad/classes/reviews/mk1a.md`, each with the
orchestrator's decision under it. Findings 1 to 6 are soundness holes:
programs the kernel accepts that `lang.md` refuses. Read the review, the
rows MK1a, MC2 and MK2 of `plan.md` section 7, `c5.md` 3.1, `lang.md`
2.10, 4.6 and 5, and the probes the reviewer ran (the file the review
names), which are your first tests.

You build the kernel apart from the checker
(`docs/scratchpad/compiler/m7.md`, "Why a second checker"): do not read
`lus_core/src/check/*`, `lus_core/src/{eval,conv,class}.rs` or `lus_elab`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to fix

Each finding as its decision says, in the order 1, 3, 2, 4, 5, 6, 7, 8,
9. Finding 9 turns a test around, and the core does the same in another
WP.

## Tests

Every probe of the review becomes a test of `lus_kernel/tests/refuse/cells.rs`
that fails before your fix and passes after (a refusal with its `Why`),
with an accepted control beside it; findings 7 to 9 each get one.
Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports no LUS7001 (paste it).

## Owns

`lus_kernel/src/{cells,value,typing,eval,conv,marks,size,matching}.rs`
for these fixes, `lus_kernel/tests/{cells,refuse/cells}.rs`. Nothing
else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the
finding you are on and stop where `check.sh` passes, in the order above.
If you launch an agent for real work, launch it on Opus; Sonnet only for
helpers that search, and tell it this rule.
