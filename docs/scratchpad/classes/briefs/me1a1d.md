# ME1a1d: places and twins in the elaborator, fixed

Your WP fixes what a review of places and twins in the elaborator
found: `docs/scratchpad/classes/reviews/me1a1.md` findings 1, 2, 4 and
5, each with the orchestrator's decision under it (finding 3 is the
kernel's, another WP). Findings 1 and 2 are soundness holes. Read the
review, its probes (the directories it names, with `run.sh`), the rows
ME1a1, ME1a1b and ME1a1c of `plan.md` section 7, `c3.md` 1.1 and 1.4,
`c5.md` 3.1, and `lang.md` 2.7 and 2.10.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to fix

Findings 1, 4, 2, 5, in that order, as decided. Then one more, from
the row ME1a1c: any parameter of type `Ptr(Array(T, n))` is LUS9003 in
the elaborator itself (`function (p: Ptr(Array(u64, 4))) -> u64 { 0 }`
fails; so do `split`, `join`, `whole` and `alloca` in `std/memory.lus`):
find it and fix it. For finding 2, the test
of fullness is `lus_decide`'s `full` on the twin, with the hypotheses in
scope.

## Tests

Every probe of the review becomes a `holes/ok` or `check/fail` fixture
(both harnesses run the kernel), refused where the decision refuses and
accepted where it accepts; `a_read_of_a_pointee_is_a_read_of_its_cell`
pins `.deref`. Acceptance: `compiler/check.sh` passes, and `lus check`
on `std` and `examples` reports no LUS9003 at `chain.lus:28` and nothing
new (paste both).

## Owns

`lus_elab/src/{block,places,twins,matching}.rs` and
`lus_elab/src/unify/rename.rs` (and the unifier where finding 4 needs it)
for these fixes, `lus_elab/tests/elab_cells.rs`,
`compiler/tests/{holes/ok,check/fail}/cells_*`. Nothing else.

## Budget

About 200k tokens, a hard limit. If you launch an agent to build, write
or fix, launch it on Opus; a reviewer or a helper that searches runs on
Sonnet; tell it this rule.
