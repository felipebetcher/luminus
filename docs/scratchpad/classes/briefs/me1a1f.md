# ME1a1f: places and twins in the elaborator, fixed

Your WP fixes the findings of `reviews/me1a1d.md` in `lus_elab`, as
each one's decision says. Read `reviews/me1a1d.md` and
`reviews/me1a1.md`, the rows ME1a1 to ME1a1e of `plan.md` section 7,
`c3.md` section 1, `c5.md` 3.1, `lang.md` 2.7, 2.10, 2.11 and 2.14, and
the code: `lus_elab/src/{places,twins,block,matching}.rs`. The
reviewer's probes are in the path `reviews/me1a1d.md` gives: start from
them.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

Findings 2 and 1 (together), 3, 6, 4, 5, 8, 9. Each with the tests of
finding 7.

## Tests

`lus_elab/tests/elab_cells.rs` (and `elab_rebind.rs` for locals): one
refusal and one accepted control per finding. Acceptance:
`compiler/check.sh` passes; `lus check` on `std` and `examples` gives
no new error (paste the count; a new LUS9001 from 6 names the
function).

## Owns

`lus_elab/src/{places,twins}.rs`,
`lus_elab/src/{expr,block,call,matching,pattern,function,loops,lambda,ctx}.rs`
for these parts, `lus_elab/tests/{elab_cells,elab_rebind}.rs`. Nothing
else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
