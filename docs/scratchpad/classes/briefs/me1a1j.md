# ME1a1j: the rest of places and twins in the elaborator

Read the rows ME1a1d to ME1a1i of `plan.md` section 7, `reviews/me1a1d.md`,
`briefs/me1a1g.md`, `c5.md` 3.1, `lang.md` 2.7, 2.10, 2.14, and the code
of `lus_elab/src/{block,loops,matching,places,twins,ctx}.rs`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. `reviews/me1a1d.md` 6 (soundness): a stated content at any depth
   makes a twin; a cell with no twin is full only as a parameter's
   pointee whose content is not stated; a `1` field moved out of a cell
   outside a pattern on a writer is LUS9001 "a field moved out of a
   cell".
2. `mut x = 1` and `mut r.item = 5` give LUS2002: a write checks its
   value against the type of the local or the cell (row ME1a1i).
3. A `1` local used in an inner loop that jumps to an outer label: the
   false LUS4001 (row ME1a1i).
4. A block, `match` or loop deeper in an expression, in textual order
   (`briefs/me1a1h.md` item 3), replacing the `Stale` LUS9001 where it
   covers it.
5. `reviews/me1a1d.md` 5 (LUS4005 on an array of records), 8 (LUS9003:
   `d.txt` i2, `e.txt` p2, `l2.txt` l3), 9.

## Tests

`lus_elab/tests/elab_cells.rs`: a refusal and a control per item;
every accepted case also passes `lus check` on the cut-down `std` of
the probes (`/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/p1i`).
Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples` gives no new error (15 LUS9001).

## Owns

`lus_elab/src/**` for these parts, `lus_elab/tests/{elab_cells,elab_rebind,elab_places,elab_loops,elab_match}.rs`,
`compiler/tests/elab/**` fixtures whose expected output changes (say
which). Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
