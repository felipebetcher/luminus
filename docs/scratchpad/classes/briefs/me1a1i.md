# ME1a1i: the rest of how a change leaves a nested block, a match or a loop

Your WP finishes `briefs/me1a1g.md` after ME1a1h (read the row ME1a1h: loops are built) (read it whole: your items are its
own) with the decision of the row ME1a1g of `plan.md` section 7 on a
block deeper in an expression. Read the rows ME1a1d to ME1a1h,
`c5.md` 3.1 "How a change leaves a block, a `match` or a loop",
`reviews/me1a1d.md`, `lang.md` 2.7, 2.10 and 2.14, and the code
ME1a1g and ME1a1h wrote in `lus_elab/src/{block,ctx,twins,loops}.rs` (`TupleFrame`,
`block_in_front`, `tupled`).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **A field write in a loop body** (row ME1a1h, soundness): `mut r.f =
   e` to an outer record local, in a branch or not, is carried as a
   hidden state like a whole write, so the body sees that turn's value.
   Then an inner exit that calls an outer loop's label while the inner
   loop carries states.
2. **A `match`** (`briefs/me1a1g.md` item 2).
3. **A block deeper in an expression** (item 3 of `briefs/me1a1h.md`,
   textual order), which also replaces the LUS9001 of a loop inside an
   expression (row ME1a1h).
4. Item 4's tests, and a cell with no twin at the loop's start that the
   body writes (carried, or its LUS9001 kept with a test).

## Tests

As `briefs/me1a1g.md`. Every accepted case also passes the kernel:
run it with `lus check` on a cut-down `std` (the probes' `all.sh`).

## Owns

`lus_elab/src/{block,matching,loops,twins,ctx,places,function,expr,call,operator,hoist}.rs`
for these parts, `lus_elab/tests/{elab_cells,elab_rebind,elab_places,elab_loops,elab_match}.rs`,
`compiler/tests/elab/**` fixtures whose expected output changes by this
rule (say which). Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
