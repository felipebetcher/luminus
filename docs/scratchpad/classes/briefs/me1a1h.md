# ME1a1h: how a change leaves a nested block, a match or a loop

Your WP finishes `briefs/me1a1g.md` (read it whole: your items are its
own) with the decision of the row ME1a1g of `plan.md` section 7 on a
block deeper in an expression. Read the rows ME1a1d to ME1a1g,
`c5.md` 3.1 "How a change leaves a block, a `match` or a loop",
`reviews/me1a1d.md`, `lang.md` 2.7, 2.10 and 2.14, and the code
ME1a1g wrote in `lus_elab/src/{block,ctx,twins}.rs` (`TupleFrame`,
`block_in_front`, `tupled`).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **Loops** (`briefs/me1a1g.md` item 3): the soundness hole of
   `reviews/me1a1d.md` 3 (`l1`, `n1` accepted) closes first.
2. **A `match`** (item 2).
3. **A block deeper in an expression** (a call argument, an operand, a
   scrutinee): the statement is rebuilt so each part written before the
   block that runs anything (a call, a read, an operator) is bound first
   to a hidden `let` in front, in order, then the block's tuple; the
   statement uses their variables. `f(q.deref, { mut q.deref = 5; 0 })`
   reads the old content for its first argument. The copy stopgap
   (LUS9001 "not a name or a literal") and the marked twin go.
4. Item 4's tests.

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
