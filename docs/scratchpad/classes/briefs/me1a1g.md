# ME1a1g: how a change leaves a block, a match or a loop

Your WP builds the rule of `c5.md` 3.1 "How a change leaves a block, a
`match` or a loop" in the elaborator, which closes `reviews/me1a1d.md`
2, 3 and 4 and gives the twin after a `match` and after a loop. Read
`c5.md` 3.1 whole (its first two items and that one), the rows ME1a1d,
ME1a1e, ME1a1f of `plan.md` section 7, `reviews/me1a1d.md`, `lang.md`
2.7, 2.10 and 2.14 ("Capture", "Writes"), and the code:
`lus_elab/src/{block,matching,loops,twins,ctx}.rs`. The reviewer's
probes run with `bash
/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/f1f/all.sh
c w l2 l3 s a2 f r d e m` (edit its build path to your worktree).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **A block** that changes outer locals or twins: its core value is the
   tuple of its value and of those, as it leaves them; the enclosing
   statement binds them from the projections. This replaces ME1a1f's
   two stopgaps (the pure-copy rebind with its LUS9001 "not a name or a
   literal", and the marked twin naming a block local): `mut i = i + 1`,
   `mut i = f(x)` and `y = p.deref; mut p.deref = y` inside a block all
   pass, and each value runs once. The `Stale` rule of ME1a1f (a later
   part of the same statement) stays.
2. **A `match`** whose falling-through branches change outer locals or
   twins: one such tuple per branch, and after it each local and twin is
   the projection (its type the `match` of the scrutinee over what each
   branch left, one type where they convert). The LUS9001 "a change in a
   branch that reaches the block" and "a write in a branch that reaches
   the block" go where this covers them (keep the message text only
   where a case still gives it).
3. **A loop** whose body changes outer locals or twins: each is a hidden
   state (runtime for a local, `0` for a twin), so the body sees that
   turn's binder with no fact from earlier turns (`l1`, `n1` refused);
   the exits return them beside the value; after the loop the names are
   projections of the loop's result. The LUS9001 for a change in a loop
   body goes.
4. `reviews/me1a1d.md` 7's tests for these: a nested block in a `match`
   branch followed by a read; a write in a branch read after; a block as
   a call argument; a loop body that reads what it writes.

## Tests

`lus_elab/tests/elab_cells.rs` and `elab_rebind.rs`: one refusal and one
accepted control per item; `elab_places.rs`'
`a_write_to_a_local_is_scoped_to_its_block` must pass by the rule, not
by the copy stopgap. Every accepted case must also pass the kernel: run
it with `lus check` (a cut-down `std` as the probes use). Acceptance:
`compiler/check.sh` passes; `lus check` on `std` and `examples` gives no
new error (15 LUS9001 today; paste the count).

## Owns

`lus_elab/src/{block,matching,loops,twins,ctx,places,function}.rs` for
these parts, `lus_elab/tests/{elab_cells,elab_rebind,elab_places,elab_loops,elab_match}.rs`,
`compiler/tests/elab/**` fixtures whose expected output changes by this
rule (say which in the report). Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
