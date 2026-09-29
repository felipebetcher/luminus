# ME1a1e: the rest of places and twins in the elaborator

Your WP finishes the items of `briefs/me1a1b.md` that are still owed.
Read `briefs/me1a1.md` and `briefs/me1a1b.md`, the rows ME1a1,
ME1a1b, ME1a1c, ME1a1d and MC1e of `plan.md` section 7 (what is built
and what is owed), `reviews/me1a1.md`, `c3.md` section 1, `c5.md` 3.1,
`lang.md` 2.10 and 2.11, and the code: `lus_elab/src/{places,twins}.rs`
and their wiring in `block.rs`, `matching.rs`, `expr.rs`, `call.rs`,
`function.rs`, `ctx.rs`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **Lambda bodies** (row ME1a1d): a twin change a lambda body makes
   to a cell from outside it does not leak out; guarded as a loop body
   is now.
2. **The bound of any index** (row ME1a1c): an index that is not a
   name, a number or a hoisted operator is bound to a hidden `let`
   before its statement, so its `Lt(nat(i), n)` is in scope there too.
3. **Twins of `Ptr` fields** of constructors and tuple types of a
   runtime class (`briefs/me1a1b.md` 3; a `0 type` like `Holds` has
   none, row ME1a1b).
4. **The `Decided` records** and the rule of `c5.md` 3.1 "Twins of
   array cells" (`briefs/me1a1b.md` 4): the elaborator makes an index
   twin only where the index is decided apart from the other live
   index twins of its array, and otherwise rebinds the twin of the
   whole array; the core and the kernel refuse one that is not.
5. The small items (`briefs/me1a1b.md` 6): a read of a `1` field
   inside a pointee rebinds the twin; the rebind of a function's tail
   expression is kept; `fill_twins` for an argument that is a path.
6. **`Ptr`'s hidden fourth parameter** (`briefs/me1a1b.md` 5).
7. **`strict.rs` on twins** and `lus_backend/tests/facts_lowered.rs`
   (`briefs/me1a1b.md` 7).

## Tests

`lus_elab/tests/elab_cells.rs`: one accept and one refuse per item.
Fixtures that need `Ptr` wait for `std.memory` (it is refused by
LUS9001 "a lend" until lends land): write none. Acceptance:
`compiler/check.sh` passes; `lus check` on `std` and `examples` gives
no new error (15 LUS9001 today; paste the count).

## Owns

`lus_elab/src/{places,twins}.rs`,
`lus_elab/src/{expr,block,call,matching,pattern,function,inductive,tuple,top,path,ctx,lambda}.rs`
for these parts, `lus_core/src/strict.rs` for twins,
`lus_elab/tests/elab_cells.rs`, `lus_backend/tests/facts_lowered.rs`.
Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
