# ME1a3: a writer's content at a call, and allocation identities

Your WP finishes ME1a2 (`briefs/me1a2.md`: read it whole, and the row
ME1a2 of `plan.md` section 7, what is built and what is owed). Read
`c3.md` 1.1 and 1.5, `c5.md` 3.1 (with its new item "Every lend has a
twin, a token's too"), `places.md` P5 to P8, `lang.md` 2.3, 2.10, 4.2
and 4.6, and `lus_elab/src/{lends,call,twins,function,places}.rs`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.
   Another agent writes `lus_core/src/check/lends.rs` and one writes
   `lus_kernel/**`: do not touch them.

## What to build, in this order

1. **Q1 as decided**: every lend has a twin, a token's too, and a lend of
   a type whose size is not known. `memory.lus:144` (`malloc` against
   `Allocator(heap)`) passes.
2. **Out twins and the rebinding at a call** (`c3.md` 1.1, `lang.md`
   2.3): a `mut` parameter's `m_out` at the head of the result, bound at
   the end of the body; a call with `m = mut place` rebinds the caller's
   twin to the callee's `m_out` (a local given `mut x` rebound as the
   rebinding it is); a writing call inside an expression goes in front
   of its statement in textual order, as a block does. The 11 LUS9001
   "the content a writer leaves in its cell" go.
3. **`Ptr`'s allocation identity** (`c3.md` 1.2): the hidden fourth
   parameter, fresh from `alloc`, `alloc_array`, `alloca`; kept by
   `split`, `join`, `whole`, `resize_array`; never printed.
4. **The core's telescope cell**: a telescope binder instantiated with a
   variable names that variable's cell, as the kernel's `push_cell_of`
   does (`chain.lus:71`).
5. `elab_forms::a_writer_of_a_constant_is_an_error` un-ignored; twins
   printed by the name of their cell, not `_`.

## Tests

`lus_elab/tests/elab_lends_types.rs`: an accept and a refuse per item;
`compiler/tests/holes/ok/cells_*` for `split`/`fill`/`join`/`whole`,
`alloca`, `vec.get`, a string passed to `puts` (the draft is in the
scratchpad path of the row ME1a2), once `std.memory` elaborates.
Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples`: paste what is left, each error named by what it waits for.

## Owns

`lus_elab/**`, `lus_core/src/{quote,eval,value}.rs` and
`lus_core/src/check/{typing,closed}.rs` for item 4 and what the call
needs, `compiler/tests/holes/**`, `compiler/tests/elab/**`,
`compiler/tests/check/**` for fixtures that change (say which), and the
`LATER`/`WAITS` entries a case you make pass leaves. Nothing else.
