# ME1a1c: bounds and arrays, in the elaborator and the core

Your WP carries on places and twins in the elaborator (`briefs/me1a1.md`,
`briefs/me1a1b.md`) and holds the core to decisions taken since. Read
the rows ME1a1, ME1a1b, MC1e and MK1c of `plan.md` section 7 (the
decisions are there), `reviews/mk1a.md` findings 2 and 5, `c5.md` 3.1
("Twins of array cells"), `lang.md` 2.10 ("Arrays") and 2.11, and the
code of `lus_elab/src/{places,twins}.rs` and `lus_core/src/check/typing.rs`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **The bound of an index that runs is in scope before it.** The
   elaborator binds the proof `Lt(nat(i), n)` of `x[i]` as an erased
   `Let` right before the statement that reads, writes or lends it
   (`places.rs` `owe_in_bounds` binds it after today). The core's typing
   asks, where an `Index` step runs, for a local of type `Lt(nat(i), n)`
   in scope or two closed numbers in order. `a_cell_of_an_array_holds_the_element_type`
   in `lus_core/tests/memory.rs` gets its proof, and
   `a_read_at_a_variable_index_with_no_bound_in_scope_is_refused` in
   `lus_core/tests/typing.rs` loses its ignore.
2. **Apart where a twin is made, in the core too.** The core refuses,
   where a twin is made, a twin key with an `Index(a, i)` step that no
   local `Not(Eq(Nat, i, j))` or pair of different closed numbers
   decides apart from each live twin key with an `Index(a, j)` step on
   the same array.
3. **Arrays as values.** A `List` term checks against `Array(T, n)` when
   the number of its elements converts with `n`, and a `Repeat` when its
   count does, in the core's typing (`check/typing.rs`). The elaborator
   then types `buf: Array(u64, 2) = [1, 2]` (the LUS9001 "an array
   literal" of ME1a1b goes), and a local array gets its twin, `contents`
   of the literal, with reads and writes of its cells as for a
   parameter's.

## Tests

`lus_elab/tests/elab_cells.rs` and `lus_core/tests/typing.rs`: one
accept and one refuse per item; a `holes/ok/cells_local_array` fixture
filled by writes and summed. Acceptance: `compiler/check.sh` passes,
and `lus check` on `std` and `examples` reports what it reported before
or less (paste both).

## Owns

`lus_elab/src/{places,twins,expr,block,function}.rs` for these parts,
`lus_core/src/check/typing.rs` for items 1 to 3,
`lus_core/tests/{memory,typing}.rs`, `lus_elab/tests/elab_cells.rs`,
`compiler/tests/holes/ok/cells_*`. Nothing else: the kernel's side is
another agent's.

## Budget

About 200k tokens, a hard limit. If you launch an agent to build, write
or fix, launch it on Opus; a reviewer or a helper that searches runs on
Sonnet; tell it this rule.
