# Open: loops, in group C

Statements and loops in `lus_elab`. Feeds backend (#243). L<n> is a line
of `findings.md` at 12e2a18, R<n> a line of the README there. Each item
was tried on 09e7d2ce with a release build, through the kernel.

## Closed

- L552g, a local rebound in a loop carried as hidden state: closed by
  aadda1d. `mut y = i;` in the body on a local from outside with no
  address is LUS4023, "carry it as a state" (2.14, Writes). Test
  `a_local_from_outside_rebound_in_the_body_is_refused` in `elab_loops.rs`.
- L552h, a loop in tail position of a branch: closed by aadda1d. Its exits
  ask each captured token as the loop found it (2.6, 2.14). Tests
  `a_loop_in_tail_position_of_a_branch_*` in `elab_tokens_paths.rs`.
- L582a, two forms of name for a call bound in front: closed by 79e3e00.
  Every such binding is named by the text of the call in one form (2.7).
  Test `a_call_with_no_name_is_named_by_its_text_in_one_form` in
  `elab_one_statement.rs`.
- R1842, nested branches each filling a cell: passes on 09e7d2ce, in a
  nested `match`, in a plain block statement, and in a block whose value
  is bound, with a cell from `alloc` and from a parameter. The block forms
  had no test: `a_cell_that_each_branch_fills_inside_a_block_is_full_after_it`
  in `elab_nested.rs` (67540293).
- R1847, an array with `update`s of stuck contents: what 3.1 and 3.5 state
  passes. A read at an index over writes at indices not decided is split
  (tests in `elab_tokens_arrays.rs`). A whole read over `update`s of
  `cells` with `Filled(cells)` in scope holds by `filled_update`. A whole
  read where the writes reach every cell of `cells` and nothing says
  `cells` is filled is LUS4005: 3.5 reads `update(a, i, c)` as the list
  `a` and the cell `c`, so that refusal is the rule. Both are pinned by
  `an_array_updated_over_cells_not_known_is_read_whole_where_they_are_filled`
  in `elab_full.rs` (67540293).
- New, `(out = v)` with `v: 1 u64` is LUS4001: closed by 6be963fe (1.2, a
  field of the result tuple counts where the result stands). Tests in
  `lus_core/tests/usage.rs` and `lus_kernel/tests/marks.rs`. From source
  it passes as the body's value, as the value of a branch, and as the exit
  of a loop whose state `v: 1 u64` is. `w = v; (out = w)` is still LUS4001,
  as 1.2 says: `w` holds `v` at `*`.
- New, a bare action given to a binder that holds code is LUS7001: closed
  by 7843bf97 (kernel) and 62adbbb6 (core). Test
  `a_definition_that_hands_an_action_to_a_call_is_an_action` in
  `lus_kernel/tests/source.rs`. From source, `twice(f = boxed, n = a)` in
  tail position, under an operator, as an argument of another call, and
  through a local all pass the kernel.
- New, an erased callee's binder with a default that a later binder
  mentions cannot be left out: closed by 901c3a5a. With `pick =
  function (n: Nat = 2, m: Nat, ok: Lt(n, 5))`, `n` is positional (it
  occurs under `Lt`, a defined function), and `pick(m = 1, ok = h)` was
  LUS2020, "takes its arguments by position". 2.3 writes every binder
  after a default left out by name. Test
  `a_positional_binder_after_a_default_left_out_is_written_by_name` in
  `elab_instances.rs`.

## Seen on the way, not mine

- A hypothesis `full: Full(content_at(cells, nat(j)))` does not answer the
  `Full` of a read at `j` (LUS4005). 3.1 decides `Full` by the steps of the
  contents alone, so this follows `lang.md`; a program states
  `Filled(cells)` instead. It is the memory of the elaborator (L547a).

## left.md, statements and loops (classes-t39y0f, from trunk b2ff3e52)

Fixed by dec7e489 (`lus_core` `weaken`, on `children::map_children`, agreed
with data #241) and 61687e4c (`lus_elab`). Tests: `elab_nested.rs`
(`a_block_that_writes_an_outer_local_with_a_value_that_runs`,
`a_match_in_a_block_that_writes_an_outer_local_is_read_after_the_block`,
`a_match_inside_an_expression_whose_other_branch_ends_in_an_operator`,
`a_block_with_a_binding_with_exits_writes_an_outer_local`), `lus_core/tests/weaken.rs`,
build tests `block_writes_of_values_that_run` and
`loop_inside_an_expression_writes_a_cell`. T1 and T2 for `lus_core`,
`lus_elab`, `lus_cli` pass (3328 tests, two fixed after the run and run
again). Not yet fed to backend.

- left.md:39, a block that writes an outer local with a value that owes a
  hole, LUS7001: closed by 61687e4c. Any value that runs had it, `a ^ b`
  too: the wrappers of the rest of the block took the value's type.
- left.md:18, the four LUS9001 of a change to an outer local:
  - in a branch, read after the block: was LUS9003 on the trunk, not
    LUS9001 (a `match` inside the block projected in code). Closed.
  - inside an expression, read by a later part: does not reproduce; the
    statement's retry binds the construct in front (27295ac9).
  - a value that is not a name or a literal: reached by a block with a
    binding with exits, which `in_front` skipped. Closed; the `else`
    branches end the block with its tuple.
  - a type that names a local of the block: no repro found.
- left.md:17, a loop inside an expression that gives back a token or
  changes a local read after: does not reproduce (`Host` given back,
  a cell written in the loop and read after both pass, the second pinned by
  the build test above).

Next: the LUS9001 sites stay in the code (`block.rs` `in_front` type
naming a block local, `statements_in_scope` branch, `ctx.rs`
`read_of_local`, `loops.rs` given-back token). Each still fires where a
construct is not bound in front: in an erased position, or one that
leaves a loop. Find a program for each or show it cannot be reached,
then fix it or remove it, and take its line out of `docs/compiler.md`
748-794. Then feed backend (#243) with dec7e489 and 61687e4c.

Seen, not mine (memory, backend): a cell written inside a block from a
value computed there, `{ mut at.deref = a ^ 3; }` or `{ mut x = a ^ 3; }`
with `x.ref` taken, is LUS4018 after the block; by 2.6 the content names
what only the block has, so the code should be LUS4023, "give it in the
value". Reproduces on the trunk.
