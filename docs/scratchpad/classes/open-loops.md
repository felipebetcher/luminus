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
  changes a local read after: the build test above passed on a defect.
  A loop body that wrote a local with an address, `mut x = i;` with
  `x.ref` taken, carried `x` as a hidden state and rebound it, so the
  cell was never written: `x` read 2 and `at.deref` read the old value
  (a miscompile), and under a `match` branch the checker proved the old
  value. By 2.14 "Writes" the access is then a state. Fixed on
  classes-t39y0f (session #397): `carried_changes` skips a local with a
  cell, so the write goes to the cell and the access is LUS4023 unless
  it is a state. The build test is now `loop_writes_the_cell_of_a_local`,
  with the access as a state; tests in `elab_loops.rs`.
- Found and fixed with it (loops, `lus_elab`):
  - `mut t = s;` in a loop body on a `Ref` local from outside was carried
    silently; it is LUS4023 now, as any rebinding (2.14).
  - The measure search counted the `self` of an inner loop as a call of
    the outer one, so a test whose leaving side holds an inner loop was
    dropped (LUS5005 on a loop 2.14 accepts). `calls_in` fixed.
  - A captured token used by its name in the body reached the binder
    outside the loop: `pass(mark = mark); self(...)` was LUS4020 at the
    `self`. The loop's binder of the token now carries the name.
- Sent: FOUND to elab #393, a cell written in each branch of a `match`
  on a call (`b == 1`) is LUS4005 at the read after (3.1 `Full`); taken.
  FOUND to kernel #392, `z = loop {...}; a ^ z` is LUS7001 (the loop's
  call in the type of `^`), on the trunk too.
- Dekker under `.Sequential`, left.md:54: my build test `dekker`
  (c5df4745, a crown two threads never both hold) met the trunk's
  `dekker` of backend (361a3b34, the whole algorithm with a turn and a
  room) at the merge 366c0208; the trunk's is kept, mine dropped.
- left.md:18, the fourth case, a change that leaves a block with a type
  naming a local of the block: reached. A write may change the type of a
  local (2.7), and the tuple of a block or a `match` carried the local at
  its old type: `{ mut q = Holds.Holds(v = b, same = .Refl); }` with `q`
  a `Holds(nat(a))` was LUS7001, and after a pattern binding the checker
  kept the old type. Fixed by 4d2ebb9a: the field has the type the first
  branch leaves, every path is checked against it (`carried_now`), and a
  type naming what only a branch has is LUS4023. The LUS9001 site is
  gone; lang.md 2.6 and rationale 2.6 state the type. Tests in
  `elab_nested.rs`.
- D73 (left.md:34, :56, :64): 4483f039 std, 5fcbb298 example `slots.lus`,
  8841a866 lang.md 4.9 and section 6, 589c04a1 rationale 4.9 (the counter
  entry edited in place, the claim that `add` in a function is an atom
  gone, as data #390 asked). Review asked of model #398 (Board file
  f_z5pcgd160y).
  - Settled in it: entries join by `Joins(F)` with no unit; no key for a
    `Ref` (a freed number is reused, 2.10), its number is a `u64` key;
    `Variable(V)` and `Agreed(V)` take `V: Type`; `duplicate`.
  - Open: `positive_of_nat` builds a key by n unary steps, so a large
    closed key costs n steps in the checker; a key by halving is O(bits).

- The two LUS9001 of a loop inside an expression (`loops.rs`, a token
  given back, a local changed and read after): no program reaches them,
  and 8ed58c40 makes them a check of a well-formed term. A loop in code
  that uses a token is bound in front by `nested`; one in tail position
  hands its tokens on (a tail loop of a function body that keeps one is
  LUS4001); a loop that does not jump carries only a local its body
  writes whole, LUS4023 first; one that jumps carries the `used` locals.
  compiler.md's line is gone.
- Review of D73 by model #398: no defect. Taken from it: `map_insert`,
  `map_delete`, their lookup lemmas, `map_ext` (by a path from the root,
  no lambda), `agreed_known_same`, `map_find`: 8f53c241.
- Map keys by halving, as #389 asked: 640e9f76. `positive_of_nat` builds
  n + 1 in binary under a written fuel; `nat_inj_positive` proved again;
  `slots.lus` computes a lookup at 2^40 + 5 and at the next key.
- Found and fixed (57c46575): a measure the checker infers did not compute
  at closed arguments (`bits(5)` stopped at the second turn): the body
  took the fuel apart by a `match`, and `acc_below` stuck on the decided
  proof of `Lt`. lang.md 2.14 gives the translation of a written fuel,
  `fuel.below(_)` at each call, which is built now. A loop with no measure
  forced in a type now runs to the depth limit first; the searches run
  before that is reported, so it stays LUS5005 (slower, about 15 s).
- Closed by others: elab d68f76ff, a cell written in each branch of a
  `match` on a call; kernel 30e4c7f7, a loop in a type (also backend's
  program after a loop with `else`); messages 97faa91e, a `match` of
  literals as an operand.

- Found and fixed (250741a9): with a token in scope, a block with a
  binding with exits whose `else` branch and rest both write an outer
  local was LUS7001: the `else` body was an end of two path frames of one
  `match`, and its value went into the tuple twice.
- Probed with no LUS9001 reached: a block in a loop's start value, in an
  exit value, in a `self` argument, in a branch value, two blocks in one
  operator chain, a block after a pattern binding with a call.
  `z = loop {...}; x ^ z` there is the kernel's (#392 fixing).

Next: the LUS9001 of a change to an outer local read after a block
(`statements_in_scope` branch, `ctx.rs` `read_of_local`, whys
`IN_A_BRANCH`, `NOT_A_COPY`, `STALE_IN_A_STATEMENT`): find a program for
each or show it cannot be reached.

Seen, not mine (memory, backend): a cell written inside a block from a
value computed there, `{ mut at.deref = a ^ 3; }` or `{ mut x = a ^ 3; }`
with `x.ref` taken, is LUS4018 after the block; by 2.6 the content names
what only the block has, so the code should be LUS4023, "give it in the
value". Reproduces on the trunk.

## From #389, after the trunk 8a16afba

- The last LUS9001 of a change to an outer local read after a block:
  reached, in an erased position. `p: 0 u64 = match c { .Some(v) {
  mut x = v; v } ... }; x` was LUS9001, and `p: 0 u64 = { mut x = b; x };`
  passed and changed `x` for the code after it, by code that does not
  run. Rule (lang.md 2.7, rationale 2.7, after Dafny and F*): a write in
  an erased position writes only a local that position binds; one bound
  outside is LUS4030 (new code). A block, a `match` or a loop in an
  erased position that changes such a local is bound in front of its
  statement there: `in_front`, `nested` and `hoist::point_of` no longer
  skip an erased position. With that, every construct that changes a
  local from outside it is bound in front or ends a path whose tuple
  carries the change, so the read site is LUS9003 (`unbound_change`), and
  compiler.md's line is gone. 24715ad9. Operators in an erased block:
  messages #395 makes them hoist there (2.12), on its branch.
- left.md:55: the `spawn` part is stale (the three examples use what the
  join gives back). The aborts left: `halves.lus:43`, `:98`, a checked
  add over cells nothing bounds, the program's choice, stated in its
  comment; `arc_shared.lus:50`, `clone` at a full count, which 4.10 does
  not bound, so the program ends there; `mutex_counter.lus:91`, the
  language's: after both joins main could not prove the flag 0. Fixed at
  its root in `mutex.lus` (1d4439b0, 6d4947b9): tickets of ghost state,
  a counter whose total is a parameter of the `Law` (`issued(total)`);
  `lock` puts one in the content while the flag is held, `unlock` takes
  it back, and `cancel` with every ticket gives `Eq(state, 0)` and the
  `P`. `was_free` and `was_taken` are gone. The example has no test and
  no abort.
- Sent: FOUND to elab #393, a lambda against a function type to a fact
  over a concrete type is LUS2008 (`function (a) { .Refl }` for
  `function (a: Nat) -> Eq(a, a)`).

## left.md:24, the last case (from #389, after the trunk cbda8dc4)

- Taken from backend #396. Merged the trunk cbda8dc4 and backend's branch
  (c906e755, with a03a48d9 and 99a497d9); the one conflict, the
  `mutex_counter.rir` snapshot, made again from the merged compiler.
- An array of more than 4,096 leaves in one constructor of a type of
  several constructors: no source reaches the NotBuilt any more. Since
  a03a48d9 a constructor held in memory is laid out as a struct of its
  fields, each with its own layout (`layout.rs` `ctor_payloads`), and
  `held_parts` checks the array's cells against the same offsets
  (`leaf_offsets`), so they agree. The site is LUS9003 now, compiler.md
  says the lowering has no LUS9001 left. Build test
  `held_array_in_a_constructor` (5000 words between a `u8` and a `u32`,
  both ends and the fields around read), with and without attributes.
  db3d4923. `LowerError::NotBuilt` has no producer left in `lus_backend`;
  it is backend's to keep or remove.
- Review of the mutex by model #398: no defect; the model restates its
  mutex with tickets and adds a code for a ghost token in a content.
- Found in T2 and fixed: 57c46575 (an inferred fuel passed on without
  being taken apart) let a comparison unfold a loop with no end until the
  depth limit: the fixture `a_loop_that_never_ends_in_a_proof_of_the_body`
  took more than 8 GB and was SIGKILLed. Reverted, with its snapshots.
  The root of what it fixed was `acc_below` of the prelude, which took
  the proof of `Lt` apart: a hole, never a constructor. It now takes `n`
  apart and gives an `Acc` at once (e4761839, lang.md 2.5 and 2.8,
  rationale 2.8): a recursion with an inferred measure computes at closed
  arguments, and the fixture is LUS5005 in 1 s. The trunk 978bff1e still
  has 57c46575; backend #396 is told.
- Merged messages' 8716d9f7 (an operator in a statement of an erased
  block is bound in front of it, lang.md 2.12) with the test it asked for,
  `an_operator_in_a_statement_of_an_erased_block_is_bound_in_front_of_it`.
- Elab #393 judged my lambda FOUND no defect: in `function (a: Nat) ->
  Eq(a, a)` the binder is implicit (2.3), so `function () { .Refl }`.
- #389 asked whether reverting 57c46575 brought back the stop at the
  second turn. It did not: `a_recursion_with_an_inferred_measure_computes_at_closed_arguments`
  (bits(5) = 2, and a counting loop) passes on 1cff6fcc, and the fixture
  `a_loop_that_never_ends_in_a_proof_of_the_body` is LUS5005 in 1 s.
  Why 57c46575 took 8 GB: the core unfolds a function once it has all its
  arguments, so with `fuel.below(_)` read at each call and no match before
  the body, no call ever waited, and a comparison unfolded the loop with
  no end to the depth limit. The match on the fuel is the gate, as in
  Rocq (a fixpoint unfolds on a constructor) and Lean (well-founded
  recursion is irreducible). What stopped at the second turn was
  `acc_below` taking the proof apart; e4761839 fixed that. The gate is now
  a rule in lang.md 2.14 with its entry in rationale 2.14.
- compiler.md §3.6–3.9 and the lus_backend and lus_cli rows of §6 and §7
  are rewritten against the code (the docs commit and b10df488). Found while checking
  them, fixed by backend in 822c046b: an array nested 17 deep was LUS9003
  (the runtime IR stopped at 16), and a variant of more than 4,096 scalars
  failed the verifier; now one nesting limit, 256, LUS9002, and such a
  variant is held whole. The lowering's dead `NotBuilt` is gone.
