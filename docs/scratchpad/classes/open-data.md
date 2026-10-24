# Open items of data

Items of group A and of the constants and arrays of the elaborator, each
closed with its commit or moved to the next round with why. L<n> is the
line of an entry of `findings.md` at `12e2a18`, and a letter one claim of
it.

## In progress

Branch `classes-atkt1t-3vnbt3` (pushed also as `classes-atkt1t-3vnbt3-2i4nbg`).
The three rules reached the trunk with elab's candidate 41ce3211 (core
31c08062, kernel 05e3be99, elab's sides). This branch, merged with the
trunk 41ce3211 and kernel's 4db2c254, is the next candidate of group A:
f50ab9f4 (held at 0), `filled_nth`, the constants of the elaborator, the
one-word layout with kernel's side, lang.md on a lambda where nothing
runs.

- Cargo here runs with `CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
  CARGO_INCREMENTAL=0`, and the build tests with `LUS_CLANG=clang-21`: a
  target with debug info does not fit the disk.

- **What is chosen at compile time belongs to a definition** (lang.md
  2.15; texts e37ea7e9, 7c1af0a5, ea0da7a8). Core check: the `wip`
  11bcab3f built and passed its tests as it stood. T2 found one defect: the
  loop of a fuel the checker makes for an inferred measure takes the keys
  and `Type` binders of its definition, and was refused as a local
  function. A `Fix` that is the whole body of its function restates that
  function's binders and is judged there (`usage.rs`, `fuel`). The samples
  of the backend's LUS9003/LUS6002 (c1, c1b, c2, c3, d1, d2, c5) stop at
  LUS2018; c4e and c5d, erased, are accepted.
  - elab (#393) writes the `const U` result refusal, syntactic; the core
    sees no such mark, so it has no second reading, as agreed.
  - The wip touched `lus_elab/src/passes.rs` (`code_of` and `message` of
    the new code); elab knows.
- **L471b** (lang.md 1.3 rule 6, 6a6b14e1). Core: `runs_an_action` reads a
  call through a variable or a field of one by the type of its callee, and
  the binders it passes carry their types: a function's, a binding's, a
  `Fix`'s, and the fields of a branch whose scrutinee is a path of a known
  type. A callee whose type is of class `0`, an erased or a tracked
  function, is held at `0` and makes no action (f50ab9f4, kernel's FOUND). Repro closed: a call of `via` through a key passed on, in a type,
  was accepted by the checker and refused by the kernel (LUS7001); it is
  LUS4021.
- **LUS4026** (left.md:25). Core: `check/order.rs`, the table of 4.10
  (`order::admitted`, by instruction and key) and the walk: a closed order
  is judged at its call; one that rests on keys is judged at each call of
  the function that closes them, once per (function, key values), through
  any chain. `Known` has `Order` and its five constructors for the kernel.
  elab (#393) reads `order::admitted` in `orders_admitted` and keeps the
  direct case; kernel (#392) writes its own from lang.md.

- **The one-word layout keeps the record of its empty constructor**
  (model's FOUND: `whole` was `.Yes` at `type { None(n: 0 Nat), Some(at:
  Ref(u64)) }`, so `from_to_bytes` proved two values one).
  `.OneWord(empty, full, none, held)`, `whole` reads both: fb86a947 (core,
  std, lang.md 3.5, rationale 3.5), kernel's 60d61789, snapshots db279056.
- **A local constant given a constant's name** (layout's FOUND, LUS9003
  on `p: const Pair = pair; p.rest[j]`): 723e6a35, in the elaborator's
  constants. **The `Frozen` of a local constant names its value at any
  depth** (lang.md 2.10), 585638a7, and its value is written back with the
  list literal at any depth (the kernel's finding: a `Cons` chain is no
  value form of an array): `p.rest[j]` of a record written out, or of a
  constant's name, passes both checkers.
- **left.md:28, local part**, closed in bcb44b9b: `filled_nth`, a form of
  `Filled` for `nth(items, i, ..)` (lang.md 3.1), proved in the prelude;
  `c[i][1]` and `r = c[i]; r[0]` on a local array of arrays build and run
  (`tests/build/nested_array_at_an_index`).

## Closed here

- left.md:76: the rational step of 3.1 reads no derived integer fact,
  with or without an unknown, in both checkers (`arith/certificate.rs`
  `fraction`, `lus_kernel/src/arith.rs`), tested by
  `a_derived_fact_of_the_integer_sort_with_no_unknown_is_not_read_over_rationals`.
- left.md:63: 3.2 takes no hints, decided: lang.md 3.2 says a lemma is no
  hypothesis, and rationale 3.2 says why, after Rocq's `auto`, F*'s
  `SMTPat` and Verus's broadcast lemmas.
- left.md:82: the claim of rationale 4.9 that a program function whose
  body is `add` is an atom of 3.1 is stale; loops (#397) drops it in its
  rewrite of that entry for D73.
- left.md:77: one walk cannot serve `valid.rs` and `layout.rs` with no
  loss. Valid stops at the first field no bytes make or whose layout is not
  known, naming it; a `Laid` that is stuck says neither, so Valid would need
  a second descent, and the order of its answers would change (a function
  field before an open one is "no value" today). Kept apart, as rustc's
  validity visitor walks the type beside one layout: 071b99cb takes the
  numbers of a type of several constructors and `ctor_fields` from
  `layout`, and the doc of the walk says what it holds that `Laid` does not.
  No answer changed: no alignment is above the word.
- lang.md 5 said a field of no size takes alignment 1; `Array(u64, 0)` has
  no size (`NoSize` is a size of 0) and all three layouts give it 8, as C.
  Rule and rationale corrected, e65168fc.
- compiler.md 3.4, 4.1, 4.3 and the core's rows of 6 and 7, against the
  code: 2b33cbae. Merges with kernel's 8ef1db0f with no conflict.

- On the trunk: d1dad6e9 (2.6 as settled: checked before the refinement,
  read through it in the body; core, kernel a006ed69, elab a14797dd with
  the hypothesis on the value where it has a term; lang.md and rationale
  2.6; compiler.md 4.2 for layout's M4) and 8088441a (the `Valid` walk
  says no value wherever the layout is not whole, layout's FOUND). Both T4
  green.

## Open

- `nosize` against `NoSize` at `Array(T, 0)`, decided by #389: an array
  of no cell has no size, and a field of no size keeps its alignment. Core,
  lang.md 3.3 and 5, rationale, and the build case `empty_array_field`
  (size 8, alignment 8, against clang): 9c02f7f8. Backend's side, the field
  kept as `[iN; 0]` at its alignment: f9c2c6a9 on classes-atkt1t-hqa7ft,
  which carries mine; backend offers both.
- Kernel's FOUND on elab's 36dc7b65, and #389's decision: a name is refined
  in the whole context (lang.md 2.6), a binding and every binding that read
  it included. Core: `UnfoldHead::Local`, a binding glued to its level in
  `Locals`; force and every elimination read it through (`eval::local_value`,
  `see_through_local`), and a branch on a binding defines its level as on a
  parameter. Tests `a_binding_taken_apart_is_its_constructor_in_the_whole_branch`
  and `a_hypothesis_on_the_binding_and_not_its_value_is_malformed`. Elab's
  ctx keeps inlining (it writes values, not names, into terms); gluing it
  made the cast proofs of 3.4 read a binding two ways, so it stays. One arm
  in elab's `unify/rename.rs`, told elab.
- The `Filled` of a value whose type holds `Array(T, 0)`: 3.1 counts any
  `Array` as one, so reading a field of such a value from an extern is
  LUS4005. As written in lang.md; `has_array` would need the count. Not a
  defect; noted.

- left.md:28, constant part, and left.md:27: layout (#394) took both, in
  the moves, and has them fixed on its branch: a cut at an index not known
  after the thaw of a `Frozen` (`m[i][1]`), and a cut by field then at an
  index (`at = pair.rest[2].ref; at.deref`, 64 moves).
- L318d (left.md:40): elab fixed it, 3f62d314 and 4b9fecd4, on its train.
- L651b (left.md:28): the `Frozen` fact of a constant names only the outer
  array. Tried again at 3b05cd62: `r = m[1]; r[1]` passes now; `m[i][1]`
  on a top-level `Array(Array(u64, 2), 2)` is LUS4018 (no access at
  `m[..].ref.cell`), and `c[i][1]` on such a local is LUS4005: the
  content `content_at(cells, i)` of a nested array is not read as full,
  which 3.1 decides when `Filled` holds of the cells and `i` is below
  their length. Sites: the kernel's `Form::ConstantFrozen`, the core's
  `At::constant` and `At::closed_value`, `lus_decide/src/full.rs`. It
  follows L644e, whose naming reaches any depth.
- L547d, L644a: `.ref` of a key works at one level; `pair.rest[1].ref`
  gives LUS9002 after 64 moves, in `lus_elab/src/memory.rs` (`bind`,
  `in_constant`, `frozen_fact`, `bind_address`).

- left.md:38: `x = const { memory.index(at = table.ref, i = 1) };`.
  Checker side fixed here: `index` and `slice` gave their equation as a
  name of the run, which could not be written back (LUS9003); it is
  `.Refl`, and a name of the run in an erased part of a value form is
  LUS2035. The kernel still refuses the `const` (LUS7001: its strict
  evaluator does not compute `index` on a static address); sent to kernel
  (#392) with the repro. The test of an accepted `const { index(..) }`
  goes in with the kernel's fix.
- left.md:27 (L547d, L644a): backend (#396) hands it to me with :28; I
  keep clear of `memory.rs` `ends`, which `fix-rivals` changes.
- left.md:84: `Builtins::nat_of_u64`; `Fact::name` and
  `memory::gives_back` as strings; one path of an address (M4);
  `Builtins` as a lookup (M7). Fix what simplifies, record the rest.

## Moved to the next round

- The cost of many reads of one constant: the fact of each read names the
  constant (2.10), so a hole compares its goal with the fact of every read
  before it, and twenty reads take about 1,157,000 calls. An index of the
  hypotheses in scope by head and closed arguments in
  `lus_decide/src/contents.rs` `Run::by_hypothesis` would cut it. Moved:
  the language comes before the speed of the checker.

## Closed

- L837a (eaf7dab), L471a at one level (6421505), R1857b in the core
  (9c73ec8).
- L471a nested: the value form drops the casts of the items, and a `const`
  where an array is expected is checked against the array (514dd82).
- Closed on `049876a` before any change here, each tried again: L208b
  (`.ref` of a constant that is not top level), L208c (a top-level array
  constant copied to a local), L208d (an erased local array as a plain
  binding), L224a (a static cell with an array literal), L224b (a key given
  an array literal), L1032 (a top-level array constant in an erased
  position).
- L51 is no defect: 2.11 now makes a literal at a key's sign or width one
  literal per copy, checked against every type the keys can give, and
  `rationale.md` 2.11 rejects the goal of 3.1 the entry asked for. `0`,
  `1` and `255` at `Integer(.Unsigned, width)` pass; `256` is LUS2015.
- L644e: a top-level constant kept folded in a type (2.10). Core: the
  branch `folded`, merged in 4836f0d. Kernel: walk's df98a4a9, and
  cc1ecd3, where a constant is a value in hand. Its value is shared across
  mentions in a6485ce.
- L564b is no defect, by 1.2 and rule 6 of 1.3. A call that gives a new
  value is LUS4021 in a type, and an erased function holds its function
  binders at `0`, so no bound value is read back into a type. The search
  for it found that the core did not read the declared result type of a
  function that runs, nor the type of a declared one: aa13ca7, with tests
  in 26efe33.
