# Open items of `lus_kernel` and `lus_decide`

Each item was checked on the trunk at 09e7d2c. L<n> is the line of an entry
of `findings.md` at 12e2a18, R<n> a line of the README there; a letter is one
claim of the entry.

## `lus_kernel`

- **L657d, L785h** `objective_by_name`: closed, fa914b5. The kernel reads
  its own list of 3.8 (`objective::by_name`), found by the name of the
  library a global is, and no longer the elaborator's table.
- **L795b** LUS4028 in the kernel: closed, 090fa3e and 623347e (a lambda
  captures no fact and no value whose type is not objective), f94863e (a
  token captured is held at `0`), tests f0941c8 (`tests/captures.rs`).
- **L827** two calls that differ by unfolding, at nesting 12: closed,
  7a70256 (conversion unfolds lazily, the higher head first).
  `nested_calls_whose_operands_differ_by_unfolding_are_equal_at_any_nesting`
  in `tests/spine.rs` runs it at 12, 16 and 40.
- **L832a** `branch_scope` repeats `ctor_branch`: closed, c8fd5d3. One
  helper, `part`, takes the branch apart, refines the context and types the
  fields, and `ctor_branch`, `tuple_match` and `branch_scope` all read a
  branch by it; `bind_fields` pushes the fields for typing.
- **L837d** the placeholder counter: not a defect. 386822b states why the
  count spans the whole program: a value typing made outlives the check of
  its global, so a variable handed out again could stand for two binders.
  `placeholders_never_repeat` and
  `placeholders_that_run_out_refuse_instead_of_repeating` in `eval.rs`
  test it.
- **R1844** arguments that grow at each nesting: closed, 8d5ff11. 3.6 says
  a reach that does not end, as with `other: Self(.Succ(n))`, stops at a
  limit of the compiler and the hole is not decided. The walk now reads at
  most 65,536 types and refuses with `Limit`, where before the check of
  the declaration did not end. Tests in `tests/formation.rs`.

Tests built by hand. Each rule had a test on core terms built by hand
(e87abc0b, 28e7ff4 and earlier). Each now has a test from source through
the real pipeline: the program is elaborated, and where the elaborator
refuses the wrong program first, the accepted one is changed in one term,
as a checker that was wrong would give it, and the kernel alone refuses.
The hand-built tests stay.

- **L760d** a list literal checked as an array is the `contents` of its
  items: closed, 9da4012 (`tests/array_lists.rs`).
- **L785d** the length tests of `tests/source.rs` that take either refusal:
  closed, 8aafe61 (`tests/lengths_given.rs`). Each rule of a
  `wrong_length` test is asked of the accepted program with the array one
  cell longer, the proof of another list, or no proof; the kernel alone
  refuses `f`.
- **L807c** an `Array(T, m)` in scope under a list function: closed,
  9da4012 (`tests/array_lists.rs`), with the cast of 3.4 at another
  length.
- **L832c** the walk of open invariants opens a branch through
  `open_branch`, and `Thread` in `in_table`: closed, 8f0d09f
  (`tests/open_branches.rs`). The kernel's `size::in_table` was called by
  nothing, so it is removed there; a `Thread` has its word by the layout
  of its declaration, which the test reads.
- **L837e** a `const` past the step limit of 2.15: closed, 2d7150d
  (`tests/const_steps.rs`). `check_program` refuses a `const` one turn
  past the 10,000,000 steps with `Why::Limit`, and computes the last turn
  that fits; it runs in about 5 s.

## `lus_decide`

- **L284b** a field of a call of a definition is one leaf: closed, baae99a.
  The base of the field is the call glued again to what it unfolds to, so
  the closure takes congruence at its arguments (3.2). Test: the holes
  fixture of that commit.
- **R1860a** names from before `Content`: closed, ed95eb7
  (`lus_decide::contents`, `full_content`, `content_ty`). The rest of
  R1860, `FreeArray` and `ERASED_*` in the backend, is not of these crates.

## Seen while writing the tests, sent to model

Model settled both as real defects: the first holds where `std.memory` is
not loaded, since `array_len` is there (sent to backend, #243, with a
proposal to move it to the prelude), and with it the cast argument leaves a
length unknown, LUS2002 (sent to elab, #239). The second is
`array_as_content` reading the written mark, not the held class (sent to
backend, #243).

- A list for an erased array given in a function body, `b: 0 Array(u64,
  add(n, m)) = append(cells, a)`, is LUS3001 "these numbers break the
  equation", where the same list in an extern signature passes.
- `fact: Eq(contents([1, 2], T = u64), x) = .Refl` with `x: Array(u64, 2)
  = [1, 2]` is LUS2001; the other order passes.

## The items of `left.md`

Checked on the trunk at b2ff3e52.

- **left.md:49**, the kernel's closures that were only on lanes (L832a
  c8fd5d3, L760d and L807c 9da4012, L785d 8aafe61, L832c 8f0d09f, L837e
  2d7150d): all are on the trunk at 7c8bb004. Nothing to merge.
- **R1853a**, left.md:44: closed. A let-bound tuple matched ties the names
  of its fields to the tuple's items: `take_apart` in `matching.rs` reads
  the binding's value (2.7), tested by
  `a_bound_tuple_matched_ties_its_names_to_its_fields`. Two tuple indices
  are split field by field (`matching.rs`, `split`), which lang.md 2.6
  says since layout's 79eb02fe; tested from source by
  `two_tuples_of_one_tuple_type_split_field_by_field`, 56625f93.
- **left.md:75**, the `KNOWN` cases of `tests/agree.rs`: all eight are by
  design, 04263670. D86 (README) makes them refusals of the kernel; walk
  rewrites `agree.rs` for it.
- **left.md:84**, the type of a `Fix` self-name: closed. The sha written
  here before, 4a253774, names no commit; the work is 379f624f.
  `typing::self_name_type` builds it at every site (`fix_type`,
  `self_type`, `class.rs`, `action.rs`); the other `ValueKind::Pi` built
  in `typing.rs` are the types of a former, a constructor and a lambda.
- **L566**, the kernel side: 39d654a5, on the trunk at 7c8bb004 with elab's
  4f14333e.
- **The compile-time rule** of 2.15: 44a8558d, with 8a2b8b7d and
  05e3be99 (a lambda in an erased position chooses nothing; in a function
  the checker runs `const T` is no key, in the judgment of a type too). The local
  function of an inferred fuel restates its definition's keys and `Type`
  binders: it is accepted when its call is the whole body of the
  definition's lambda, it is given the definition's binder at each chosen
  place, and its self calls pass that binder on unchanged (lang.md 2.15,
  data's 4e278cec). The tests that typed a lambda with a key as a loose term
  type it as a definition's value; the list of reasons counts `Chosen`.
- **L471b**, the kernel side: 40ddf8e0. Typing records a call, where it
  runs, through a function value whose type takes or gives a value used
  once and is not of class `0`, and not off a local held at `0`; the table
  of actions reads the record. The wip's separate typed walk (c6991903) is
  gone. data's core side is b0179143 and f50ab9f4; the two agree, and
  `tests/action_calls.rs` takes an entry out with `unset_action` to show
  the kernel alone refuses a table that misses one.
- **left.md:25**, LUS4026: cf4ec29c, `order.rs`. Typing records each call
  of a global with keys where it runs; a root call judges the instructions
  it reaches through the instances of the globals, each read once, and the
  root is refused at its call (`Why::Order`). Past 65,536 instances a walk
  stops with `Why::Limit`, which `compiler.md`'s table of limits should
  list. Cases agreed with data (08652663) and elab: an erased position is
  not judged. Tests in `tests/orders.rs` on `examples/flag.lus`.
- **Found by loops**: a loop that stands in a type, through a local a type
  names, was refused at the call of its own name (`Why::Action`): 30e4c7f7,
  the name of a loop that is no action is a known function in its body.
- **left.md:38**, the kernel side (data's FOUND): 7c7d03b9. `index` on an
  address that is no cell of the run gives `at_cell(at, i)` and `.Refl`;
  `slice` gives `at_offset`, no value form, as the core refuses it too.

- **D86**, `tests/agree.rs`: done by walk on the trunk (99039713); reviewed
  here. Each of the eight terms is a kernel refusal by its reason, and each
  source form has its fixture: LUS2001 `mismatch_in_a_declared_binding`,
  LUS2014 `a_constructor_with_no_branch`, LUS2003
  `a_branch_that_indices_rule_out`, LUS2008
  `too_few_fields_for_a_tuple_pattern`, LUS2018
  `a_mark_the_type_cannot_have`; branches out of order have none.
- **left.md:28**, `Form::ValueFrozen` at any depth: nothing for the kernel.
  `cells::named` already names fields and elements at any depth; the
  refusal came from the core's quote of a record's array field as a `Cons`
  chain, which data fixed.
- **The `decide` gap** (elab's FOUND): closed, 6f494a63. data settled the
  text (lang.md 1.1, cbda8dc4): every binder that a term in an erased
  position brings is held at `0`. The kernel holds at `0` each local bound
  while the walk stands in an erased position (`Context::push`), so the
  call through a lambda's parameter, in a lambda named in a type, is a
  term. Test `a_call_through_a_parameter_of_a_lambda_named_in_a_type_is_a_term`.

- **Found by walk**, an order walk through a global the run was not given
  found no calls there: 45fadf31. `order::calls_of` types such a global the
  first time a walk reaches it, so the verdict does not hang on which
  globals one run checks. Test
  `an_order_is_judged_through_a_definition_the_kernel_was_not_given`.
- **lang.md 2.6**, hypotheses checked before the refinement (data's text,
  3eb6eb26): 6e32356b, then 08209ee6. Each hypothesis is checked in the
  scope of the `match` with the fields of the branch, before
  `define_scrutinee`, and its left side is the scrutinee as it was there;
  `as_named` is gone from `Owed`. In the body it is read as every type
  there is, under the refinement. 4389ef58 kept the checked type in the
  body for a while; the kernel then refused 8 library definitions whose
  closed goals restate the hypothesis through refined names, and #389 took
  elab's reading. Tests `a_hypothesis_on_a_named_scrutinee_*`. Data
  merged it (65c50ca0). The source cases run with this kernel on elab's
  side: `f` in check/fail, the closure case and the `lt(i, n)` fact in
  `elab_branch_hypotheses.rs`, the closure case in `lus_cli/tests/check.rs`.

- **Reviewed**, messages' cca3f178 (builtins read by `Known`) in
  lus_kernel and lus_decide: each named field became the lookup of the
  same entry, arms in the same order; all 353 lookups ask the accessor of
  their entry's kind (a wrong kind would read `None`). `Known` is the
  table of the signature, no pass of the core. Nothing to fix.

- **lang.md 2.10**, a call that is a term and is given values is in hand
  (layout's text, 5f192adb, from backend's FOUND on `counted_of`):
  53971074, `cells::given_values`. The walk to a name stops at a call of a
  global that runs, whose result is declared at `1` or `*` (read over the
  callee's own binders, so `absurd` at an array type is out), and whose
  arguments for binders held in the program are in hand or of an integer
  type. Tests in `tests/in_hand.rs`. The source case lands with data's
  `filled.rs` side, carried by layout.

## To resume

Branch `classes-k16wfw` on 53971074: the trunk 2777be5f and layout's
5f192adb. Sent to layout to land with the core side of 2.10.
