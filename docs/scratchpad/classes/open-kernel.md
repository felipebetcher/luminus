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

- **left.md:49**, the kernel's closures that were only on lanes (L832a,
  L760d, L807c, L785d, L832c, L837e): all are on `classes-atkt1t-6ga50z`
  (walk) and `classes-atkt1t-3vnbt3` (data), and reach the trunk with
  group A's merge. Nothing to send again. This file goes with them.
- **R1853a**, left.md:44: closed. A let-bound tuple matched ties the names
  of its fields to the tuple's items: `take_apart` in `matching.rs` reads
  the binding's value (2.7), tested by
  `a_bound_tuple_matched_ties_its_names_to_its_fields`. A tuple index
  against a tuple index is split by all three of the kernel, the core and
  the elaborator; lang.md 2.6 now says so, in the rule of two applications
  of one constructor (79eb02fe, layout).
- **left.md:75**, the `KNOWN` cases of `tests/agree.rs`: all eight are by
  design, 04263670. The core's `type_of` infers and checks no rule a term
  must keep; the elaborator checks those as it writes the core, so no
  program reaches the kernel with one: LUS2001 (a value of another type),
  LUS2014 (a constructor with no branch), LUS2003 (a branch that cannot
  fit), LUS2018 (`1` on `Nat`, three cases), branches written in the order
  of the type, and a tuple branch that binds every field.
- **left.md:84**, the type of a `Fix` self-name: closed, 4a253774.
  `typing::self_name_type` builds it everywhere; each caller gives the kind
  of function it knows, and only `fix_type` knows a tracked one.
- **L566**, the kernel side: 39d654a5. A local held `tracked` is marked
  in the context; the fields a branch binds are held as the table of 2.4
  says for the class of the value they are read off, through
  `class::field_held`; a local held at `0` or `tracked` is no variable of
  the program (2.15). Tested from source in `tests/tracked_fields.rs`,
  with elab's 4f14333e.
- **The compile-time rule** of lang.md 2.15 (data's 7c1af0a5, narrowed by
  ea0da7a8, on `classes-atkt1t-3vnbt3`): done, 44a8558d. A lambda or local
  function that runs with a key, a `Type` or a family binder is refused,
  but the lambda that is a global's value; a binder of a function that
  runs, a binding and a result in the program are refused where their type
  holds a function type that runs with such a binder (`Judgment::NoChoice`
  in `formation.rs`); a type of class `0` or `tracked` is not read through.
  Tests in `tests/key_places.rs` (7 pass); std and examples check clean
  with it. Not yet run: T2 (`cargo nextest run -p lus_kernel -p lus_cli`).
  The `const U` result part is the elaborator's alone (ea0da7a8).
- **L471b**, the kernel side (lang.md 1.3 rule 6, data's 6a6b14e1): wip,
  c6991903. An agent wrote `action.rs`, `running.rs` and
  `tests/action_calls.rs`; it was stopped before its test run ended, and
  the change is not reviewed. Next: read the diff against 6a6b14e1's text,
  run `cargo nextest run -p lus_kernel --test action_calls`, then T2.
- **left.md:25**, LUS4026: designed, not written. Judge a closed order at
  each call of `atomic.load`, `store`, `compare_exchange` (failure),
  `fence` against the table of 4.10 (`Why::Order` to add); keep an order
  that rests on the enclosing global's keys, and after typing walk the
  instances from each call with closed keys, memoized by (global, key
  values), keys being on globals only (2.15). Waits for data's commit that
  adds `Order` and its five constructors to `Known` (after group A lands).

## To resume

Branch `classes-k16wfw`, head after this file. L566 (39d654a5) and
04263670, 17d0b634 go to the trunk in walk's group D batch 2, with elab's
4f14333e. 44a8558d and c6991903 have been fed to no one yet: run T2 on
both, review c6991903, then send walk the branch and commits.
