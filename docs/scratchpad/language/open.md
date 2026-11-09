# Left open

What the language work leaves for the next round: defects still failing,
findings of the review of the new compiler code not carried out, and what
was learned about working. When this round closes, this file moves to the
next round's folder. The status of each defect is confirmed by the last full
run of `lang/merge`.

## Defects still failing

Each keeps a failing case; the reproduction is the case.

- **Core and kernel disagree.** `.Reflexivity` for `got == nth(items, i,
  inside)` after `v = values[i]`: the checker accepts it, the kernel refuses
  it with `Mismatch` (`elab_tokens_arrays::a_read_on_the_left_of_an_append_…`).
  First in line: a disagreement is a defect of one of the two checkers.
- **LUS2052 contradicts itself** (`elab_valid::a_hole_of_valid_in_the_content_…`):
  the probe with the entry left out finds `bytes`, the real call does not, so
  the program has no spelling. `--fix` takes that round back.
- **A cast at a position a later argument depends on** (`Room(n = _, ok:
  n <= n)`, `holes/fail/a_cast_at_a_position_a_later_argument_needs`): 3.4
  casts the proof where it should try nothing else. The function that lists
  the positions stops at `n`; the cast comes from another path, not found.
- **Two awaits of `room()` in an async root** (`a_spawn_on_a_full_loop_*`,
  LUS2002 on a slot of the frame, 2.5 and 4.11). Not investigated.
- **`register_cut`**: a write to `REGS[5]` after `device.read` on a slice is
  LUS4018; the cut and cast of a `Device` in `moves.rs`.
- **`an_arena`**: LUS9002 (`CoreError::TooDeep`) in the core on the
  structural self-call of `given_back` (2.8). Which pass is not known.
- **`minimum(decidable_order = decidable_orders.reversed(), …)`** in the full
  program: LUS9003, needing `words[i]` and a later statement ("an index of an
  array that is no cell").
- **To confirm by the last run**, reported fixed by one session and open by
  another: `combine(f = sum, x, y)` at `u64` (LUS2002 where 2.12 says LUS2001);
  `Less(a, b)` at `u64` (a false LUS2029 beside LUS2046).
- **Cost of a hole** (`work::a_hole_costs_nothing_for_the_facts_…`): 546 calls
  a statement with sums and 865 with products, against 300 allowed. Each
  product atom is converted against every earlier one. A cheaper way to tell
  atoms apart has to be shared with the kernel.
- **`holes/ok`**: five fixtures report "no hole", three of them with no `_`.
- **Seen once**: a check of the points program gave LUS9003 with a cache
  folder another run was using; not reproduced with a fresh one.
- **The Rocq model** of `read_modify_write` at `.Or` and `.And` was written
  where no Rocq was installed: build `model/` once.

## Findings of the review not carried out

The reviews are in the Board files `f_qguakz4i0q` (equality), `f_hq0qjbpcle`
(comparisons, table), `f_7gxi05xaih` (calls), `f_e6vzb57ea2` (levels, the
rest).

- **Hoisting by types, with no retry** (approved, not done). An operator's
  kind depends on the type expected where it is used, which hoisting cannot
  see before the statement is elaborated. Needs the binding made at the use
  and put in front of the statement.
- **A binder's four fields** (`implicit`, `role`, `default`,
  `default_found`) as one `Default`: `implicit` is set apart by the kernel and
  `function.rs`, and the change spans five crates.
- **Equality and conversion, no change of behaviour**: `convert` drops the
  types of the scope, so irrelevance and eta for variables work in
  unification and not where holes are decided (Rocq marks each binder "all
  there is" once); the rule "a `match` takes its branch where the indices
  convert" written twice (`invert` and `of`); `Rows::functions` and
  `Rows::tuples`, and three cast loops in `eval.rs`; proof slots filled with
  values of another type.
- **Smaller**: `numbers.rs` still reads an operand more than once;
  `dependent_calls` tries every ordered pair to a fixed point; `MetaKind`; the
  inline pass drops the facts of a callee's parameters (fixed: the copy of the
  entry states them with `assume`).
- **Not a defect, by design**: the two call tails (`match_with` and
  `apply_binders`) differ on purpose; the library-wide holes of the float
  tests stay, since the core evaluator cannot add a hole per call.

## Questions for `lang.md`

- 1.5 and 2.3 state twice the rule that a `match` on a value of one
  constructor takes its branch where the indices convert (Lean's K-like
  reduction). State it once.
- 3.1, 3.2 and conversion: must every comparison know the types of the
  variables of its scope?

## What worked

- A review of new code by area, read only, each against an established
  project, then decisions by the owner, then one session per area with its
  own files. The reviews were wrong in places; each session checked a
  finding against the code before acting.
- Write the unsound program before tightening a rule: the capture of an
  `In(v)` by a lambda that runs was a real hole, found that way.
- A list of the failures of the base's last full run spares every session
  a run of the base.
- After a merge that renames `Known` variants, `rename_known.py --map
  known_renames.tsv` in `compiler/crates` (Board files `f_phou09c3lu`,
  `f_nilym5of7f`).
- The build cache of the cloud sessions (`build cache` workflow) is worth a
  run when the base has moved far from the commit it was built at.
