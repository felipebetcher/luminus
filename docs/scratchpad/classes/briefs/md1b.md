# MD1b: the steps of contents, finished

Your WP finishes `c3.md` MD1, landed in part in commit `7400c7b`. Read
`docs/scratchpad/classes/c3.md` sections 1.3, 1.4 and MD1, `cells.md` C4,
the row MD1 of `plan.md` section 7 (what is owed) and the rows of 3.1
that cite MD1 (how a split is proven, when `set_nth_append` applies, the
length of an array's content), and `lang.md` 2.10, 3.1 ("Contents") and
3.2. Read `lus_decide/src/cells.rs` and its tests entire first.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.

## What to build

- The prelude gains, in the part on `Nat` of `std/prelude.lus`,
  `pub eq_nat = function (a: Nat, b: Nat) -> Dec(Eq(a, b))`, proven by
  structural recursion, no hole left open that 3.1 does not decide, no
  `extern`. `lus check --root std=std std/prelude.lus` stays as it was
  but for nothing new (paste the counts). This is the one library edit
  you make; `lang.md` needs no change.
- The proof of a split: an erased `match eq_nat(i, j)` whose `.Yes`
  branch is the side under `Eq(i, j)` and whose `.No` branch the side
  under `Not(Eq(i, j))`, each leaf's proof closed over its split
  hypotheses as the branch binds them. `reach` returns one proof for a
  question that holds on every side; a read whose value differs on the
  sides has no single value and is not `full`.
- The hypotheses brought to normal form by the steps before the 3.2
  closure of `full_cell` (`lang.md` 3.2); the step that replaces a list
  by the other side of an `Eq` hypothesis goes if the normal form covers
  it.
- `CellNames` from `Builtins`: the fields `cell_at`, `update`, `append`,
  `replicate`, `take`, `drop`, `length`, `set_nth`, `list`, `nil`,
  `cons` exist now (MC1a). The sixteen lemmas and `eq_nat` get fields in
  `Builtins` too, registered by name where the other builtins are
  (`lus_elab/src/top.rs`, match arms only), and the lookup by name goes.
- A test against the real prelude: elaborate `std/prelude.lus` (a test
  in `lus_elab/tests/` or `lus_cli/tests/` that may use `lus_decide`),
  take `CellNames` from its `Builtins`, and run a read over a write, a
  split and a `length` through the real lemmas, each proof typed by the
  core.

## Tests

`lus_decide/tests/cells.rs`: a split's proof typed by the core against
its goal; a read after a swap at an index undecided against both;
`full_cell` over a hypothesis that needs a step. The test against the
real prelude. Acceptance: `compiler/check.sh` passes.

## Owns

`lus_decide/src/cells.rs`, `lus_decide/tests/cells.rs`, the `eq_nat`
definition in `std/prelude.lus`, the new `Builtins` fields in
`lus_core/src/signature.rs` and their arms in `lus_elab/src/top.rs`, one
new test file under `lus_elab/tests/` or `lus_cli/tests/`. Nothing else.
Other agents work now on `lus_elab/src/{constant,expr,matching,holes,loops,measure,measure_search,passes,top}.rs`:
in `top.rs` add the arms only.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15), in the order: `eq_nat`, the split's proof, `Builtins`, the
real prelude test, the normal form of hypotheses.
