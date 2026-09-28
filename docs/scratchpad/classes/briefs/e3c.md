# E3c: branch hypotheses fixed, in the elaborator and the core

Your WP fixes what a review found in the branch hypotheses (`c2.md` E3b,
commit `e21aabc`), on the elaborator's and the core's side; the kernel's
side is another WP. The findings are `docs/scratchpad/classes/reviews/e3b-k5.md`;
the decisions they needed are the rows "review of E3b" of `plan.md` 3.1.
Read both first, then `briefs/e3b.md` (the contract the kernel checks),
`c2.md` E3a and E3b, the row E3b of `plan.md` section 7 (what E3b left
owed), and `lang.md` 2.6 (the hypothesis of a branch, the stuck
unification, as it reads now), 3.1 (`Empty`, how an error lists a
hypothesis) and 3.2.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.

## What to fix

- Finding 1: a later index equation whose two sides have types that do
  not convert (after the equations solved before the stuck one) is
  dropped, with every one after it (`lang.md` 2.6). In `index_answer`
  and `same_constructor` of `lus_elab/src/matching.rs`, type each later
  equation by its own sides and stop the list at the first whose types
  differ. The kernel will expect exactly that list.
- The core typing pass (`lus_core/src/check/typing.rs`) checks which
  hypotheses a branch owes, not only that each is an `Eq`: one
  `Eq(T, e, .C(fields))` for a solved constructor branch (with `e` the
  value the scrutinee had or the refined name, as the kernel accepts),
  the open equations in order up to the first of two types for a stuck
  one, one `Eq` for a tuple branch, none for a catch-all.
- Finding 4: in an error, a `match` prints in the grammar of `lang.md`
  2.1 (`.C` with the dot, a branch as `pattern { body }`, no `=>`, no
  `,`) and without its hypotheses; the `with (..)` form stays for `lus
  dump core` only. A call prints with its arguments, and a name the
  checker made prints as the hypothesis lists it by origin, never as
  `_'1`: fix the expected texts of `lus_elab/tests/elab_holes.rs`
  (`Eq(both(), (_'1, high))`, `Eq(decide_le(), Yes)`) by fixing the
  printer, and re-bless the snapshots that change (read each diff). If
  the printer for errors is `lus_core/src/print.rs`, another agent edits
  that file now for new terms: add a mode or a function beside what is
  there and touch nothing else in it.
- Finding 5: `Empty` as a goal is the prelude's `Empty` only
  (`is_empty_type` in `lus_elab/src/holes.rs`).
- From the row E3b of `plan.md` section 7: `Empty` goes through
  `translate` as the stand-in `Eq(Nat, 0, 1)`: give it its own entry in
  `lus_core/src/arith/translate.rs`, matched by the kernel's reading of
  the certificate (read `lus_kernel/src/arith.rs` for the format; do not
  edit the kernel, and if the kernel must change, say what in your
  report); a tuple index against a tuple index is split by the
  elaborator as the kernel splits it; `lus_core/tests/written.rs`
  `a_branch_with_hypotheses_is_not_taken_by_evaluation` has a hypothesis
  that is not an `Eq`: respell it.

## Tests

The review's case of finding 1 as a `holes/ok` program (it must check
with the kernel once the kernel side lands: until then it is refused
with LUS7001, so put it in the `LATER` list's shape by reporting it, and
test the elaborator's list of hypotheses in `lus_elab` tests); a case
with a hole under a `match` on `self(..)` (the review's `g8`) as a
`holes/ok` program, reported the same way if the kernel still refuses
it; a `lus_core/tests/typing.rs` test per kind of branch (the right
hypotheses accepted, a wrong or missing one refused); the printer on a
`match` in an error. Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_elab/src/{matching,holes,print,hypotheses}.rs` for these parts,
`lus_core/src/check/typing.rs` for the hypotheses of a branch,
`lus_core/src/arith/translate.rs` and `lus_decide/src/{omega,proof}.rs`
for `Empty`, `lus_core/tests/{typing,written,index_unify}.rs`,
`lus_elab/tests/elab_holes.rs`, `compiler/tests/holes/**` for these
cases, the snapshots that change. Nothing else. Other agents work now
on `lus_core/src/{term,eval,conv,quote,zonk,print,class}.rs` (new
terms, with not-built arms in the passes), `lus_elab/src/{fix,loops,measure,measure_search,passes,top}.rs`
and `lus_kernel`: make no unrelated edit in any shared file.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15), in the order: finding 1, the typing check, finding 5, the
printer, the owed items.
