# E5c: the core's strict evaluator fixed, and what `const` still owes

Your WP fixes the core's strict evaluator and lands what `c2.md` E5 left
owed on the core's side. The findings are
`docs/scratchpad/classes/reviews/e5.md` 5 and 6; the decisions are the
rows "review of K7" and "K7b" of `plan.md` 3.1 (one step is one
reduction, counted alike in both evaluators; erased parts not run; a
binding whose value may not end is not erased); what is owed is the row
E5 of section 7. Read them first, then `c2.md` E5 and K7, and `lang.md`
2.8, 2.11 and 2.15. Read `lus_kernel/src/strict.rs` only to count steps
as it does (its `tick`), nothing else of the kernel.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.

## What to fix

- `reviews/e5.md` 5: the cost of the strict evaluator is bounded by its
  steps: the erased `fuel.below(_)` spine does not grow and is not
  copied each turn (erased parts are not run and not carried); a
  non-tail recursion is linear in its steps. A loop of ten thousand
  turns with an erased fuel runs in well under a second in a debug
  build; a hundred thousand turns too.
- One step is one reduction (a β, the unfolding of a global, a `match`
  on a constructor, a projection, a machine equation), as
  `lus_kernel/src/strict.rs` counts; the nesting limit stays 2000. A
  test that the two evaluators give the same count on the same term.
- `reviews/e5.md` 6: a lambda is a value form only when it captures no
  runtime variable; otherwise the `const` is stuck at that variable.
- A binding whose value may not end, of any class, is not erased: a
  `const` that reaches it is stuck there (`lang.md` 2.8).
- Owed by E5: the unit tests of `lus_core/tests/{eval,conv,strict}.rs`
  for K8 and the strict evaluator; the ghost constant `pub k: 0 u64 = 3;`
  (a top-level definition written `0 T`: erased, no place in code; a
  field in `lus_core/src/signature.rs` that `lus_core/src/check/erased.rs`
  reads, set by the elaborator where it reads the mark of a top-level
  definition, LUS9001 today); `a_sum_over_a_binding_of_a_million`'s
  `.holes` re-blessed if it changes.

## Tests

`lus_core/tests/strict.rs`: the long loop with a time bound, the
non-tail recursion, the count of steps, the lambda that captures, the
binding that may not end; `eval.rs` and `conv.rs` for K8 at every edge;
a `holes/ok` case for the ghost constant. Acceptance: `compiler/check.sh`
passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_core/src/{strict,eval}.rs` for these parts,
`lus_core/src/signature.rs` and `lus_core/src/check/erased.rs` for the
ghost constant, the least edit in `lus_elab` that sets it (report
where), `lus_core/tests/{eval,conv,strict}.rs`, `compiler/tests/holes/**`
for these cases. Nothing else. Other agents work now on
`lus_core/src/check/closed.rs`, `lus_elab/src/{constant,expr,call,matching,holes,loops,measure,measure_search,passes,top}.rs`
and the kernel: make no edit there beyond the one for the ghost
constant.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15), in the order 5, the steps, 6, the binding that may not end,
the ghost constant, the tests.
