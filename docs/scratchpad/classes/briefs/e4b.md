# E4b: recursion fixed where the fuel is inferred

Your WP fixes what the review of recursion found (`c2.md` E4, commit
`9f01937`) on the side of the core and the elaborator. The findings are
`docs/scratchpad/classes/reviews/e4.md` 1 to 7. Read it first, then
`c2.md` E4 and K6, `recursion.md` S2 and S4 to S9, the row E4 of
`plan.md` section 7, and `lang.md` 2.2, 2.8 and 2.14. The kernel's side
of finding 1 (its `ending.rs` walks defaults and declared types) is
another WP: do not edit `lus_kernel`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Up to three agents share this machine (4 cores, 15 GB). Run every
   cargo command, `check.sh` included, with `export CARGO_BUILD_JOBS=2`
   in the same shell command.

## What to fix

- **1 first: it is a soundness hole.** A loop that never ends written in
  a default (`Binder.default`) or in a declared type (a forward
  declaration's or an `extern`'s type, a `pub f: T = ...`'s `T`) is
  checked for its end like a body: `recursion.rs` walks defaults, the
  group walk reads `decl.ty`, and `top.rs` `unproved()` finds a `Fix`
  there even after quoting lost its origin. One that ends by a measure
  there gets its inferred fuel as in a body. The two programs of the
  finding are refused with LUS5005; the measure cases are accepted.
- 2: the outer loop's measure search does not judge an S4 jump while the
  inner loop's measure is not known: `Decide::attempt` counts `Ok(false)`
  with no error as not holding, or the inner search runs first; the
  second candidate of the finding is found; a non-decreasing jump is
  LUS5005, not LUS3001.
- 3: recursion through a forward declaration, and a cycle of two or more
  through forward names, gets an inferred fuel (`lang.md` 2.8, "directly
  or through a forward declaration").
- 4: the first attempt does not make a loop that is not `unbounded`
  transparent: the finding's `p` is LUS5005, not LUS9002.
- 5: after LUS5005 the definition is opaque: a later proof that needs it
  to reduce is "not checked: ... (mentions bad)", not LUS9002.
- 6: no message prints the fuel, an index or `below`: LUS5002 and LUS5001
  print the call as the source writes it, at the right definition.
- 7: the tests the finding lists, and the rewind test made to test a
  rewind (a run that fails and rewinds against one that never tried).

## Tests

One test per finding, each failing before your fix: `holes/ok`,
`check/fail` or `elab/fail` fixtures for the programs of the review,
`lus_elab/tests/elab_loops.rs`, `elab_measure_search.rs`,
`lus_core/tests/recursion.rs`. Acceptance: `compiler/check.sh` passes,
and `cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (20 LUS9001, 2 LUS2011,
1 LUS2013, 1 LUS2024; paste both).

## Owns

`lus_elab/src/{fix,loops,measure,measure_search,passes,top,holes,print}.rs`
and `lus_core/src/check/{recursion,usage}.rs` for these parts, the test
files above, `compiler/tests/{holes,check,elab}/**` for the cases you add.
Nothing else. Other agents work now on the kernel and on
`lus_core/src/{term,store,value,eval,conv,quote,zonk,print,class,signature,testing}.rs`:
make no edit there; if you need one, stop and report it.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15), in the order 1, 4, 5, 3, 2, 6, 7.
