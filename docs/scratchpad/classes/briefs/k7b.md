# K7b: the kernel's `const`, fixed

Your WP fixes what a review found in the kernel's `const` (`c2.md` K7,
commit `c73ee7d`). The findings are `docs/scratchpad/classes/reviews/k7.md`;
the decisions they needed are the rows "review of K7" of `plan.md` 3.1.
Read both first, then `c2.md` K7, `plan.md` 3.2 (the bullets on `const`)
and `lang.md` 0 (the trusted parts), 2.8 (what may not end), 2.11 and
2.15. You build the kernel apart from the core (`docs/scratchpad/compiler/m7.md`,
"Why a second checker"): read `lus_core/src/strict.rs` and
`lus_core/src/eval.rs` only where a finding compares the two.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.

## What to fix

Findings 3 (the kernel side), 4, 5, 6, 7, 9, 10 and 11 of the review:

- 3: the proof inside `.Yes(p)`, `.No(p)` and `.Error(p)` of a machine
  extern on literals is, in the kernel's evaluator as in the core's, the
  decided hole of `Builtins.equations` for that equation applied to the
  literals (drop the opaque proof). The kernel types such an application
  only when the literals satisfy the equation (it decides it), with the
  type the equation gives at those literals; the hole bare, or applied
  to anything but literals that satisfy it, is refused. Conversion
  compares these applications like any.
- 4: `eq_u64` on equal literals is `.Yes(.Refl)`.
- 5: a definition that may not end is stuck whichever path forces it
  (`forced`, `read_back`, `take_apart`, `Frame::Proj`, `agrees`); the
  lazy `whnf` the strict evaluator calls never unfolds one. Fix the test
  that passed for the wrong reason: `spin` transparent with its entry in
  the table, as the elaborator makes it.
- 6: erased arguments, erased tuple fields and erased bindings are not
  run by the strict evaluator. A test with a lemma that has a body and
  matches on a ghost, and one with a long loop in a ghost field.
- 7: a function with a `mut` or `Ptr` parameter, or `PiClass::Runs`, is
  stuck.
- 9: one step is one reduction (a β, the unfolding of a global, a
  `match` on a constructor, a projection, a machine equation), counted as
  the core counts it; the core's nesting limit; `agrees` compares deep
  value forms without a depth limit of its own; a deep result drops
  without overflowing the stack (drop it iteratively).
- 10: `machine()` computes `succ_u64` and `add_u64_checked` through
  their `Builtins` fields; tests for the constructor branch
  (`ctor_branch`'s `push_as`) and `refine`'s `closedness_of`.
- 11: a self call, or a call inside the cycle of forward declarations,
  passes every key unchanged (LUS6004, `lang.md` 2.15); the kernel
  refuses one that does not.

Findings 1, 2 and 8 wait for `Term::Const(e, v)`, which another agent
adds to the core now; a later WP builds the kernel's check of it. Do
not start them.

## Tests

`lus_kernel/tests/strict.rs` and `lus_kernel/tests/refuse/*.rs`: one
test per finding, each failing before your fix; paste the names. The
programs of the review (`t3`, the `spin` case, the ghost loop) as tests
through the checker where they elaborate today. Acceptance:
`compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_kernel/src/{strict,eval,conv,typing,marks,ending}.rs` for these
parts, `lus_kernel/tests/{strict,refuse/*}.rs`. Nothing else. Another
agent may add a not-built arm to kernel files for the core's new memory
terms: make no unrelated edit, so that the diffs merge.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15), in the order 5, 7, 6, 4, 3, 11, 10, 9.
