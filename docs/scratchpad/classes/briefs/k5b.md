# K5b: the kernel's `match` fixed

Your WP fixes what a review found in the kernel's `match` (`c2.md` K5,
commit `e21aabc`). The findings are `docs/scratchpad/classes/reviews/e3b-k5.md`;
the decisions are the rows "review of E3b" of `plan.md` 3.1. Read them
first, then `briefs/e3b.md` (the contract), `c2.md` K5, and `lang.md` 2.6
(as it reads now: a later index equation of two types is dropped), 2.8
and 3.1. You build the kernel apart from the core: another agent fixes
the elaborator's side at the same time from the same rule.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.

## What to fix

- Finding 1: `hypotheses` in `lus_kernel/src/matching.rs` owes, for a
  stuck branch, the open equations in order up to the first whose two
  sides' types do not convert, and none after it (`lang.md` 2.6).
- Finding 2: a hole inside a branch of a `match` on `self(k)` is refused
  by the ending check (the review's `g8`); the core accepts it and so
  did the kernel before `e21aabc`. Find which step of `ending.rs`
  (`parts`, `Pieces`, a hypothesis type or a `Decided` goal that mentions
  `self`) refuses it, and fix it without accepting a real non-structural
  call through a hypothesis.
- Finding 3: rename the mutation `OpenEquationKept` for what it does (an
  equation reversed) and add the one `c2.md` K5 names (a solved branch
  given the index equations instead of `Eq(e, .C(fields))`), which must
  be refused; `the_hypotheses_of_a_branch_are_mutated` asserts each
  verdict; a kernel test where a branch body uses its hypothesis at
  runtime, refused (a hypothesis counts at `Zero`).
- Finding 5: `Empty` as a goal is the prelude's `Empty` only
  (`is_empty` in `lus_kernel/src/arith.rs`).
- Read `lus_core/src/arith/translate.rs` after it lands if the other
  agent gives `Empty` an entry of its own there; the kernel's reading of
  a certificate of `Empty` must accept what the core will send: if it
  changes, report it.

## Tests

`lus_kernel/tests/{matching,evidence,ending,mutants,refuse/matching}.rs`:
the review's case of finding 1 as a core term (accepted with the short
list, refused with the long one); `g8` through the checker (accepted);
a non-structural call hidden in a hypothesis (refused); the mutants;
`Empty` only. Acceptance: `compiler/check.sh` passes.

## Owns

`lus_kernel/src/{matching,ending,arith}.rs` for these parts,
`lus_kernel/tests/{matching,evidence,ending,mutants,refuse/matching}.rs`.
Nothing else. Another agent works now on `lus_kernel/src/{typing,strict,marks,eval,conv,class}.rs`:
make no edit there.

## Budget

About 350k tokens. Stop at rule 15 if it grows: finding 1, 2, 5, 3.
