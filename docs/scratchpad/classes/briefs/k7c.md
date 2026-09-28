# K7c: the kernel checks `const` and keys

Your WP builds the kernel's check of `Term::Const` and of keys, the
findings 1, 2 and 8 of `docs/scratchpad/classes/reviews/k7.md`, with the
decisions of the rows "review of K7" and "K7b" of `plan.md` 3.1. Read
them first, then `c2.md` K7, the rows K7, K7b and E5 of `plan.md` section
7, and `lang.md` 0, 2.8 and 2.15 (as it reads now). You build the kernel
apart from the core (`docs/scratchpad/compiler/m7.md`, "Why a second
checker"); `Term::Const` is in `lus_core/src/term.rs`.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.
3. Known state: the kernel refuses `Term::Const` with a not-built arm.
   Another agent makes the elaborator write it at the same time: until
   that lands, test with core terms built by hand.

## What to build

- `Term::Const(e, v)`: the kernel checks that `e` is closed (its
  `is_closed`), that `v` is a value form of the type of `e`, and that its
  strict evaluator gives `v` from `e` (`strict::agrees`); evaluation and
  conversion read `v`; `e` counts at `Zero` in marks (it does not run).
  A `Const` whose `e` is stuck or whose `v` is not what `e` gives is
  refused (a `Why` of its own if none fits).
- A key's argument at a call is a value form or a `Const` (finding 1): a
  closed term that is neither is refused, so a token spent through a key
  of class `1` is refused; count a key's argument as the class of its
  type where the key's value is used at runtime inside the callee,
  as `lang.md` 2.15 says (a fresh value at each mention for class `1`,
  which a value form with no token inside allows).
- A binding whose value may not end is not erased: the strict evaluator
  is stuck at it (`plan.md` 3.1, row "K7b").
- The row E5 of section 7: the kernel refuses `std.ord.max` through a key
  with "a class written on a type does not fit": find the cause (a
  kernel bug or a core term that is wrong) and fix it on the kernel's
  side, or report what the core must change.

## Tests

`lus_kernel/tests/strict.rs` and `lus_kernel/tests/refuse/*.rs`: a
`Const` accepted; a `Const` whose `v` is wrong, whose `e` is not
closed, whose `e` is stuck, refused; the review's token program refused;
a key given a value form accepted; `ord.max` through a key accepted.
Acceptance: `compiler/check.sh` passes.

## Owns

`lus_kernel/src/{typing,strict,marks,eval,conv,class}.rs` for these
parts, `lus_kernel/tests/{strict,refuse/*}.rs`. Nothing else. Another
agent works now on `lus_kernel/src/{matching,ending,arith}.rs` and
`lus_kernel/tests/mutants.rs`: make no edit there.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15), in the order `Const`, keys, the binding that may not end,
`ord.max`.
