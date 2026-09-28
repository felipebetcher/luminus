# E5d: the elaborator writes `Term::Const`, and a `const` over a key

Your WP lands the two items E5b could not (row E5b of `plan.md` section
7): the elaborator writes `Term::Const(e, v)` into the core, and a
`const` stuck only at keys stays as its plain term. Read the rows
"review of K7" and K7c of `plan.md` 3.1, `reviews/k7.md` 2, the rows E5,
E5b, K7c and B3 of section 7, `c2.md` E5, and `lang.md` 2.15 (as it
reads now: a `const` or a key argument stuck only at keys is computed in
each copy).

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.

## What to build

- Every `const e` whose value is a value form, and every key argument
  that is not a value form already, is written into the core as
  `Term::Const(e, v)`: `e` as elaborated, `v` its value form, kept
  through zonking. Every pass that still refuses `Const` reads it: the
  core's passes read `v` where the term runs and count `e` at `Zero`
  (`check/*` may already, after MC1b: check), `lus_elab/src/matching.rs`,
  `lus_decide/src/proof.rs`, and the backend (which lowers `v`).
- A `const`, or a key argument, stuck only at keys of the definition
  (or `Type` binders) is written as its plain term `e`, not as the lazy
  value the meta was solved with: today that value is re-quoted, the
  binding that `/` elaborates to is inlined, and the core gets a `match`
  on a call, which `usage.rs` refuses (LUS9003 on `k = const { n / 2 }`
  with `n: const u64`). Write `e` in the meta's place (a store method
  that sets the node, or not making a meta for it at all).
- The backend computes such a term per instance (B3 left
  `a_const_over_a_key_is_computed_at_the_instance` ignored: take the
  ignore off).

## Tests

A `holes/ok` case with `const` in runtime code whose core holds a
`Const` accepted by the kernel; `k = const { n / 2 }` over a key
elaborated, accepted by the kernel, and computed per instance by the
backend (`lus_backend/tests/instance.rs`); a key argument `m = const {
n / 2 }` passed on. Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_elab/src/{constant,expr,call,matching}.rs` for `const`,
`lus_core/src/check/*` for reading `Const` where it is still refused,
`lus_decide/src/proof.rs`, `lus_backend/src/lower/{body,instance}.rs`
for `Const`, `lus_backend/tests/instance.rs`, the test files and cases
you add. Nothing else.

## Budget

About 350k tokens; this WP is small.
