# E5b: `const` and keys fixed in the elaborator

Your WP fixes what two reviews found in `const` and keys on the
elaborator's side (`c2.md` E5, commit `8fe90db`). The findings are
`docs/scratchpad/classes/reviews/e5.md` (all of them) and
`docs/scratchpad/classes/reviews/k7.md` findings 1, 2 and 8; the
decisions are the rows "review of K7" and "K7b" of `plan.md` 3.1. Read
them first, then `c2.md` E5, `const.md` K1 to K9, the rows E5 and B3 of
`plan.md` section 7, and `lang.md` 2.15 entire (as it reads now: a key's
argument is computed), 2.8 and 2.5 (a lambda may mention a key).

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.

## What to fix

- `reviews/e5.md` 1 (LUS2028 under a binding, both ways, and
  `a_catch_all_name_used_twice`'s `other = opt; id(x = other)`), 2 (the
  table of what never reduces, cleared and computed over the cycle as a
  fixed point), 3 (no depth cut on a key's closedness: iterate), 4 (a
  `const` stuck at a self binder is LUS2029), 7 (LUS2018 on an applied
  value form; `const x` on a parameter is LUS2029), 8 (LUS2029 names the
  head and its kind: a self call, a definition that failed, an
  anonymous loop by where it stands, a pattern name, a loop state), 9
  (the suggestion writes `const` on the value, never on a statement), 10
  (LUS2030 lists the instances in scope at the key's type), 11 (a test:
  `binary_search`'s non-memory part with `ord = ord.of_u64` elaborates).
- `reviews/k7.md` 8: `check_key` looks at the term as written (closed
  when it mentions no runtime variable, `lang.md` 2.15), not at its
  forced value; then 1: the argument is computed as `const` is, and a
  stuck one is LUS2029 at the call.
- `reviews/k7.md` 2: every `const e` and every key argument that is not
  a value form already is written into the core as `Term::Const(e, v)`
  (MC1a made the term): `e` as elaborated, `v` its value form. Keep it
  through zonking (quoting keeps only `v`: `plan.md` 3.1).
- The row B3 of section 7: `k = const { n / 2 }` with `n: const u64`
  gives LUS9003 "a core term that cannot be": a `const` over a key is
  stuck at the key in the generic body and computed per instance by the
  backend; find the cause and fix it.

## Tests

One `holes/ok` or `check/fail` case per finding (the reviews' programs:
`s1`, `s2`, `s3`, `o1`, the cycle with `ticks`, the 70-deep key, the
`const self(..)`, `const (a = 1, b = 2)`, `const x`, the invalid
suggestion, the wrong instances, the token spent through a key of class
`1`, `t = read(); scan(input = x, n = t)`, `pick(a = 8, b = x)`), each
failing before your fix; take `a_catch_all_name_used_twice`'s second
reason off by reporting it (rule 12). Acceptance: `compiler/check.sh`
passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_elab/src/{constant,expr,call}.rs` for `const` and keys,
`lus_core/src/check/closed.rs`, `lus_elab/tests/` files for `const`,
`compiler/tests/{holes,check}/**` for these cases, the snapshots that
change. Nothing else. Other agents work now on `lus_core/src/strict.rs`,
`lus_core/src/signature.rs`, `lus_elab/src/{matching,holes,loops,measure,measure_search,passes,top}.rs`
and the kernel: make no edit there; if you need one, report it.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15), in the order 1, 2, keys (k7 8 then 1), `Term::Const`, 4, 7,
8, 3, 9, 10, the LUS9003, 11.
