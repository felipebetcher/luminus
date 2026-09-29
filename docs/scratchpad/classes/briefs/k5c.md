# K5c: the kernel's `match` on a value whose type a branch refined

The checker accepts a program the kernel refuses with LUS7001 "this term
is malformed": a `match` on a value whose type an enclosing branch
refined. It was found while testing a design and no program was kept.
Your WP finds the smallest program that shows it, finds which side is
wrong against `lang.md`, and fixes that side.

Read `lang.md` 2.6 (the hypotheses of a branch, a stuck index, the
refinement of a name and of a path), `c2.md` E3a, E3b and K5, the rows
"review of E3b" of `plan.md` 3.1, the rows E3a, E3b and K5b of `plan.md`
section 7 (E3a: "a name or a path is refined in the expected type only;
the kernel defines a `Var` scrutinee only: refining the other context
entries for a path needs a kernel change or a convoy term, owed"), and
`reviews/e3b-k5.md`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Up to three agents share this machine (4 cores, 15 GB). Run every
   cargo command, `check.sh` included, with `export CARGO_BUILD_JOBS=2`
   in the same shell command.

## What to do

1. Find the program. These shapes were tried and pass both checkers
   today, so it is none of them: a `match n` then a `match v` with `v:
   Vect(n)` in the `.Succ` branch; a `match v` then a `match w` with `v,
   w: Vect(n)`; a `match v` then a second `match v` in a branch; a
   `match` on `tail` in a branch of `match v` with `v: Vect(.Succ(.Succ(n)))`.
   Try: the refined value reached through a binding made in the branch,
   through a tuple or a record field, through `as`, a `match` whose
   scrutinee is a call or a path, a stuck index with its hypothesis, a
   refinement by a `.Refl` branch of `Eq`, a `match` inside a loop or a
   lambda in the branch, `Le` and `Lt` from the prelude, a `match` in
   the tail of a block against a match in a statement. Run each with
   `lus check --root case=DIR --root std=../std DIR/main.lus` (the
   kernel runs on a run with no other error; `--timings` shows it).
2. Decide which side is wrong. If `lang.md` accepts the program, the
   kernel is wrong: fix `lus_kernel/src/matching.rs` (and what it
   calls). If `lang.md` refuses it, the checker is wrong: stop and
   report the rule and the program; do not fix the elaborator. If
   `lang.md` does not say, stop and report (rule 3).
3. If after a real search no program shows it, report the programs you
   tried and stop; add the ones that exercise new shapes as `holes/ok`
   cases that pass both checkers.

## Tests

The program as a `holes/ok` case (or a `check/fail` one if the checker
is wrong and you stop), and the kernel term that failed as a unit test
in `lus_kernel/tests/matching.rs`. Acceptance: `compiler/check.sh`
passes, and `cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (20 LUS9001, 2 LUS2011,
1 LUS2013, 1 LUS2024; paste both).

## Owns

`lus_kernel/src/matching.rs`, and `lus_kernel/src/{typing,conv}.rs` only
where the fix needs it, `lus_kernel/tests/matching.rs`,
`compiler/tests/holes/ok/**` for the cases you add. Nothing else. Other
agents work now on `lus_kernel/src/ending.rs` and on removing the old
permission terms from every crate, the kernel included: keep your edits
to the lines the fix needs.

## Budget

About 350k tokens.
