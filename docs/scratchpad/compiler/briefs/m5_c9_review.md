# Review of WP M5.C9: what the differential test found in the checker

You are the reviewer of one work package of the Luminus compiler. You did not
write it and you have no contact with whoever did. You work in a git
worktree. FIRST: run `git reset --hard worktree-agent-a444d2b64833b6100` in
your worktree; that branch is a state of the branch `compiler` plus the one
commit under review, `813e9e8`. The diff to read is `git show 813e9e8`. Then
`cd compiler && cargo build`.

You write no file in the repository. Probes go in your scratchpad or `/tmp`.
You edit nothing; you report.

## Rules of the code you check against

- `CLAUDE.md` and `docs/scratchpad/compiler/README.md` section 2 (the ten
  rules): rule 5, rule 6, rule 7.
- `docs/lang.md` 2.3 (application; a function of no parameter and its
  call), 2.11 (literals; `Nat` in binary), 3.1 (`add`, `sub`, `half` on
  closed values), 1.2 (the marks of loop states: "the smallest mark that
  works"; a state is "counted like a binding": exactly one use on every
  path gives `1`, anything else gives `*`; for an owned value not used
  once on every path the error names the path), 2.14, section 8
  (LUS9002); `docs/rationale.md` 1.2, 2.11; `docs/compiler.md` 3 ("`Nat`
  in binary").
- `docs/scratchpad/compiler/briefs/m5_c9.md`, what the package was asked
  for, and `m5.md` C9 ("Differential").
- The code is trusted code (`lus_core`): the evaluator and the usage pass.
  A wrong acceptance here is a miscompile or an unsound program.

## What the implementer reports, as claims for you to verify

1. `apply_at` on an empty argument list is now a real call: a glued global
   runs its body, a stuck head keeps its `()`, a meta keeps it; the one
   exception is a local function (`Fix`) of no binder, which "is already
   called where it is written" (2.14), so one more `()` adds nothing
   (`is_call_already`). `lus dump core` of `answer() == 7` shows the call.
2. `closed_number` reads a `Nat` value as a number seeing through a solved
   meta, a local definition, a glued constant (`pow2_64`), `succ` layers
   and a builtin call (`add`, `sub`, `half`, `nat`) on numbers, and runs
   no other call; `ctor_value` of `succ` and the arguments of the builtins
   go through it (`number_of`). `first: u64 = 1000000; second = first + 1;
   first + second;` checks as fast as with `2`. The implementer names a
   cost: `succ(f(2))` with `f` a user function that returns a number stays
   `succ` of a call; conversion still equates it, but a huge number from a
   user function would be counted in unary.
3. The motive printed inside `sub_succ` in the snapshots of `dump core`
   changed from `Eq(Nat, sub(cap, len), 1)` to `Eq(Nat, 0, 1)` in the
   innermost branch and to `succ(sub(cap, 1))` in the middle one (the
   files `tests/elab/dump/prelude.core`, `ladder/step5..step8`). The
   implementer did not find why the old run printed the other form.
   Decide whether both are the same value under the branch's refinement
   (`len := zero`, `cap := zero`) and whether the new print is a quote of
   the value or a change of the value.
4. Loop states (`usage.rs`): while marks are raised the branches are
   combined by the greater count, so a state used once on the exit path
   and not on the way around was raised to `1` and then refused by the
   final branch-by-branch check. Now, when a state at `1` fails that
   check (`misfit`), the definition is counted once more with that state
   at `*` (`Tried::relaxed`); `*` is kept only when that count adds no
   error and the state's own error is the only one that goes, else the
   state stays `1` (`Tried::kept`) and the path error is reported. The
   loop runs at most `2 * states` iterations past the first. `total` of
   the brief's program comes out `* total`; an owned state dropped on one
   path stays `1` with the path error.
5. The three `#[ignore]` of `tests/differential.rs` are removed and pass;
   `a_loop_with_no_state_lowers` there stays ignored (it is the backend's,
   and the lowering of a loop with no state landed on `compiler` since:
   check whether it passes now, and say so).
6. `lus check --root std std examples` reports nothing in about 0.08 s.

## What to verify, and how

- **Claim 1.** Build programs: `three = function () -> Nat { 3; }` with
  `same: Eq(Nat, three(), 3) = refl;`; a `loop forever() -> u64 unbounded
  { forever(); }` (no state) still checks and lowers; a function of no
  parameter passed as a value and called through a variable; `f()` where
  `f` is an `axiom` of type `function () -> Nat` stays stuck and is not
  convertible to `f`; conversion of `g()` against `g()` and against the
  unfolded body. Look for a place where a `Pi` of empty telescope and its
  call are still confused (`conv.rs`, `zonk.rs`, `quote.rs`, the
  elaborator's `call.rs`), and for a `Lam` of no binder that
  `check/typing.rs::lam_type` says never occurs.
- **Claim 2.** Time `lus check` on the million program and on a variant
  with `first: u64 = 1000000000000`; check that `add(2000, x)` with `x`
  open no longer unfolds; probe what `closed_number` does with `succ` of a
  `match` value, of a variable, of a local `Fix` call; look for a way it
  returns a wrong number (a `succ` whose argument is a `Nat` literal
  through a solved meta that is itself `succ`), and for a place where the
  old behaviour (forcing the argument of `succ` fully) was needed: the
  differential test with several seeds (`LUS_SEED`, `LUS_COUNT=3000`),
  `tests/holes/`, the library. Try `LUS_COUNT=5000` with three seeds and
  report any disagreement.
- **Claim 3.** Reproduce the old print on the parent commit
  (`git show 813e9e8^:compiler/tests/elab/dump/prelude.core`), explain
  the difference from the code, and say whether anything a user sees
  (an error message that prints a type) changed for the worse.
- **Claim 4.** Read `lang.md` 1.2 and say whether "try `*`, keep it when
  it adds no error" is the rule it states or a heuristic beside it; build
  programs: a state of data read on the exit path only (checks, `*`); an
  owned state (a `Vec`) dropped on one path (refused, the error names the
  path); a state used twice on one path (refused, `*` does not help since
  the owned value inside... say what happens for data: `*` is right and it
  checks); a loop with two such states (both `*`); a state whose `*`
  makes another state's error appear; a loop nested in a loop with a
  misfit in each. Check that the count is deterministic (the same output
  twice, `--format json`) and that `2 * states` bounds it. Look for a
  program where the trial keeps `*` wrongly: `*` should never be kept
  for a state whose first value is an owned `1` variable of the enclosing
  scope (1.2: an owned name inside a `*` binding fails).
- **Rule 7.** `git show 813e9e8 | grep -n -i "milestone\|package\|wave\|round\|review\|orchestrator\|agent\|scratchpad\|compiler\.md"` on added lines.
- **Rule 5.** Every `unwrap`, `expect`, `[i]` and `panic!` in the diff, and
  whether user input reaches it.

## Report

For each claim: verified, or what you found (the program, the output, the
line). Then: every rule of `lang.md` the code reads otherwise than it is
written; every place the diff is wrong or incomplete, with a program that
shows it; what you could not verify and why; the seeds and counts you ran
the differential test with. No praise, no summary of the diff: findings.
