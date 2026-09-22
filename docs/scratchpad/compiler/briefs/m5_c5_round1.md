# WP M5.C5, round 1: what its review found

You are the implementer of one work package of the Luminus compiler. You work in a git worktree. FIRST: run
`git reset --hard refs/heads/compiler` in your worktree (worktrees are cut
from `main`, which has no `compiler/`; a bare `compiler` is ambiguous there,
since the branch and the directory share the name). Then
`cd compiler && cargo build`.

## The rules

1. Read `CLAUDE.md`, the milestone file, and the sections of `lang.md` that your
   WP names. Read the code that exists in `compiler/` before you add to it.
2. You own the paths your WP lists. Do not edit any other file. Never edit
   `lang.md`, `compiler.md`, `docs/`, `std/` or `examples/`.
3. When the milestone file and `lang.md` disagree, or something you need is not
   decided, stop and report the question. Do not guess and do not pick.
   A wrong guess costs more than a pause.
4. No new dependency. The milestone file lists every crate that may be used.
5. No `unsafe`. No `unwrap`, `expect`, indexing that can panic, or `panic!` on
   a path that user input can reach. A malformed source file gives
   diagnostics, never a crash.
6. No hash map iteration may reach any output. Use a `Vec`, a `BTreeMap`, or
   sort before you print.
7. Every public item has a doc comment of one or two plain sentences. Code
   comments say why, not what. English, short sentences. Neither code, nor
   comments, nor tests, nor fixtures ever mention this plan: no file under
   `docs/scratchpad/`, no `compiler.md`, no milestone, package, wave, round,
   review, orchestrator or agent. Say why in terms of the language and the
   code, and cite `lang.md` by section when a rule of the language is the
   reason. Your brief cites the plan so that you can read it; the code you
   write does not.
8. Tests come with the code, in the same WP. The WP lists the least that must
   be tested; add what you need to be sure.
9. Before you report, run `compiler/check.sh` and paste its last lines. It must
   pass: format, clippy with warnings as errors, all tests.
10. Do not commit. Report: what you built, what you tested, anything the
    milestone file got wrong or left out, and every place you were unsure.

(Exception to rule 10, for this package only: when everything passes, run
`git add -A` and make ONE commit in your worktree with a Conventional Commits
message that names what changed in the language and the code, e.g.
`fix(compiler): a function value with captures may not be stored or returned,
a match on a path of an erased binder is erased, and a local function has
a cycle of its own`. The message follows rule 7. Do not add any attribution line.)

## What to read first

- `CLAUDE.md`; `docs/lang.md` 5 (a function type in a field or a result is
  a code address: LUS6007), 1.3 rule 5, 2.8, 2.14, section 8 (LUS6007,
  LUS9003); `docs/rationale.md` 5.
- `docs/scratchpad/compiler/m5.md` C6, its last paragraph ("Settled by the
  review of M5.C5": every decision of this round), C7 ("As built" of M5.C7:
  what the errors of the lowering owe), C9.
- Code: `lus_backend/src/lower/body.rs` (the walk: `ctor`, `tuple`,
  `plan_proj`, `scrutinee`, `closed_job`, `address_of`), `lower.rs`
  (`LowerError`), `lower/erase.rs` (`erased_binding`), `lower/instance.rs`
  (`CaptureKey`, the closure of a capture), `lower/types.rs` (`TypeKeys`),
  `lus_backend/tests/body.rs`, `lus_cli/src/lowering.rs` (how a
  `LowerError` becomes a diagnostic), `lus_cli/tests/build.rs`.

## What you build

1. **LUS6007.** `LowerError::CapturesStored { origin, captures: Vec<Origin>,
   place: Origin }` with `code() == 6007`, and the constant
   `FUNCTION_VALUE_WITH_CAPTURES_STORED = 6007` in `lus_diag/src/codes.rs`
   (title as `lang.md` section 8: "a function value with captures is
   stored or returned"), raised in the planning pass for a constructor
   field, a tuple field, a function result, a `match` join and a loop
   state of function type whose closure is not `Named`; `lus_cli/src/lowering.rs`
   prints it with the places. In the emission pass, the leaf count of each
   field is checked against what was planned for its type: a mismatch is
   `Internal`, never silent. Tests: the probe programs `lamfield`,
   `lamtuple2`, `lammatch` and `lamret` (a lambda with a capture in a
   record field, in a tuple field, as a `match` value, as a function
   result) under `compiler/tests/build/fail/` with `//~ ERROR LUS6007`
   markers and `.expected` files, run by a new harness in
   `lus_cli/tests/build.rs` (a `fail/` folder beside the cases that run,
   as `holes.rs` has); a named function and a lambda with no capture in a
   field still build (`a_lambda_with_no_capture_in_a_field`).
2. **A rule-5 scrutinee rooted at an erased binder.** `erase.rs::erased_binding`
   and `body.rs::scrutinee` treat as erased a scrutinee that is a `Var`
   followed by `Proj`s whose root is an erased binder, or that mentions an
   erased variable anywhere. Test: `pick = function (m: Nat, n: Nat, * x:
   u64, pr: Both(m, n)) -> u64 { match pr.same { refl => x } }` lowers, with
   `Both` a record of two proofs (write it in the test).
3. **A local `function` has a cycle of its own.** Every local recursive
   `function` (`Fix` with `FixKind::Function`) gets a fresh cycle number
   whether it is applied directly or bound as a value, and its address is
   a wrapper without a cycle, captures first, as `address_of` does for a
   global. Test: `f = function count(n: u64, fuel: Acc(..)) -> u64 { ..
   count(n - 1, below(_)) }` bound as a value and called ten million turns
   runs in the interpreter without a stack overflow and gives a `tailcall`
   in its `.rir`.
4. **A capture of a function-typed branch field** is `CaptureKey::Closure {
   key: Named }` (`instance.rs`): `step(h) = named; apply(function (y) {
   h(y) / 2; }, 40)` lowers and runs.
5. **The errors of the lowering print what section 8 asks** (C7's debt):
   `lower` returns, beside the program or the errors, what a diagnostic
   needs to print an instance and a type: give each `LowerError` printed
   texts at the point it is made (the instance as `name(type, ..)` through
   `TypeKeys::text`, a variable by its binder's name through `names`), so
   that `lus_cli/src/lowering.rs` prints LUS6002, LUS6004, LUS6005 and
   LUS6006 with names and never `type #3`, `?N` or a number for a
   variable. Tests in `lus_cli/tests/cli.rs` on a program for each of the
   four (a runtime `List` binder; `f(T)` calling `f(List(T))`; a `main` of
   type `function () -> u64`; two externs with one C name).
6. **One harness blesses the `.rir` snapshots**: `lus_cli/tests/build.rs`
   blesses and compares; `lus_backend/tests/body.rs` compares only (it
   reads the file and fails with a diff, never writes).

## Tests, the least

Named above; every existing test kept.

## Files you own

`compiler/crates/lus_backend/src/lower/body.rs`, `lower.rs`, `lower/erase.rs`,
`lower/instance.rs`, `lus_backend/tests/*`, `lus_diag/src/codes.rs` (only
LUS6007), `lus_cli/src/lowering.rs`, `lus_cli/tests/{build,cli}.rs`,
`compiler/tests/build/` (new cases and their snapshots). Nothing under
`std/`, `examples/`, `docs/`; nothing in `lower/{leaves,types,names,
externs}.rs` (stop and report if one lacks something, rule 3).

## Acceptance (the orchestrator runs these)

- `compiler/check.sh` passes.
- `lamfield` gives LUS6007 through `lus build`; every case of
  `compiler/tests/build/` still builds and runs to its `.expected`.
- `lus check --root std std examples` still reports nothing.

## Report

What you built; what you chose where the text left room; every place
`m5.md` or `lang.md` was wrong or incomplete; every place you were unsure;
the last lines of `compiler/check.sh`; the commit hash; the path of your
worktree and the name of its branch.
