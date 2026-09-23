# WP M7.T: the terms the kernel refuses, one for each reason

You are the implementer of one work package of the Luminus compiler. You work
in a git worktree. FIRST: run `git reset --hard refs/heads/compiler` in your
worktree (worktrees are cut from `main`, which has no `compiler/`; a bare
`compiler` is ambiguous there, since the branch and the directory share the
name). Then `cd compiler && cargo build`.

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
`test(compiler): a core term the kernel must refuse, for each of its
reasons`. The message follows rule 7. Do not add any attribution line.)

## Do not read

You write the terms the kernel must refuse, from the rules alone, so
that the kernel's implementers and you can disagree, and the
disagreement is worth finding. Do not open `lus_kernel/src/**` beyond
`lib.rs` (for `check`, `Refusal`, `Why`) and do not open
`lus_core/src/check/**`, `eval.rs`, `conv.rs`, `index_unify.rs` or
`arith/**`. You may read `lus_core/src/{term,store,signature,ids,error,
testing}.rs`. Say in the report that you did not open the others.

## The crate as it is

M7.0 built the crate: `m7.md` section 8 has a paragraph "As built by
M7.0" that says where the crate's spellings differ from sections 2 to 6
(every function returns `Result<_, Refusal>`; `Telescope {env, id}`;
the level graph's `less` and `at_most`; twenty `Why` variants). The
crate is what you build against; where this brief or `m7.md` spells a
signature otherwise, the crate wins, and a change you need is reported.

## What to read first

- `CLAUDE.md`; `docs/lang.md` 1 whole, 2.4, 2.5, 2.6, 2.8, 2.10, 2.13,
  2.14, 3.1, 3.3.
- `docs/scratchpad/compiler/m7.md` whole: sections 3 to 6 are the rules
  and section 7 says what you write; `m3.md` and `m4.md` for the tables
  those sections cite.
- Code: `lus_kernel/src/lib.rs` (`check`, `Refusal`, `Why`);
  `lus_core/src/testing.rs` (the builder: `define`, `axiom`,
  `declare_type`, `declare_ctor`, `pi`, `lam`, `app`, `match_on`,
  `match_full`, `fix`, `fix_of_kind`, `decided`, `tuple_ty_named`,
  `let_in`, `take_cx`); `lus_core/tests/typing.rs` and `usage.rs` for
  how those tests build terms (read them for the builder's use only).
  `CheckInfo` in `lus_core/src/check/mod.rs` (its fields only: you fill
  `let_marks`, `loop_marks`, `erased`, `may_not_end`, `positive_params`
  by hand for each term).

## What you build

`lus_kernel/tests/refuse/` with one file per section of `m7.md` 3 to 6
(`typing.rs`, `matching.rs`, `levels.rs`, `positivity.rs`, `ending.rs`,
`marks.rs`) and a `main.rs` (or `mod.rs`) that `check`s each: every test
builds one program with `lus_core::testing` that breaks exactly one rule,
fills a `CheckInfo` by hand, calls `lus_kernel::check` on it, and asserts
`Err` with the expected `Why` variant and the origin of the term that
breaks the rule. Next to each refusal, one test that builds the same
program with the rule kept and asserts `Ok(())`, so that the refusal is
known to come from the one difference.

The least, one pair per row:

- typing: each row of the table of section 3 (a wrong argument type; a
  wrong count; a `Meta`; a `Def` with no body used; a projection past
  the end; a tuple with a field of the wrong type; a `Let` whose value
  has not its type; a `Lam` whose body has not its result; a `Fix` of
  kind `Loop` whose body has not its result; a `Proj` of a field in
  memory that has no path; a global whose type is not a type).
- matching: a missing branch for a constructor that fits; a branch for
  one that does not (`zero` against `succ(n)`); two branches for one
  constructor; a branch body that has not the motive at the
  constructor; a `Decided` with no evidence; a certificate of another
  goal; a `Lex` case with the wrong owed goal; a `NoSize` goal on a type
  with a size; a `Join` whose `cells` list an erased field, and one that
  misses a field with a size.
- levels: `Type: Type` (a definition whose type is `Sort(l)` and whose
  body is `Sort(l)`), and the cycle through two definitions.
- positivity: as M7.2's list (a negative field; a parameter marked
  positive used in a domain).
- ending: as M7.2's list (a call on the parameter itself; a self name
  as a value; a loop name not in tail position; a missing `Decided` on
  a `decreases` call; each of the three wrong entries of the table).
- marks: a `1` binder used twice on one path; used on one branch and
  not on the other; a `0` binder used at runtime; a `let_marks` entry
  `1` for a binding used twice; a loop state at `1` passed twice; a
  runtime `match` on an erased value of a type with two constructors
  with fields; a mention of an erased global (`erased[id]` true) in a
  runtime position; an erased global with a `1` parameter; a runtime
  use of an axiom that runtime code may not call (2.2); and, kept: a
  `1` binder excused on a path that ends in a `match` with no branch.

Until the kernel is built every test fails with `Why::NotBuilt`, so each
test is `#[ignore = "..."]` with the reason in terms of the code (which
part of the kernel is not built), and the report lists them; the one
that is not ignored is `check` on the empty program. The integration
package removes the ignores.

## Files you own

`compiler/crates/lus_kernel/tests/refuse/**` and the `[[test]]` entry of
`lus_kernel/Cargo.toml` if the layout needs one. Nothing else.

## Acceptance (the orchestrator runs these)

- `compiler/check.sh` passes (the ignored tests are listed by `cargo
  test -p lus_kernel -- --ignored` and each names a reason).
- Every pair reads as one rule broken and the same program with it kept.

## Report

What you wrote, as the list of pairs with the `Why` of each; every place
`m7.md` or `lang.md` left room and what you chose, and every rule you
could not build a term for and why; the files you did not open; the last
lines of `compiler/check.sh`; the commit hash; the path of your worktree
and the name of its branch.
