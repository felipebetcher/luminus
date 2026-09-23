# WP M7.3R: the round of the review of match, evidence and join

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
`fix(compiler): the kernel stops at the first open index equation, reads
the hypotheses of a function-typed hole at their depth, bounds every nat
atom, and numbers the arguments of half and sub first`. The message
follows rule 7. Do not add any attribution line.)

## Do not read

As for the implementer of M7.3: do not open `lus_core/src/index_unify.rs`,
`lus_core/src/arith/**` (beyond the type definitions of `certificate.rs`,
`problem.rs`, `linear.rs`), `lus_core/src/check/**`, `lus_core/src/{eval,
conv,value}.rs`, `lus_decide/**`, `lus_elab/**`. You may read
`lus_core/src/{term,store,signature,ids,error,testing}.rs`. Say in the
report that you did not open the others.

## What to read first

- `CLAUDE.md`; `docs/lang.md` 2.6 (the equations left to right; a
  catch-all nobody reaches is an error), 3 (a hole of function type is
  decided under its parameters; the hypotheses), 3.1 ("`Lt(nat(x),
  pow2_64)` for every atom `nat(x)`"), 3.3 (rule 1: a type declared
  with `axiom`).
- `docs/scratchpad/compiler/m7.md` section 4 whole (it now states each
  rule you build: the numbering with "arguments read before the
  reuse" and the bound "on every atom whose normal form is `nat(..)`
  and on a merge", the depth of the hypotheses under a function-typed
  goal, "stop at the first open equation", the catch-all, rule 1 of
  3.3), and in section 8 "As built by M7.3", "What the review of M7.3
  found" (the six findings, F1 to F6, and the two extra ones), and "As
  built by M7.5" (the kernel is wired now: `lus_kernel::check` runs
  every section, and `lus check` reports `LUS7001`).
- Code: `lus_kernel/src/{matching,arith,size}.rs`, `typing.rs` where it
  types the hypotheses of a hole, `lus_kernel/tests/{matching,evidence,
  size}.rs`, `tests/refuse/**`, `lus_cli/tests/kernel.rs` (the corpus
  test and its list of expected refusals: do not touch the list).

## What you build

1. **F1**: `size::judge_type` treats as "a type declared with `axiom`"
   only an axiom global applied to arguments (a spine of `App` or
   empty); a value stuck on a `match` (an `Elim::Match` in the spine)
   is unknown and counts as a size. Test: `match flag { zero => u64,
   succ(_) => u64 }` with `flag` an axiom has a size.
2. **F2**: `matching::unify` stops at the first open equation and
   answers "may unify"; a clash after it is not read. Test: `U(i, j)`
   with `d1(0 a): U(f(a), zero)`, `d2(0 c): U(succ(c), 1)`, `f` an
   axiom: the two may unify, so `U` has a size and a `match` on it
   keeps both branches.
3. **F4**: the hypothesis terms of a hole stand under the site's locals
   only; when the goal under the locals is a function type and the hole
   is decided under its parameters, weaken each hypothesis term past
   the parameters (shift its free indices by their count) before typing
   it. Test: `use_it(a, b, h: Le(a, b))` with a hole of type `function
   (c: Nat) -> Le(a, add(a, c))` checks; the same with nothing in scope
   still checks.
4. **F5**: the `nat` bound is attached to every atom whose normal form
   (`whnf`) is `nat(..)`, when the atom is created and again when a
   later `nat(x)` merges into an atom met under another spelling
   (`len_nat(x)` whose body is `nat(x)`). Tests: `Lt(len_nat(x),
   pow2_64)` checks; the atom met first as `len_nat(x)` then as `nat(x)`
   checks.
5. **F6**: a `half` or a `sub` reads its arguments (numbering the
   unknowns they hold) before the search for an earlier one with
   convertible arguments. Tests: `need(m: half(add(a, b)), n:
   add(half(len2(a, b)), c), _)` and the same with `sub` check with the
   certificates the elaborator stores (build them as `.lus` programs
   through `lus check`, which now runs the kernel).
6. **The catch-all**: a catch-all that no constructor reaches is
   `Why::Coverage`. Test: a `match` on `Bool` with both branches and a
   catch-all is refused; the refusing pair in `tests/refuse/matching.rs`.

The corpus test of `lus_cli/tests/kernel.rs` keeps passing with its
list as it is (the elaborator's bugs are M7.6's, not yours).

## Files you own

`compiler/crates/lus_kernel/src/{matching,arith,size}.rs`, the lines of
`typing.rs` that type a hole's hypotheses, `compiler/crates/lus_kernel/
tests/{matching,evidence,size}.rs`, `tests/refuse/matching.rs`,
`tests/refuse/fixture.rs` if a new axiom is needed. Nothing else.

## Acceptance (the orchestrator runs these)

- `compiler/check.sh` passes; the probe programs of the review under
  the orchestrator's scratchpad (`fnhole`, `fnhole2`, `num/p10`, `p11`,
  `p14`, `p16`) report nothing under `lus check`; a `.lus` program with
  an unreachable catch-all is refused (by the elaborator with LUS2003,
  or by the kernel if the elaborator lets it through; say which).

## Report

What you built, finding by finding; every signature you changed and
why; every place the texts left room and what you chose; the files you
did not open; the last lines of `compiler/check.sh`; the commit hash;
the path of your worktree and the name of its branch.
