# WP M4.12, round 1: what the review of the library package found

You are the implementer of one round of one work package of the Luminus
compiler. You work in a git worktree. FIRST: run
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
`fix(compiler): the closure falls back to the folded reading when computation
hits the depth limit, and an axiom that fails its size check keeps its
declared type`. The message follows rule 7. Do not add any attribution line.)

## What to read first

- `CLAUDE.md`; `docs/lang.md` 2.2 (the last sentences: an axiom written to
  run that handles a value with a size is LUS6001 and is then read as if it
  produced no code), 3.2, 3.3, section 8 (LUS3002, LUS4002, LUS6001,
  LUS9002); `docs/rationale.md` 2.2 and 3.3.
- `docs/scratchpad/compiler/m4.md` section 12, its last paragraph ("What
  M4.12 built, and what its review settled"): every decision of this round
  is there.
- Code: `compiler/crates/lus_decide/src/proof.rs` (`curry`, `computed`),
  `lus_elab/src/holes.rs` (`Run`, `Run::add`, how an equality hole and the
  closure facts are built and where `TooDeep` is caught),
  `lus_core/src/check/nosize.rs` (`covers`, `Matcher`, `equal`),
  `lus_core/src/conv.rs` (`unfolded`), `lus_core/src/level.rs`
  (`LevelGraph`: whether it can be cloned or checkpointed cheaply),
  `lus_core/src/check/erased.rs` (`check_group`, the `Axiom` arm,
  `handles_a_size`), the fixtures
  `compiler/tests/check/fail/an_axiom_with_a_size_used_at_runtime/` and
  `compiler/tests/holes/fail/an_axiom_whose_{parameter,result}_has_a_size/`,
  the tests `lus_core/tests/{nosize,erased}.rs` and the tests of
  `lus_decide`.

## What you build

1. **The closure and the depth limit.** `computed` propagates `TooDeep`
   (never catches it). A run of the closure reads with computation; when
   any value of the run (goal or hypothesis) ends in `TooDeep`, the whole
   run is read again with computation off, goal and hypotheses alike, and
   that second reading is the answer. The two readings never mix. Then
   this program is decided, as it was before computation existed:
   ```
   pub deep = function (other: List(Nat), big: Eq(List(Nat), other, replicate(16384, 0)))
       -> Eq(List(Nat), cons(1, other), cons(1, replicate(16384, 0))) {
       _;
   };
   ```
   A case under `compiler/tests/holes/ok/` with it. Unit tests in
   `lus_decide` for `computed`: a chain of calls read to its constructor;
   a call read as a plain variable (`append(nil, r)` as `r`); a call whose
   unfolding is a `match` on an open variable kept as written; the budget
   of 64 unfoldings; `TooDeep` propagated.
2. **The matcher and the level graph.** `nosize.rs::Matcher` compares
   subterms and repeated parameters against a throwaway copy of the level
   graph, so that a match that fails later leaves no level equality behind;
   only the final comparison of the instance with the type writes into the
   real graph. A test that a failed match leaves the graph as it was.
   Add the negative unit tests the review found missing: a different head,
   a lambda, a `Pi`, a meta in the goal (all fail), and a hypothesis of a
   later parameter list not counting for an earlier list. Add the comment
   in `covers` that says why the solutions need no type check (each comes
   from a well-typed target at the position of the parameter, and nothing
   downstream reads them).
3. **`Conversion::unfolded`.** When both sides unfold to the same meta,
   compare the forced sides directly, as before the change; otherwise as
   now. A unit test of `conv` for it if the test harness of `lus_core` can
   build a glued call whose unfolding is a meta; if it cannot, say so in
   the report.
4. **An axiom that fails its size check keeps its declared type**
   (`lang.md` 2.2, last sentences). In `check_group`, an axiom that reports
   LUS6001 is not set erased: only an axiom with no `1` or `*` mark that
   handles a value with a size is erased. Its callers are then checked
   against its type and report nothing about it. The fixture
   `an_axiom_with_a_size_used_at_runtime` changes: only LUS6001 at the
   declaration, no LUS4002 at the call; rewrite its header, its markers
   and its `.expected` (blessed and read). The two
   `an_axiom_whose_*_has_a_size` cases keep reporting LUS6001 alone.
   `std/` and `examples/` keep reporting nothing.

## Files you own

`compiler/crates/lus_decide/src/proof.rs`, `lus_decide/tests/*`,
`lus_elab/src/holes.rs`, `lus_core/src/check/nosize.rs`,
`lus_core/src/check/erased.rs`, `lus_core/src/conv.rs`,
`lus_core/src/level.rs` (only if a copy or a checkpoint of the graph needs
a method), `lus_core/tests/*`, every test file and fixture under
`compiler/crates/*/tests/` and `compiler/tests/`. Nothing under `std/`,
`examples/`, `docs/`.

## Acceptance (the orchestrator runs these)

- `compiler/check.sh` passes.
- `lus check --root std std examples` reports nothing, exit 0, under a
  second in release.
- The `deep` program above checks; `an_axiom_with_a_size_used_at_runtime`
  reports LUS6001 only.

## Report

What you built; what you chose where the text left room; every place
`lang.md` or `m4.md` section 12 was wrong or incomplete, with the
argument; every snapshot that moved and why; every place you were unsure;
the last lines of `compiler/check.sh`; the commit hash; the path of your
worktree and the name of its branch.
