# WP M7.1R: the round of the review of the spine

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
`fix(compiler): the kernel computes closed numbers in binary, compares calls
without unfolding first, counts every step, and has no eta for tuples`. The
message follows rule 7. Do not add any attribution line.)

## Do not read

As for the spine's implementer: do not open `lus_core/src/{eval,conv,
quote,zonk,index_unify,nat,value}.rs`, `lus_core/src/check/**` or
`lus_core/src/arith/**`. You may read `term.rs`, `store.rs`,
`signature.rs`, `ids.rs`, `error.rs` and `testing.rs` of `lus_core/src/`.
Say in the report that you did not open the others.

## What to read first

- `CLAUDE.md`; `docs/lang.md` 2.3 (a constructor's parameters are never
  written; a function of no parameter is called with `()`), 2.10 (no
  rule makes a value equal to its projections), 2.11 (on closed values
  `add`, `sub` and `half` compute in binary), 2.12, 2.14.
- `docs/scratchpad/compiler/m7.md` sections 1, 2, 3, and in section 8
  the paragraphs "As built by M7.1" and "What the review of M7.1 found",
  which is the list you build.
- Code: `lus_kernel/src/{value,eval,conv,typing}.rs` whole,
  `lus_kernel/tests/spine.rs`. M7.3 is editing `matching.rs`, `arith.rs`,
  `size.rs` and the lines of `typing.rs` that call them, and M7.4
  `marks.rs`, at the same time: touch `typing.rs` only where this brief
  says, and nothing of theirs.

## What you build

1. **No eta for tuples** (`lang.md` 2.10): remove `tuple_eta` and its
   use from `conv.rs`; a tuple against a non-tuple in `whnf` is not
   equal. Keep eta for functions.
2. **Closed numbers in binary** (2.11): a call of `add`, `sub`, `half`
   or `nat` computes when each argument reads as a closed number, where
   a closed number is a `Nat` literal, `zero`, `succ` of a closed
   number, a transparent global of no parameter whose `whnf` is a
   closed number, or a call of one of these builtins on closed numbers,
   read by a walk in `eval.rs` that peels and computes and never
   unfolds `add`, `sub` or `half` through their bodies. An argument
   that is not closed leaves the call to unfold as today.
   `add(3000000, succ(five))` with `five: Nat = 5` converts with
   `3000006` at once; `half(succ(pow2_64))` against `2^63`; `add(x, 1)`
   with `x` open still unfolds.
3. **Calls compared without unfolding first, and a limit that fires**:
   in `conv.rs`, when two values are calls of the same global or the
   same `Fix`, the arguments are compared in a mode that unfolds nothing
   (a difference between two heads that could unfold is "unknown", not
   "different"); only when that says unknown or different are both
   sides unfolded and compared again. The mode is a flag of the
   comparison, not a cache. And the step counter of the kernel counts
   every reduction (an unfolding of a global or a `Fix`, a beta step, a
   `match` taken, a projection, a literal rule) and every comparison
   step of `conv`, against the one limit of one million per outermost
   `whnf` or `conv` of a global; past it, `Why::Limit`. The pair
   `k2(s^20(0), 5)` against `k2(s^20(1), 5)`, with `s(x) = succ(x)` and
   `k2(x, y) = y`, converts in well under a second (it took 22 seconds),
   and `s^22(0)` against `s^22(1)` answers false in the same time.
4. **A constructor's parameters are implicit** in `ctor_type` (2.3), as
   the type former's binders are erased and the constructor's copies of
   them are erased and implicit.
5. **Small ones**: `let_type` refuses a `Let` with no `let_marks` entry
   with `Why::Malformed` (never `*`); the placeholder counter of
   `Closure::Value` refuses with `Why::Limit` instead of saturating.

## Tests, the least

In `lus_kernel/tests/spine.rs`: the tuple pair `(p.0, p.1)` against `p`
is not equal, and the function eta pair still is; the three literal
cases of item 2 and the open one; the two pairs of item 3 with a time
bound of one second each (and the false one answers false); a term
past one million steps is `Limit` (build it with a `Fix` that unfolds
forever under `conv`, or with `twice` applied enough times: `twice(g)(x)
= g(g(x))` twenty-one times over `succ` is more than a million beta
steps); `Ctor(pair)`'s type has implicit parameters; a `Let` with no
mark entry is `Malformed`. Every existing test kept, and the corpus
(wire `check_global` into `check` for a throwaway run as the reviewer
did: `lus check --root std --root examples` over `std`, `examples`,
`tests/build/**/main.lus`, `tests/holes/ok/**`, `tests/elab/ladder/*.lus`)
refuses nothing; say the `kernel` lap on `std examples`.

## Files you own

`compiler/crates/lus_kernel/src/{value,eval,conv}.rs`, the functions
`let_type` and `ctor_type` of `typing.rs` (only those), and
`compiler/crates/lus_kernel/tests/spine.rs`. Nothing else.

## Acceptance (the orchestrator runs these)

- `compiler/check.sh` passes; the three probe programs of the review
  (`eta`, `lit`, `expo`) through a throwaway wiring: `lit` is not
  refused, `expo` runs under a second, `eta` is refused by the
  elaborator as before.

## Report

What you built; how a closed number is read and where the walk stops;
the two modes of `conv` and where the counter is read; every place the
texts left room and what you chose; the files you did not open; the
last lines of `compiler/check.sh`; the commit hash; the path of your
worktree and the name of its branch.
