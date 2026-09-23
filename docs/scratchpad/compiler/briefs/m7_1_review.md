# Review of WP M7.1: the spine of the kernel

You are the reviewer of one work package of the Luminus compiler. You did not
write it and you have no contact with whoever did. You work in a git
worktree. FIRST: run `git reset --hard refs/heads/compiler` in your
worktree; the commit under review is `22100c4`, and the diff to read is
`git show 22100c4`. Then `cd compiler && cargo build --release`.

You write no file in the repository. Probes go in your scratchpad. You
edit nothing; you report.

## Why this review matters

The kernel is a second checker over the core that must share nothing
with `lus_core` and agree with `lang.md`. Its implementer was forbidden
to read `lus_core`'s evaluator, conversion and passes. You are the
reverse: read `lus_core/src/{eval,conv,value,quote}.rs` and
`check/typing.rs` first, then the kernel, and find every place where
the two disagree on a rule, and every place where the kernel agrees
with `lus_core` but not with `lang.md`. A kernel that accepts a term the
language refuses is worth nothing; one that refuses a term the language
accepts will be found by the corpus, but only where the corpus goes.

## What to read

- `CLAUDE.md`, `docs/scratchpad/compiler/README.md` section 2 (rules 5,
  6, 7), `docs/scratchpad/compiler/m7.md` whole (sections 2 and 3 are
  the rules; the paragraph "As built by M7.1" says what the
  implementer chose and what the orchestrator decided on its questions,
  including: no eta for tuples, which was built and must go).
- `docs/lang.md` 1 whole, 2.3, 2.4, 2.5, 2.6, 2.10, 2.11, 2.12, 2.13,
  2.14, 3.
- `lus_core/src/{eval,conv,value,quote,nat}.rs`, `check/typing.rs`,
  `check/memory.rs` (the rules as `lus_core` has them).
- The diff: `lus_kernel/src/{value,eval,conv,typing}.rs`,
  `lus_kernel/tests/spine.rs`.

## What to verify, and how

1. **Every rule of section 2.** For each literal rule, each reduction,
   and each conversion rule, write a term with `lus_core::testing` in a
   throwaway test (in your worktree, not committed) or a `.lus` program
   run through `lus check` with the kernel wired for one run, and show
   the kernel and `lus_core` agree, or where they do not.
2. **Every row of the table of section 3** that is M7.1's (all but
   `Match`, `Decided`, `Join`). For each, a term the row accepts and one
   it refuses, with the `Why` and the origin.
3. **Substitution and capture.** `Closure::Value` opens binders at
   levels from `1 << 31`; find a term where a variable of the context
   and an opened binder could be confused, or show why none exists.
   Look at `eval::substitute` for a closure whose environment holds a
   value that mentions such a level.
4. **The cache.** Keyed by term and environment address, the
   environment kept with the entry; show whether an entry can be hit
   with an environment that differs (same address, different content)
   and whether the clear at the start and end of each global is enough.
5. **Limits.** A term that needs more than one million unfoldings in
   one `whnf` is `Limit`; a term nested past ten thousand is `Limit`;
   nothing panics (rule 5) on a malformed store: build one with an id
   out of range, a telescope of the wrong length, a `match` with no
   branch.
6. **Conversion of two `Fix`es** and of two `match`es by what they hold:
   show a pair that must be equal and one that must not.
7. **Tuple eta** is built and `lang.md` 2.10 says it does not exist: show
   a term the kernel accepts because of it that the elaborator refuses.
8. **Levels.** `check` records `<=` and `conv` records equality: find a
   program where that orientation lets a cycle through pass, or show
   why it cannot.
9. **Rule 7** (`grep -rn` for the forbidden words in the diff), rule 5
   (`unwrap`, `expect`, indexing, `panic!` on a user path), rule 6 (no
   hash iteration reaching output).
10. **The corpus.** Wire the kernel's `check_global` into
    `lus_kernel::check` for one throwaway run and run `lus check` over
    `std`, `examples`, `tests/build/**`, `tests/holes/ok/**`,
    `tests/elab/ladder/*.lus`; report any refusal and the `kernel` lap.

## Report

Findings first, each with the term or program, the kernel's answer,
`lus_core`'s answer and `lang.md`'s rule, in that order. Then the
claims verified and how. Then what you could not verify. Say which
files you read. No fix, no patch: the round is someone else's.
