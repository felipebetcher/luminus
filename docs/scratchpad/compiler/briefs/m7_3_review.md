# Review of WP M7.3: match, evidence and join in the kernel

You are the reviewer of one work package of the Luminus compiler. You did not
write it and you have no contact with whoever did. You work in a git
worktree. FIRST: run `git reset --hard refs/heads/compiler` in your
worktree; the commit under review is `3572757`, and the diff to read is
`git show 22100c4`. Then `cd compiler && cargo build --release`.

You write no file in the repository. Probes go in your scratchpad. You
edit nothing; you report.


## Why this review matters

The kernel re-checks every certificate, every `match` and every `Join`
of the core with code that shares nothing with `lus_core`, and its
implementer was forbidden to read `lus_core`'s unifier, translation,
certificate checker and size judgment. You are the reverse: read those
first, then the kernel, and find every place where the two disagree on
a rule, and every place where the kernel agrees with `lus_core` but not
with `lang.md`. A certificate the kernel accepts on a problem it
translated differently from the elaborator proves nothing.

## What to read

- `CLAUDE.md`, `docs/scratchpad/compiler/README.md` section 2 (rules 5,
  6, 7), `docs/scratchpad/compiler/m7.md` whole (section 4 is the rule;
  in section 8 the paragraphs "As built by M7.3" and "As built by
  M7.4", and the list under M7.6 of what the corpus refuses on purpose).
- `docs/lang.md` 2.6, 2.10, 3 whole, 2.8 (`Lex`); `docs/scratchpad/
  compiler/m4.md` sections 1, 3, 4, 7, 9.
- `lus_core/src/index_unify.rs`, `lus_core/src/arith/{translate,
  certificate,problem,linear}.rs`, `lus_core/src/check/{nosize,memory}.rs`,
  `lus_elab/src/holes.rs` (how a certificate is built and stored, what
  the hypotheses are and in what order), `lus_elab/src/matching.rs`
  (which constructors the elaborator keeps).
- The diff: `lus_kernel/src/{matching,arith,size}.rs`, the changes of
  `typing.rs`, `lus_kernel/tests/{matching,evidence,size}.rs`.

## What to verify, and how

1. **The numbering.** `m7.md` 4 states the order of facts and unknowns
   as M7.3 read it off the corpus. Confirm each clause against
   `translate.rs`, and find a goal or hypothesis shape where the two
   number differently (a `half` inside a `sub`, two `nat` atoms met in
   the other order, an `Eq` hypothesis, a `Not(Le)`): build the program,
   store its certificate through the elaborator, and run the kernel's
   checker on it with `check` wired for a throwaway run.
2. **The translation of each head**: the same term through both
   translations gives the same linear form (up to the numbering); the
   truncated `sub` gives the same two guarded cases; `Not` in both
   spellings; a hole with a function type to a goal form.
3. **The certificate checker**: for every step of `m4.md` 4, a
   certificate `lus_core`'s checker accepts that the kernel refuses or
   the reverse; a certificate whose `End` does not close a branch;
   `Divide` with a coefficient that does not divide.
4. **Which constructors fit**: for each rule of `lang.md` 2.6 by name, a
   `match` the elaborator keeps a branch for that the kernel's `fits`
   says `NoFit` (a false `Coverage`), and the reverse (a missing branch
   the kernel would let through); the catch-all; a `Nat` scrutinee; a
   tuple match; indices that are `succ` chains of a literal.
5. **Refinement**: a branch that reads a local defined by the
   unification (`acc_below`, `sub_succ` of the prelude) types; a local
   defined in an earlier branch and mentioned later; the `let`-bound
   scrutinee of 2.6.
6. **Evidence at the site**: an `App(Decided, args)` under refinements
   (the eight programs M7.3 named) checks; the same hole moved to a site
   without the refinement is refused; a bare `Decided` with a `Pi` goal.
7. **`NoSize`**: the five rules of 3.3 against `nosize.rs` on the types
   of `std` (every `NoSize` hole of the corpus) and on a type that
   mentions itself under a former; `known` in both shapes.
8. **`Join`**: the state of the type against `memory.rs`'s `whole_of` on
   the joins of `std/rc.lus` and `std/vec.lus`; a mixture; an erased
   field listed.
9. Rules 7, 5, 6 as for the spine's review; the explicit stack of the
   certificate checker never recurses on the certificate's depth.
10. **The corpus** with `check` wired for one throwaway run: only the
    refusals `m7.md` lists under M7.6, and the `kernel` lap.

## Report

Findings first, each with the term or program, the kernel's answer,
`lus_core`'s answer and `lang.md`'s rule, in that order. Then the
claims verified and how. Then what you could not verify. Say which
files you read. No fix, no patch: the round is someone else's.
