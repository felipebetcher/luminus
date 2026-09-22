# Review of WP M4.10: equal types, the casts of `lang.md` 3.4

You are the reviewer of one work package of the Luminus compiler. You did not
write it and you have no contact with whoever did. You work in a git
worktree. FIRST: run `git reset --hard worktree-agent-ad895a0cabff91d38` in
your worktree; that branch is a state of the branch `compiler` plus the one
commit under review, `7614e2a`. The diff to read is `git show 7614e2a`.
Then `cd compiler && cargo build`.

You write no file in the repository. Probes go in your scratchpad or `/tmp`.
You edit nothing; you report.

## Rules of the code you check against

- `CLAUDE.md` and `docs/scratchpad/compiler/README.md` section 2 (the ten rules): rule
  5, rule 6, rule 7 (no plan vocabulary anywhere in code, comments, tests,
  fixtures, commit message).
- `lang.md` 3.4 in full; 2.3 (equations that wait: "An equation that waits
  to the end is 'cannot infer', not a mismatch"; the pinned step); 3.1, 3.2;
  section 10 rows LUS2001, LUS2002; section 0 (what is trusted).
- `docs/scratchpad/compiler/m4.md` section 10 with its two "Settled"/"Found" paragraphs
  (the mechanism as decided: `try_cast` in `expr::check`, a deferred cast
  drained by `call`, the failure reported as LUS2001 with the note; and the
  `curry` change to folded quoting).
- Code before the change: `lus_elab/src/unify.rs` (`Unifier`, postponed
  equations, `end_of_definition`, the pinned step), `ctx.rs`, `call.rs`
  (`match_arguments`), `expr.rs` (`check`), `lus_decide/src/proof.rs`
  (`curry`, `split`), `lus_core/src/check/typing.rs` (the pass that types
  every elaborated definition again: it is the safety net under the
  elaborator).

## What the implementer reports, as claims for you to verify

1. `equal_types::try_cast` returns `Cast::Made | Nothing | Stops(why)`; a
   `type`, an `axiom`/`extern` former and a stuck call of one are formers;
   tuple and function types give `Nothing`; the family is a `Lam` checked
   with `type_of` and with a substitution-and-convert test
   (`depends_later`); the hole is made with `Ctx::hole_asked_by`
   (`AskedBy::Cast`); the term is wrapped in `cast`.
2. `expr.rs::check_against` is the one helper every arm of `check` calls;
   `call.rs::drain_casts` runs at the end of `match_arguments` (calls,
   constructors, lambdas, tuple values).
3. **Beyond the pinned mechanism**: the library's mismatches at `vec.lus`
   248/295/338 are `Conv::Stuck`, so `ctx.unify` postpones them and the
   mismatch only surfaces later from a fixed-point pass, where nothing can
   be wrapped. So a cast is also put off on a postponed equation, and while
   put off the equation is *held* in the unifier: not retried, not
   reported, until the cast says whether it covers it. `Unifier` grew
   `mark`/`held`, `hold`, `release`, `forget`, `waits`. At the drain the cast
   wraps and forgets, or waits for an outer call, or releases. Every
   leftover is released at `end_of_definition`. Holding an equation past
   the pass that used to fail it let the pinned step decompose it later,
   which is why `vec.lus:295` checks now.
4. `curry` in `lus_decide/src/proof.rs` forces with `Unfolding::No` and
   quotes `Folded`; `split` takes a glued global call apart as a `Global`
   head; the three `Unfolded` quotes of a `cong` family became `Folded`;
   leaves still numbered by `convert` in `Full` mode.
5. `vec.lus` 295 and 338 are casts; 248 is not (the type of `perm` still
   holds unknowns left by `split`/`join` that only the pinned step at the
   end fixes). `hello.core` and `rc_main.core` are no longer empty.
   `mismatch_in_an_index.expected` gained the 3.4 note.
6. `usage.rs` counts `cast(.., value, ..)` as one use of `value`.

## What to look for, in this order

1. **Soundness of the held equation.** Read `unify.rs`'s new `hold`,
   `release`, `forget`, `waits` and how `end_of_definition` treats a held
   equation. Questions: (a) can a held equation be *forgotten* without a
   cast having been inserted whose hole states exactly that equation, or
   with a cast whose family covers a different position than the one the
   equation was about? Construct a program where the drain forgets an
   equation the cast does not cover. (b) When a held equation is released
   at `end_of_definition`, is it tried again and reported as LUS2001 or
   LUS2002 as before, never dropped? (c) Does holding change what the
   pinned step of `lang.md` 2.3 decides in a way that accepts a program 2.3
   refuses, or the reverse? The implementer says `vec.lus:295` passes
   "because the pinned step decomposes the equation afterwards": read the
   equation at 295, say what 2.3 as written decides for it, and whether the
   new order is a change of the language (which would need `lang.md` first)
   or only of the implementation. (d) Whatever the elaborator does, the
   typing pass of the core re-types every definition: confirm that a wrong
   solution reached this way would be caught there (run the passes on the
   library and on your probes: `lus check` runs them).
2. **The cast itself.** For each of the three sites of `vec.lus` (248, 295,
   338) and `chain.lus:138` (which needs 3.4 too: `rest: Chain(after, tail)
   = rest;` with `after_same: Eq(Ptr(Node), after, next)`; it is in the
   library on the branch `compiler` after another package merged; check it
   on this branch if `chain.lus` gets past line 128 here, else say so): what
   the family is, whether it is a type by itself, whether the equation is
   the right one, and that the `cast` in `dump core` is well-formed (read
   it). Build a program where the family is not a type (a later argument
   depends on the position) and check the note says so and no cast is
   inserted. A program with two differing positions where the second
   family must already hold the first replacement. A differing argument of
   type `Type`: no cast, the note. A mismatch of two different formers:
   plain LUS2001, no note.
3. **The `curry` change.** With folded quoting, two values that are
   convertible but written differently (`succ(zero)` and `1`; `add(a,
   zero)` and `a` if `add` computes on `zero`; a definition and its
   unfolding) must still be the same leaf: check the numbering by
   conversion covers them, and that the proof term built is still typed by
   the core (`cong` over a folded call is `cong` over the definition as a
   function: is the family `function (x) { sub(x, b); }` a well-typed
   `Lam`?). Run every case under `tests/holes/` and the closure tests of
   `lus_decide`.
4. **Determinism and rule 6**; rule 5 over the diff; rule 7 (no plan
   vocabulary; doc comments); the commit message.
5. **Tests**: read the eight tests of `elab_equal_types.rs` and the two new
   cases; which of your findings would they have caught.
6. **Performance**: release build, library and `examples/`, before and
   after; the held equations must not make the fixed-point pass quadratic
   in the number of casts.

## Report

Each finding with the file and line, why it is wrong by `lang.md` or
`m4.md`, a program that shows it when one exists, and what fixes it;
ranked by severity, soundness first. Then what you verified as correct,
briefly. Then a verdict: merge as is, or not, and the least that has to
change before a merge. Say what you could not check and why.
