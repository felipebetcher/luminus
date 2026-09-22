# Review of WP M4.12: what the library still owed

You are the reviewer of one work package of the Luminus compiler. You did not
write it and you have no contact with whoever did. You work in a git
worktree. FIRST: run `git reset --hard worktree-agent-a0ddc0ccbb125d4bb` in your worktree; that branch
is a state of the branch `compiler` plus the one commit under review,
`534e285`. The diff to read is `git show 534e285`. Then `cd compiler && cargo
build`.

You write no file in the repository. Probes go in your scratchpad or `/tmp`.
You edit nothing; you report.

## Rules of the code you check against

- `CLAUDE.md` and `docs/scratchpad/compiler/README.md` section 2 (the ten rules): rule
  5, rule 6, rule 7 (no plan vocabulary anywhere in code, comments, tests,
  fixtures, commit message).
- `docs/lang.md` 3.3 in full (the hypothesis `function (x..) -> NoSize(S)` read by
  first-order matching, the parameters of the hypothesis as the only
  unknowns); 2.2 (the size check of an axiom: every binder of a list counts
  for every other and for the result); 3.2 (both sides and every hypothesis
  in normal form; the closure); 2.3 and the comment above
  `Conversion::values` (a meta is solved with the call as it was written);
  2.5 and section 8 ("A definition that failed keeps its declared type");
  2.6 (the `as` name of a `match`); section 8 rows LUS3003, LUS4002,
  LUS6001; section 0 (what is trusted: `check/nosize.rs`, `check/erased.rs`
  and `conv.rs` are trusted code).
- `docs/scratchpad/compiler/m4.md` section 12 (every decision of the package), section
  7 ("Found on the way"), section 8.
- Code before the change: `lus_core/src/check/nosize.rs`,
  `check/erased.rs`, `conv.rs`, `index_unify.rs`, `lus_decide/src/proof.rs`
  (`curry`), `lus_elab/src/holes.rs`, `function.rs`, `top.rs`,
  `matching.rs`.

## What the implementer reports, as claims for you to verify

1. `nosize.rs`: a first-order matcher (`covers`, `is_hypothesis`, `Matcher`);
   unknowns are the parameters of the hypothesis placed as levels above
   everything in scope; an unknown binds once and is compared by conversion
   after; same rigid head, same spine length, argument by argument;
   `TypeCon`/`Ctor` by id; a `Nat` literal peeled against `succ`; two glued
   calls of the same global argument by argument; a subterm with no unknown
   by conversion; every unknown must be bound (an unbound parameter covers
   nothing); a solution refused when quoting it at the base fails; the
   instance built from the solutions compared with the type by conversion.
   The matcher does not check the type of a solution. `known` holds whole
   hypothesis types.
2. `erased.rs::axiom_size`: every binder of a list gathered first, then each
   runtime binder asked under the whole list; hypotheses carry to later
   lists and the result. The `NoSize` callback returns `Option<SizeReason>`.
   LUS6001 as `CheckCode::AxiomHandlesAValueWithASize` with `Datum::Size`, at
   the declaration, with the parameter or result, its type, why, and a
   note. An erased axiom written to run stays erased and reports LUS6001, so
   a runtime caller still gets LUS4002. `pool.new`, `open`, `close` no longer
   erased; `rc.lus` and `rc_main.lus` report nothing.
3. `conv.rs::unfolded` unfolds one side at a time: the side that unfolds to
   an unsolved meta first, otherwise the left.
4. `proof.rs::curry` reads a glued call as what it computes to (`computed`):
   one unfolding at a time up to 64; keeps a constructor, a literal or a
   plain variable; follows a chain of calls; stops at a `match` waiting on
   a call and keeps the last call met as written. Beyond section 12 ("a
   constructor or a literal"): a plain variable and chains, because that
   alone broke `vec.lus`.
5. `function.rs::infer_function` with `SelfAs::Definition` and no self name
   declares the global before the body when the signature has no unsolved
   meta, after zonking.
6. The `as` name on a bare-call scrutinee: no code change; `matching.rs`
   already binds it `Bound`; the new case checks at the parent commit too.
7. `lus check --timings`: four phases and a total, to standard error.
8. New cases: `holes/ok/no_size_of_a_member_of_a_family`,
   `holes/ok/a_permission_bound_with_no_type` (the old `fill`),
   `holes/ok/a_hole_under_a_motive_that_names_a_call`,
   `check/fail/a_caller_of_a_function_whose_body_failed`; matcher tests in
   `lus_core/tests/nosize.rs`; LUS6001, binder order and family tests in
   `lus_core/tests/erased.rs`; a CLI test for `--timings`. Three old fixtures
   changed since a sized, marked axiom now reports LUS6001.
9. Snapshots moved: `pool.core`, `rc.check`, `rc_main.check`, `vec.core`
   (metas solved with glued calls; proofs through `append`/`replicate`
   congruence; `zero` kept as written), `an_axiom_with_a_size_used_at_runtime.expected`.

## What to look for, in this order

1. **Soundness of the matcher.** It is trusted code. (a) Can it bind a
   name of the program (a level below the base) instead of a parameter of
   the hypothesis? Construct a hypothesis `function (s: Nat) -> NoSize(R(s))`
   and a goal `NoSize(R(n))` with `n` a variable of the program, and one
   with `NoSize(Q(3))` for another family `Q`: the first must match with
   `s := n`, the second must not match. (b) A parameter that appears twice
   (`function (s) -> NoSize(P(s, s))` against `P(1, 2)`): must fail. (c) An
   unknown applied to arguments, a lambda, a `Pi`, a meta in the goal: must
   fail, never bind. (d) The final `convert_at` after rebuilding the body
   with the solutions: is it always run, and does the answer of `is_known`
   depend on it alone? Read the unit tests and say which of these they
   cover. (e) `force` may unfold a definition so that the heads differ:
   `R` defined as an alias; does matching still find it, and does a
   negative answer only lose a proof (safe) and never make one up?
2. **The size check of an axiom.** `axiom_size` over every binder of a
   list, hypotheses carried to later lists and the result. (a) Does a
   hypothesis of a *later* curried list count for an *earlier* list? By
   `lang.md` 2.2 it must not. Construct the case. (b) LUS6001: is it
   reported at the declaration, only when the axiom was written to run
   (a `1` or `*` binder), with the parameter or the result and the
   `SizeReason`? Run the two cases under `tests/holes/fail/an_axiom_*` and
   read their `.expected`. (c) `pool.lus` itself reports nothing.
3. **The unifier change** (`Conversion::unfolded` one side at a time).
   This changes which term a meta is solved with, everywhere. (a) Is the
   set of programs that check unchanged in both directions? The library is
   the first test; then write a program where the two sides need both
   unfoldings to meet (`f(a)` against `g(b)` where both unfold to the same
   constructor): it must still be Equal. (b) Every snapshot that moved:
   read the diff of each `.core` and say whether the new term is the glued
   call the source wrote. (c) Any loss of termination or a new `TooDeep`?
4. **The closure change** (`curry` unfolding a glued call whose unfolding
   computes to a constructor or a literal). (a) Is "computes to a
   constructor" decided without unfolding an open recursive call without
   end (`length(items)` with `items` open)? Read how it is decided and
   construct a hypothesis over such a call: it must be left as written and
   the hole must fail, not hang. (b) The proof term the closure emits over
   an unfolded call: is it still typed by the core (`lus check` runs the
   typing pass; run every case under `tests/holes/` and the closure tests
   of `lus_decide`)? (c) The case that is `fill` as it was before (the
   permission bound with no type): read its `.holes`.
5. **The declared type of a failed definition.** `infer_function`
   declaring the global before the body when the signature has no
   unsolved unknown. (a) A signature with a `_` that the body would solve:
   confirm it is not declared early. (b) A caller of a failed function:
   checked against the signature, its own error reported, no cascade.
   (c) A failed function that is mentioned in a type (a `Type`-valued
   function): what does the caller see, a stuck call? Is that an error of
   its own or silent?
6. **The `as` name on a bare-call scrutinee** bound as a `Bound` local.
   (a) Inside a branch, is the name refined to the pattern, and outside the
   match is the whole still typed at the motive applied to the scrutinee?
   (b) A program that relied on the name being transparent (its value
   unfolded inside a branch): does anything in the library or the cases
   break? (c) Usage: is the value still counted once?
7. **Determinism and rule 6**; rule 5 over the diff; rule 7 (no plan
   vocabulary; doc comments); the commit message.
8. **Tests**: read every new test and case; which of your findings would
   they have caught.
9. **Performance**: release build, `lus check --root examples examples
   comparison` under a second; `--timings` output read.

## Report

Each finding with the file and line, why it is wrong by `lang.md` or
`m4.md`, a program that shows it when one exists, and what fixes it;
ranked by severity, soundness first. Then what you verified as correct,
briefly. Then a verdict: merge as is, or not, and the least that has to
change before a merge. Say what you could not check and why.
