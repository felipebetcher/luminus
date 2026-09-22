# WP M4.10, round 1: what the review of the casts found

You are the implementer of one round of one work package of the Luminus
compiler. You work in a git worktree. FIRST: run
`git reset --hard worktree-agent-ad895a0cabff91d38` in your worktree. That
branch is the branch `compiler` plus one commit, the work of this package as
it was reviewed (`feat(compiler): a value whose type differs from the
expected one at an argument that arithmetic or an equality proves equal is
cast`). Then `cd compiler && cargo build`. Read `git show --stat HEAD` and
the diff of `crates/lus_elab/src/equal_types.rs`, `expr.rs`, `call.rs`,
`ctx.rs`, `unify.rs` before you change anything: you continue that work,
you do not redo it.

## The rules

1. Read `CLAUDE.md`, the milestone file, and the sections of `lang.md` that your
   WP names. Read the code that exists in `compiler/` before you add to it.
2. You own the paths your WP lists. Do not edit any other file. Never edit
   `lang.md`, `compiler.md`, `docs/scratchpad/compiler/`, `std/` or `examples/`.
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
   `docs/scratchpad/compiler/`, no `compiler.md`, no milestone, package, wave, round,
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

(Exception to rule 10, for this round only: when everything passes, run
`git add -A` and make ONE commit in your worktree, on top of the commit you
reset to, with a Conventional Commits message that names what changed in the
code. The message follows rule 7.)

## What to read first

- `CLAUDE.md`; `lang.md` 3.4, 2.3, section 10 ("each top-level definition
  gives at most one error, the first one in it"; LUS2001, LUS2002);
  `docs/scratchpad/compiler/m4.md` section 10 and its paragraphs "Found by the round of
  M4.8" and "Settled when wave 4 opened".
- Code: `lus_elab/src/equal_types.rs`, `expr.rs` (`check`,
  `check_against`), `call.rs` (`call`, `match_arguments`, `drain_casts`),
  `matching.rs` (`check_match`, the `ctx.unify` at its end), `loops.rs`
  (`check_loop`), `inductive.rs` (the constructor's result against the
  expected type), `ctx.rs` (`DeferredCast`, `end_of_definition`,
  `hole_asked_by`), `unify.rs` (`hold`, `release`, `forget`, `waits`,
  `made_runtime`, `end_of_definition`), `holes.rs` (`Decide`, `AskedBy`),
  `lus_core/src/meta.rs`, `zonk.rs`; `lus_cli/tests/library.rs`
  (`VEC_OWES`); `std/vec.lus` 225 to 300 (`grow_push`) and
  `std/chain.lus` 100 to 140 (`pop`, line 138 waits on you now: `rest:
  Chain(after, tail) = rest;` with `after_same: Eq(Ptr(Node), after, next)`
  in scope, already a cast on the commit you reset to).

## The findings, in order

### 1. A definition must report the first error in it

`check_against` wraps a `cast` and makes an `Eq` hole, and the verdict on
that hole comes at `end_of_definition`; any immediate error later in the
body wins over it. `lang.md` section 10: a definition gives the first error
in it. Reproduced:

```
Span = type Span(from: Nat, to: Nat) { span(* width: u64); };
width_of = function (* c: Nat, * d: Nat, * s: Span(c, d)) -> u64 { s.width; };
pub probe = function (* a: Nat, * s: Span(a, a)) -> u64 {
    w = width_of(succ(a), a, s);
    no_such_name(w);
};
```

reports LUS1004 at the second line of the body; before the package it
reported LUS2001 at the first. Fix: when a definition fails with an error
at a position, decide first the cast holes made so far whose origin stands
before that position (run `Decide` over those sites); when one fails, its
LUS2001 (with the 3.4 note) is the error reported. Test with the program
above (LUS2001 at `width_of`, with the note and the counterexample) and
with the two errors the other way round.

### 2. The deferred cast: the value is a metavariable, and the drain runs again at the end

`drain_casts` runs at the end of `match_arguments`; when a `_` among the
other arguments of the same call leaves a meta in the types, the cast is
deferred again and `end_of_definition` only releases its equation, never
tries the cast again. That is `split(fresh, _, split_at: vector.len)` at
`vec.lus:295` (and the pinned step of 2.3 that fixes `left`/`right` of
`split`/`join` for `vec.lus:248`), the very case 3.4's "after the other
arguments of the call have been checked" was written for.

Decided: the argument of a deferred cast is elaborated as a fresh
metavariable of the expected type, applied to the binders in scope,
marked runtime (`Unifier::made_runtime`), standing for the value; the
`DeferredCast` keeps the value's term, both types and the meta. At the
drain (end of `match_arguments`) and again at `end_of_definition`, after
the pinned steps of the unifier and before `Decide` runs over the holes,
each deferred cast whose types are known now is tried: `Made` solves the
meta with the cast (and its `Eq` holes join the ones `Decide` decides),
`Nothing`/`Stops` solves the meta with the value as it was and releases
the equation, which the unifier then reports as the ordinary mismatch. A
cast whose types are still not known at the end solves the meta with the
value and releases the equation (LUS2002 or LUS2001 as before). Zonk
replaces the meta. Nothing is dropped. Carry the argument's index in
`DeferredCast` and match the slot by it, not by `TermId` identity.

Then read `vec.lus` again: 295 should fall to 3.4 now, and 248 as well if
the pinned step runs before the second drain. For each of the three, say
in the report what happens and why, and correct `VEC_OWES` and its comment
to the truth. The package's commit message and `VEC_OWES` said 295 checks;
it does not: `grow_push` is no longer elaborated at all, because the
mismatch is deferred and the mention of `fill` at line 304 (a definition
that is not checked) raises `NotChecked` first. Say what is true.

### 3. 3.4 applies to a value however it is written

`check_against` is called from the `Name`, `Path`, `Binary`, `Str` and
infer-fallback arms only. A call, a `match` and a `loop` used as values
still `ctx.unify` directly (`call.rs`, `matching.rs::check_match`,
`loops.rs::check_loop`, `inductive.rs` for a constructor's result), so the
same value checks or not depending on whether it was bound to a name
first. `lang.md` 3.4 puts no condition on the form of the value. Route the
result-type comparison of a call (the `between` step or after it), of a
constructor call, of a `match` and of a `loop` through `check_against`, so
that the whole term is wrapped. Tuple values and lambdas stay as they are
(tuple and function types are compared as they are). Test: the reviewer's
probe, `width_of(add(b, a), b, make2(a, b, w))` with `make2: .. ->
Span(add(c, d), d)`, checks with a cast around the call; a `match` whose
branches give `Span(a, b)` where `Span(b, a)` is expected with `Eq(Nat, a,
b)` in scope; a constructor call.

### 4. `try_cast` must not leave holes behind when it answers `Nothing`

Inside its loop `try_cast` may have made `Eq` holes for earlier positions
before a later position makes it answer `Nothing` (a differing argument of
type `Type`, a binder it cannot read). Those holes stay and a refuted one
reports a cast that was never inserted. Walk the positions once to decide
whether every differing one can be cast, and only then make the holes and
the casts. Unreachable today by the arity guard; make it unreachable by
construction, with a test that stubs the case if you can, else say why not.

### 5. The "family is a type" guard is vacuous

`equal_types.rs` runs `type_of` on the family `Lam` and tests for a `Pi`;
`lam_type` always gives a `Pi`, and `typing.rs` "finds a type and never
compares two". The real guard is `depends_later`. Either make the guard
real (the family's body must be a type under its binder: `type_of` of the
body gives a `Sort`) or remove it and say in the comment that
`depends_later` is the guard. Do not leave a check that checks nothing.

### 6. Smaller

- A forward-declared former is read by `body.is_none()`: after its
  definition it is not a former any more. Read a former as a global whose
  *type* ends in `Type` (an `axiom`/`extern`, a definition of a function
  type to `Type`, or a `type`), not by the absence of a body.
- `chain.lus`: on the commit you reset to, `pop` reaches line 138 and the
  cast falls to 3.4 already (`dump core` shows `cast(Ptr(Node), next, after,
  function (head: Ptr(Node)) { Chain(head, tail'1); }, rest, sym(..))`).
  `chain.lus` now reports only LUS4002 at 124 (`chain_cons` taken for
  erased; a matter of the passes and of the library, not yours). Keep it so.

## Not in this round

- `asked_by` in the JSON `data` of LUS2001: section 10 pins LUS2001's data
  without it; the note carries the equation.
- The closure reading a call of a definition as written (`twice(a)` against
  `add(a, a)`): `lang.md` section 8 has it now.
- No core pass re-types elaborated definitions yet (`m3.md` section 1).

## Acceptance (the orchestrator runs these)

- `compiler/check.sh` passes.
- The probe of item 1 reports LUS2001 at `width_of` with the 3.4 note.
- The probe of item 3 checks; `two_indices_that_need_equal_types` still
  checks.
- `lus check --root std std examples` reports exactly what
  `VEC_OWES`, `CHAIN_OWES` and the other tables say, and each table's
  comment tells the truth about why.
- Release timing under 0.1 s.

## Files you own

`compiler/crates/lus_elab/src/equal_types.rs`, `expr.rs`, `call.rs`,
`matching.rs`, `loops.rs`, `inductive.rs` (only the result-type comparison),
`ctx.rs`, `unify.rs`, `error.rs`, `holes.rs` (only `AskedBy` and what
running `Decide` over a subset of sites needs), `lus_elab/tests/*`;
`compiler/crates/lus_cli/tests/holes.rs`, `library.rs`; the fixtures under
`compiler/tests/holes/`, `compiler/tests/elab/fail/` and
`compiler/tests/elab/dump/`. Not `lus_core` (if `MetaStore` needs
something, stop and report), not `lus_decide`.

## Report

What you changed for each item, with the argument; what `vec.lus` 248,
295, 338 and `chain.lus:138` do now and why; every place you were unsure;
the last lines of `compiler/check.sh`; the commit hash.
