# Review of WP M5.C2: erasure as a judgment, and the instances

You are the reviewer of one work package of the Luminus compiler. You did not
write it and you have no contact with whoever did. You work in a git
worktree. FIRST: run `git reset --hard worktree-agent-a97e7e5c86090f439` in your worktree; that branch
is a state of the branch `compiler` plus the one commit under review,
`a101748`. The diff to read is `git show a101748`. Then `cd compiler && cargo
build`.

You write no file in the repository. Probes go in your scratchpad or `/tmp`.
You edit nothing; you report.

## Rules of the code you check against

- `CLAUDE.md` and `docs/scratchpad/compiler/README.md` section 2 (the ten
  rules): rule 5, rule 6, rule 7.
- `docs/lang.md` 5 in full, read on the branch `compiler` (it moved after
  the commit: every binder of type `Type` or of a family type is
  monomorphized; the variables of a type are not part of an instance;
  `main`'s type; polymorphic recursion), 1.2 and 1.3 (marks, rules 3 and
  5), 2.8 (cycles), 2.14, 3.3, section 8 (LUS6004, LUS6005);
  `docs/rationale.md` 5.
- `docs/scratchpad/compiler/m5.md` part C: C3, C4, C6, C7, read on
  `compiler` (C3 now has three presences, `Erased`, `Empty`, `Leaves`; C4
  has the placeholder rule for a type's variables, the family binders, the
  qualified names, the "asked by" chain for polymorphic recursion).
- Code before the change (at `2654118`, the parent): `lower.rs`,
  `lower/types.rs`; `lus_core/src/check/{mod,usage,nosize}.rs`,
  `index_unify.rs`, `term.rs`, `eval.rs`, `signature.rs`.

## What the implementer reports, as claims for you to verify

1. `erase.rs`: a `Scope` over the core's `Locals` with a presence per
   binder (`Erased`, `Empty`, `Leaves`) and a `ClosureKey` for a
   function-typed parameter; a `Type` binder of an instance is defined as
   its closed type; `Scope::of_instance` opens an instance's parameters;
   `enter_branch`/`leave_branch` wrap the core's; the judgments
   `global_exists`, `presence`, `binder_exists`, `field_exists`,
   `ctor_fields`, `tuple_fields`, `let_exists`, `state_exists`,
   `match_kind`, `runtime_position_check` (one node; refuses only `Erased`
   variables), `captures` (the variables that exist and are named outside
   erased positions, found from what is written).
2. `match_kind` decides by the type: several constructors and no size is
   `OneOf` through index unification; one branch and no single constructor
   is `OneBranch`; otherwise `Internal`.
3. `instance.rs`: `Instances` with a `BTreeMap`, a worklist with a cursor,
   the stack, an owned `TypeKeys`, and the cycles by an iterative Tarjan
   over "the body of `a` mentions `b`" over all globals; `instance_of`
   (takes `info` and `scope` too), `closure_key`, `enter` (takes `cx` and
   the call's origin), `next`, `push_stack`/`pop_stack`, `name`,
   `number`/`instance`, `main_of` (takes `names`; `World` found by name
   among the globals as an axiom of type `Type`; an extern, axiom or erased
   `main` is `WrongMain`), `rir_name`.
4. Polymorphic recursion: each instance records the instance that first
   asked for it when both are in one cycle, and the check walks that
   chain; `building` is the instance on the chain with the same global.
5. A family binder (`Family: function (x: T) -> Type`) is `Plain`, so
   `cast`'s `value: Family(from)` has no layout; a type argument that
   names a variable of the caller is refused as `Internal("a type of an
   instance is not closed")`. Both are known findings for the round
   (`lang.md` 5 and `m5.md` C4 now decide them); verify the rest.
6. `name()`: a plain instance whose text an earlier instance of another
   global used gets `NAME.N` too (the core's names are bare: `new` three
   times); the rewrite rule is at the top of `instance.rs`.
7. A `Lambda` key uses the origin of the lambda's body; two lambdas with
   origin 0 and the same capture types would share a key (the implementer
   flags it; C4 now says the key carries the body's `TermId`).
8. 12 tests in `tests/erase.rs` and 9 in `tests/instance.rs`, over the real
   `std/` and `examples/` elaborated from disk, plus hand-written core
   terms for the recursion cases.

## What to look for, in this order

1. **Soundness of the presences.** `Erased` for a `0` mark, a `Type` or a
   family; `Empty` for a marked binder of a type with no size (with no
   hypothesis: check that `no_size` is asked with an empty `known`);
   `Leaves` otherwise. A `Var` naming an `Erased` binder in a runtime
   position is `Internal`; naming an `Empty` one is not. Construct a body
   where an erased binder is mentioned only inside an erased argument
   (the proof argument of `add_u64`): `runtime_position_check` must not be
   asked there, so the caller must know which arguments are erased. Does
   `erase.rs` give the body package what it needs to know that (the
   presence of the callee's binders at the call)? Say what is missing.
2. **`match_kind`.** Run it over every `match` of `std/` and `examples/`
   (write the walk in a probe) and list the kinds; every `OneOf` must
   name exactly one constructor, every `Switch` must be on a type with a
   size, every `Refuted` must have no branch. `pop` of `chain.lus`; the
   `match` on `Eq` in `cast`; a `match` on a tuple; `match absurd {}`.
3. **Captures (claim 1).** "Found from what is written": a variable used
   only as an argument that is erased by the callee's type is captured
   when it need not be (the implementer says so). Construct a lambda whose
   body passes a proof variable to `add_u64`: is the proof captured? If
   it is, the key and the leaves disagree with C6 ("the runtime free
   variables"). Say what the body package has to own instead (C4 now says
   the walk that lowers a body finds the captures).
4. **Polymorphic recursion (claim 4).** Construct `f(T)` calling `f(List(T))`,
   `f(T)` calling `g(List(T))` calling `f(T)` (fine: same type),
   `f(T) -> g(Pair(T)) -> f(Pair(T))` (infinite), and a call at a smaller
   type (`f(List(T))` calling `f(T)`: fine). Is "strictly contains at the
   same position" decided on quoted terms, and does it survive
   convertible-but-different spellings? Is the chain deterministic?
5. **`main_of`.** `hello.lus`, `rc_main.lus`, `function () -> u64`, a `main`
   with `* world`, a `main` that is an `extern`, an erased `main`.
6. **The cycles.** The Tarjan over all globals: same groups as
   `lus_elab/src/passes.rs` finds? Compare on `std/` (write the two side
   by side in a probe or read both).
7. **Rule 5 over the diff** (`unwrap`, `expect`, indexing, `panic!`); rule 6
   (`BTreeMap`, fixed order, the worklist deterministic); rule 7 (no plan
   vocabulary; doc comments); the commit message.
8. **Tests**: read the 21 tests; which of your findings would they have
   caught.

## Report

Each finding with the file and line, why it is wrong by `lang.md` or
`m5.md`, a program or a term that shows it when one exists, and what
fixes it; ranked by severity, soundness first. Then what you verified as
correct, briefly. Then a verdict: merge as is, or not, and the least that
has to change before a merge. Say what you could not check and why.
