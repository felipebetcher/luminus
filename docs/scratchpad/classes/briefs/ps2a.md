# PS2a: the new spellings read beside the old

Your WP is PS2a of `docs/scratchpad/classes/c5.md`. The parser reads the
spellings of `places.md` since PS1 (commit after `93af1b8`), and the
elaborator refuses each new form with LUS9001. You map each one onto
what the elaborator does today where the meaning is the same, beside the
old spelling, which keeps its meaning: the tree checks as before. Read
`c5.md` sections 1, 2, PS2a and 3.1 (the `Const` item), `places.md` P1,
P4, P6, P12, P16 and P17, `lang.md` 2.1, 2.7, 2.13, 2.15 and 4.6 ("The
types"), and the code of `lus_elab` that reads `Expr::Ref`, `Expr::Mut`
and `Expr::Const` on a binder (`function.rs`), `.val` (`path.rs`), a path
write (`block.rs`, `matching.rs`), and `[T; n]` (`expr.rs`).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Up to three agents share this machine (4 cores, 15 GB). Run every
   cargo command, `check.sh` included, with `export CARGO_BUILD_JOBS=2`
   in the same shell command.

## What to build

The list of `c5.md` PS2a, each as one change:

- `Ref T` and `Mut T [-> U]` at the head of a binder's type, `T` a type:
  today's lend parameter. The operand is a type when its inferred type is
  a sort; otherwise LUS9001 "a lend type that names a cell is not built
  yet".
- `Const T` at the head of a binder's type: today's key. `Const U` at the
  head of a function's result: a field of the signature says the
  function runs in the checker, and a call of it is LUS9001 "a function
  with a `Const` result is not built yet"; the declaration itself
  elaborates (`memory.lus` declares `checker_heap` so). `Ref Const T`:
  LUS9001 "a reader of static data is not built yet". `Const T`
  elsewhere: LUS9001 "`Const` as a type is not built yet".
- `.deref`: read where `.val` is read today, with today's result.
- `mut path = e;`: read where `path = e;` is read today; `mut x = e;` on
  a local of scalar or record type is today's rebinding, scoped as
  today.
- `Array(T, n)`: when the prelude declares `pub extern Array: function
  (T: 1 Type, n: Nat) -> 1 Type;`, `Builtins.array` holds it and the
  elaborator writes `Term::Array(T, n)` for an application of it, as it
  does for `[T; n]`.
- A tuple type of one field elaborates as a tuple type does.

Nothing of the old spellings changes, and no rule of `places.md` beyond
these readings is built here (no LUS2032, no write that reaches the
block: PS2b and ME1b).

## Tests

In `lus_elab/tests/`, one test per mapping on a program in the new
spelling, checked against its twin in the old spelling where one exists
(the same core, by the dump); one per LUS9001 message; `Array` with a
prelude of the test's own that declares it. Acceptance:
`compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (20 LUS9001, 2 LUS2011,
1 LUS2013, 1 LUS2024; paste both).

## Owns

`lus_elab/src/{function,expr,path,block,matching,tuple,call}.rs` for
these readings, `lus_core/src/signature.rs` for the field of a function
the checker runs and `Builtins.array`, `lus_elab/tests/*` for the new
tests. Nothing else. Other agents work now on `lus_elab/src/holes.rs`
and the kernel.

## Budget

About 250k tokens.
