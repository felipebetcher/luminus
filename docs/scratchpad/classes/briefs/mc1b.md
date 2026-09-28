# MC1b: the core's memory checks

Your WP is `c3.md` MC1b, with one change of scope: `Term::Join`,
`JoinData` and the `CellPerm`/`ArrayPerm` support leave the other files
of the crates in a later WP (MC1c); you remove the pass
`lus_core/src/check/memory.rs` and every use of permissions in
`lus_core/src/check/*`, and nothing outside `check/`. Read
`docs/scratchpad/classes/c3.md` section 1 and MC1b, `reviews/mc1a.md`
("Notes for the next work"), `plan.md` 3.2 and 3.3 and the rows of 3.1
that cite MC1a, MB1 and K7c, and `lang.md` 1.3, 2.10, 3.3 and 4.6.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.
3. Known state: the terms of `c3.md` 1.2 and `Term::Const` exist
   (MC1a); the passes refuse them with a not-built arm, which you
   replace. Nothing elaborates them yet: test with the `Builder` of
   `lus_core::testing` (its `Memory` fixture).

## What to build

`c3.md` MC1b:

- Typing: `Array` is a type when `T` is a type of class `One` or `Many`
  and `n: Nat`; `Ref(T, place)` and `Mut(T, place)` when `place` names a
  cell of `T` (or is `Abstract`); `Lend(kind, place)` has the lend type
  of its place; `Read(place): T` for a place whose cell holds a `T`;
  `Val(p): Cell(T)` for `p: Ptr(T, ..)`, `ref`, `mut` or a `Ptr` field
  (`List(Cell(T))` for an array); `Write(place, v): Unit`; `List` and
  `Repeat` by their element type; a `mut` parameter's out twin has type
  `Cell(U)` with `U` of the same layout as `T` (`same_layout`: the same
  type once erased indices are removed and array lengths decided equal).
  `Const(e, v)`: `e` typed erased, `v` of its type. `Locals::push` and
  `push_defined` carry `twin_of`, so the checker's contexts see twins as
  evaluation does.
- Usage: a `Ref` binder counts `Many`, a `Mut` `AtMostOne`; a `Read` of
  a place is a use of the place's head at the class of the content's
  type; a `Write` a use of its value; `e` of a `Const` counts `Zero`.
- `nosize.rs`: `Array` (`n` times `T`), `Ref`, `Mut` (one word, or none
  for a type with no size), `Ptr` (one word), `Str` behind a lend (one
  word), bare `Str` no size (`plan.md` 3.1, the row on a bare `Str`).
- Recursion, positivity, ends, closed and erased walk the new terms.
- `check/memory.rs` goes with the permission checks in `check/*`; its
  tests go; the pass's hook in `check/mod.rs` goes.

## Tests

`lus_core/tests/{memory,typing,nosize,usage}.rs`: one accept and one
refuse per typing rule; `memory.rs` rewritten on twins (a `Val` typed by
its pointer, a `Read` typed by its cell, a `Write` of the wrong type
refused, a `mut` whose out twin changes layout refused); the permission
tests go. Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_core/src/check/{typing,usage,count,nosize,recursion,positivity,ends,erased,memory,mod}.rs`,
`lus_core/tests/{memory,typing,nosize,usage}.rs`. Nothing else. Other
agents work now on `lus_core/src/check/closed.rs`, `lus_core/src/{strict,eval,signature}.rs`
and `lus_elab/src/{constant,expr,call}.rs`: make no edit there.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15): typing first, then usage, then nosize, then the walks, then
the removal of permissions.
