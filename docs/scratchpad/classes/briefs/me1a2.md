# ME1a2: lends and allocation in the elaborator

Your WP is the second half of ME1a (`c3.md` ME1a, read with `c5.md`
sections 3.1 and 3.2), after ME1a1 (places, paths, twins, writes). It
builds lends as values and types, and the allocators as the externs they
are. What a lend forbids while it lives is ML1's pass; the content
discipline at calls is ME1b's. Read `c3.md` sections 1.1, 1.2 and 1.5,
`c5.md` 3.1 and 3.2, `places.md` P3 to P9 and P12, `lang.md` 2.3 (a
`mut` parameter's name in the result), 2.10, 4.2 and 4.6, the rows
ME1a1 to ME1a1j, MC2, MK1a, ML1 to ML1e and MB2 of `plan.md` section 7, and ME1a1's code before you
add to it.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to build

- **Lend values**: `ref path` and `mut path` are `Term::Lend` of the
  place, typed `Ref(T, place)` and `Mut(T, place)`; a lend of a variable
  that holds a lend is a lend of that variable's cell (`Place::Cell`),
  and `r.deref` is the place `r`'s type names (`c5.md` 3.1); a lend of a
  call, a literal, an operator, a ghost, `ref ref e`, `mut mut e`, `mut
  r.deref` with `r` a reader is LUS4015 with `lang.md` 4.6's messages.
- **Lend types** (`c5.md` 3.1, "The operand of `Ref` and `Mut`"): the
  operand inferred; a type operand in a parameter gets a hidden implicit
  binder `c: 0 Place` before the parameter, one per occurrence, found at
  the call by unification; in a binding the place is a meta the value
  solves; a place operand names the cell (a path, `.deref` of a lend, a
  `match` of places as `Place::Term`); `Ref Const T` is `Ref(T,
  Static)`; the LUS9001 of PS2a for these go.
- **Steps through a lend**: a field or an index step goes through a
  lend as through a `Ptr` (`r.len` with `r: Ref Vec(items)`); the LUS9001
  of ME1a1 for them goes.
- **A `mut` parameter**: its twin `m_in` after it and `m_out` at the head
  of the result (`c3.md` 1.1); in the parameter list the name in an
  erased position is the entry content, in the result `m.deref` is the
  exit content (`lang.md` 2.3); a call with `m = mut place` rebinds the
  caller's twin (or its local, as a rebinding) to the callee's `m_out`.
  A writer the caller holds passed bare to a binder of lend type is lent
  on (P5).
- **A string literal** is `Ref Const Str`, `Ref(Str, Static)`, class
  `*`; `ref const e` on anything else is accepted here and refused by
  the backend (LUS9004).
- **Allocation** (`lang.md` 4.2 and 2.10): `alloc`, `alloc_array`,
  `resize_array`, `free`, `free_array`, `split`, `join`, `whole`,
  `move_array`, `alloca` and `free_libc` are ordinary externs typed by
  their signatures, with the twin rules of `c3.md` 1.1 (a fresh
  allocation identity from `alloc`, `alloc_array`, `alloca`; `split`,
  `join`, `whole`, `resize_array` keep it); the forget of a `*` cell
  where `.Uninit` is asked (`c3.md` 1.4, last-but-one item: rebind the
  twin to `.Uninit` first, close the fact by `.Refl`).
- **`Host`** through `Builtins.host`; a lend of a token has no twin;
  `main = function (host: Ref Host)` is checked by the backend.

## First, three bugs left by the places work (row ME1a1j)

1. `lus_core/src/check/closed.rs`, the `Term::Let` arm of `visit`:
   a twin rebind is pushed as a plain define, so `match c` on `c =
   q.deref == 3` after a write is Malformed (LUS9003). Replace
   `self.locals.push_defined(ty, value)` with
   `self.locals.push_defined_twin(self.cx, ty, value, data.twin_of, next)?`
   (tried: it passes, and the refused variant gives LUS2014), with a test.
2. A result type that states a pointee, `-> (p: Ptr(Node), w: Eq(p.deref,
   .Init(v)))`, is LUS9003 "an id that this store does not hold".
3. A stated-content fact passed to a callee, `f(p, v, full = full)`, is
   LUS2001: the callee's twin is not solved to the caller's before the
   argument is checked (`call.rs`).

## Tests

`lus_elab/tests/elab_lends_types.rs`: one test per item, accept and
refuse; `compiler/tests/holes/ok/cells_*`: `split`/`fill`/`join`/`whole`,
`alloca`, `vec.get` as `std/vec.lus` writes it, a lend of a lend, a
string literal passed to `puts`. Acceptance: `compiler/check.sh` passes;
`lus check` on `std` and `examples` reports no error of these items
(paste it, with each error left named by the WP it waits for, ME1b or
ML1).

## Owns

`lus_elab/src/{places,twins,lends}.rs`, `lus_elab/src/{expr,block,call,matching,pattern,function,top,path}.rs`
for these parts, `lus_elab/tests/elab_lends_types.rs`,
`compiler/tests/holes/ok/cells_*` for the cases you add,
`lus_core/src/check/closed.rs` for the first bug, and any `LATER`
or `WAITS` entry a case you make pass leaves (say which). Nothing else.

