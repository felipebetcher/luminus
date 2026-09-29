# MK1a: the kernel's memory terms

Your WP is MK1a of `c3.md`, read with `c5.md` sections 3.1 and 3.2: the
kernel types, evaluates, converts and counts the memory terms of the
core. You build the kernel apart from the checker
(`docs/scratchpad/compiler/m7.md`, "Why a second checker"): read
`lus_core/src/term.rs`, `value.rs` and `ids.rs` for the data, and never
`lus_core/src/check/*`, `lus_core/src/{eval,conv,class}.rs` for the
rules, nor `lus_elab`. The rules come from `lang.md` 2.10, 2.11, 3.2 and
4.6 as they read now, `c3.md` section 1 and `c5.md` 3.1.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Another agent builds the elaborator's side at the same time: run
   cargo with `export CARGO_BUILD_JOBS=2`.

## What to build

In `lus_kernel`, for `Term::Array`, `Ref`, `Mut`, `Lend`, `Read`,
`Write`, `Val`, `List`, `Repeat`, `Place`, and the places `Cell`,
`Abstract`, `Val`, `Proj`, `Index`, `Term`, `Static`:

- **Typing**: `Array(T, n)` is a type when `T` is a type of class `1` or
  `*` and `n: Nat`, of the class of `T` and `*` when `n` is `0`;
  `Ref(T, q)` and `Mut(T, q)` when `q` names a cell of `T`, is abstract,
  a `match` of places, or static (`Ref` only); `Ref` is class `*`, `Mut`
  class `1`, `Ref(T, Static)` class `*`; `Lend(kind, q)` has the lend
  type of its place; `Read(q): T` for a cell of `T`; `Val(p)` is the
  content of the cell a `Ptr` points to, `Content(T)` or
  `List(Content(T))` for an array, and `.deref` of a lend is the place
  its type names (`c5.md` 3.1); `Write(q, v): Unit`; `List` and `Repeat`
  by their element type.
- **Evaluation and conversion**: places by the cell, never by the value
  it holds; `Val` by the twin map, stuck without; a twin of an index
  place hidden by a newer twin of a prefix; `List` and `Repeat` as the
  prelude's `List` and `replicate`; `Read` of a full twin in an erased
  position is the value; `Read`, `Write`, `Lend` stuck in erased
  evaluation otherwise.
- **The twin map** of the kernel's context, and the refusal of a twin
  keyed by an index place made where no `Decided` term in scope decides
  that index apart from another index twin of the same array (`c5.md`
  3.1, "Twins of array cells").
- **`same_layout`** (`lang.md` 4.6, "Layout"): the same type once the
  erased indices are removed, array lengths outside a `Ptr` decided
  equal.
- **Counting** (`marks.rs`): a `Ref` binder counts `*`, a `Mut` at most
  once; a `Read` of a twinned cell is a runtime mention of the head (the
  content discipline is MK1b's); a `Write` is a use of its value.
- **Size** (`size.rs`): `Array` is `n` times `T`; `Ref`, `Mut` and `Ptr`
  one word, none for a `T` with no size; `Str` behind a lend one word,
  bare none.

The not-built arms of MC1c and MC2 for these terms go.

## Tests

`lus_kernel/tests/cells.rs` and `refuse/cells.rs`: one accept and one
refuse per typing rule, the twin map (a newer twin of a prefix hides an
older one; an index twin with and without its `Decided`), `same_layout`
accept and refuse, the counts. Acceptance: `compiler/check.sh` passes,
and `cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports no LUS9003 and no LUS7001 that the report does
not explain (paste it).

## Owns

`lus_kernel/src/{typing,eval,conv,value,marks,size,class}.rs` for these
terms, a new `lus_kernel/src/cells.rs` if you want one,
`lus_kernel/tests/{cells,refuse/cells}.rs`. Nothing else.

## Budget

About 300k tokens. If you will not finish, stop where `check.sh` passes,
in the order typing, evaluation and conversion, size, the twin map,
`same_layout`, counting.
