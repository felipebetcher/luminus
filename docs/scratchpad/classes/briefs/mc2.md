# MC2: the core's places, in the spelling of places

Your WP is MC2 of `docs/scratchpad/classes/c5.md` section 3.2, with the
representation of section 3.1. The core has places since `c3.md` MC1a
and MC1c (`Place::{Cell, Abstract, Val, Proj, Index}`, `Term::Place`).
`places.md` P3, P4, P6 and P12 change what a place of a lend is and add
two places. Read `c5.md` 3.1 and 3.2, `c3.md` section 1, `places.md` P3,
P4, P6, P9 and P12, `lang.md` 2.10 ("Paths"), 4.6 ("The types", "The
frozen reader"), and the core's `term.rs`, `value.rs`, `eval.rs` for
places.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Up to three agents share this machine. Run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to build

- `Place::Term(TermId)`: a place given by a term of type `Place`, a
  `match` whose branches are `Term::Place`. Evaluation (a `match` that
  reduces gives the place of its branch; a stuck one stays a place value
  that holds the stuck term), conversion (structural), quoting, zonking,
  printing (`match side { .Left { a } .Right { b } }`), and typing in
  `check/typing.rs` (the term has the type `Place`; each branch names a
  cell in scope).
- `Place::Static`: the place of static data, which names no cell and
  overlaps nothing. `Ref(T, Static)` is the frozen reader `Ref Const T`,
  class `*` (`class.rs`), printed `Ref Const T`.
- The cell a lend points to is the place its type names: `Val` of a
  place that holds a lend of type `Ref(T, q)` or `Mut(T, q)` evaluates to
  the place `q`, in evaluation and in `Env::twin`; `Val` stays the cell a
  `Ptr` points to.
- The printer writes `p.deref` for `Val(p)`, `Content` for the prelude's
  former, `Array(T, n)` for `Term::Array`, `Ref e` and `Mut e -> U` for
  the lend types with their place, and `Ref Const T` for a static one.
- The kernel and the backend refuse `Place::Term` and `Place::Static`
  with their not-built arm, in the words of the language, until the
  kernel's and the backend's memory work.

## Tests

`lus_core/tests/{eval,conv,print,typing}.rs`: each new place and each
rule above, accept and refuse; a lend of a lend (`ref r` with `r: Ref T`
is a place of the variable `r`; `r.deref` is the place `r`'s type
names). Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_core/src/{term,store,value,eval,conv,quote,zonk,print,class}.rs`
and `check/typing.rs` for these parts, the not-built arms in
`lus_kernel` and `lus_backend`, `lus_core/tests/*` for them. Nothing
else.

## Budget

About 200k tokens.
