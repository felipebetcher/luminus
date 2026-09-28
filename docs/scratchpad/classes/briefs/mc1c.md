# MC1c: the core's memory terms fixed, `Term::Place`, and the permissions out

Your WP fixes what a review found in the core's memory terms (`c3.md`
MC1a, commit `0bdef7f`), adds `Term::Place`, and takes the old
permission terms out of every crate. The findings are
`docs/scratchpad/classes/reviews/mc1a.md`; the decisions are the rows of
`plan.md` 3.1 that cite MC1a, MC1c and MB1. Read them first, then
`c3.md` section 1, MC1a and MC1b, `plan.md` 3.2 and 3.3, and `lang.md`
1.3, 2.10 and 4.6.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.

## What to fix and build

- `reviews/mc1a.md` 1 (a newer twin of a prefix place hides an older
  twin of a longer place: `Env::twin` stops with `None` there), 2
  (places convert and quote by the cell, its level, never by the value
  it holds; a place on a let-bound local quotes back to that local), 3
  (the class of a type holding `[T; n]` reads `n` at the instance), 4 (a
  twin field bound by a `match` branch is a twin, in evaluation,
  conversion and quoting), 5 (the printer hides only what the elaborator
  made: a twin argument at a call, a lend's twin printed bare as the
  source writes it, a `Place` binder the program wrote shown), 6 (an
  erased read at a large index is a value or stuck, never `TooDeep`), 7
  (the tests it lists).
- The notes of the review: `TermStore::flat_parts` keeps the variables
  of places, or its doc comment says it drops them and the kernel's
  `ending.rs` stops using it for self names; `lus_elab/src/roles.rs`
  `occurs` (N6) looks under `Array`, `Ref` and `Mut`.
- `Term::Place(PlaceId)`: a term of the prelude's `Place` that names a
  concrete place, with evaluation, conversion (structural, by the cell),
  quoting, zonking, printing and its typing in `check/typing.rs` (the
  place names a cell in scope); the kernel and the backend refuse it
  with their not-built arm until MK1a and MB2a.
- `Builtins.empty`, set where the other builtins are; `lus_elab/src/holes.rs`
  and the kernel's `arith.rs` read it instead of reading `Empty` off
  `Not`.
- `Term::Join`, `JoinData`, `CellPerm`, `ArrayPerm` and every support of
  them leave every crate (`lus_core`, `lus_elab`, `lus_kernel`,
  `lus_backend`, `lus_decide`): where the elaborator built them
  (`memory_path.rs`), it gives LUS9001 in the words of the language until
  ME1a; their tests go.

## Tests

One test per finding of the review, each failing before your fix;
`Term::Place` in `lus_core/tests/{eval,conv,print,typing}.rs`.
Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_core/src/{term,store,value,eval,conv,quote,zonk,print,class,signature,testing}.rs`,
`lus_core/src/check/typing.rs` for `Term::Place`, `lus_core/tests/*` for
these parts; the removal of the permission terms and the `Builtins.empty`
reads in every crate; `lus_elab/src/roles.rs` for N6. Nothing else.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15), in the order 1, 2, 4, `Term::Place`, 3, 5, 6, the notes,
`Builtins.empty`, the permissions out.
