# MB1: the backend's layouts

Your WP is `c4.md` MB1. Read `docs/scratchpad/classes/c4.md` sections B1
and MB1, `c3.md` section 1 (the representation the core now has: the
terms of 1.2 are in `lus_core/src/term.rs`), `plan.md` sections 3.2 and
3.3 and the rows MC1a, B1 and B3 of section 7, and `lang.md` 2.10, 4.6
and 5 (layouts, the niche).

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.
3. Known state: `compiler/check.sh` passes. The backend refuses the new
   terms with a not-built arm (`lower/leaves.rs`, `lower/types.rs`): you
   replace those arms for the type formers.

## What to build

Everything in `c4.md` MB1, on the core of MC1a:

- `leaves_of`/`lay_of` for `Ptr` with four arguments (one `Ptr` leaf; the
  fourth, a `Place`, is erased like any erased argument).
- `Array` is `Lay::Array` of its element; an array whose length is not
  closed at a local, a field or a tuple entry is LUS6002 "has no layout
  here: `count` runs; allocate it", as `lang.md` 8 words it.
- `Ref` and `Mut` are one `Ptr` leaf, or none for a type with no size (a
  token).
- `Str` behind a lend is one `Ptr` leaf; bare it has no layout
  (LUS6002).
- The niche of B1 keyed by the structure of the variant (`plan.md` 3.3,
  the last bullet: any variant whose one runtime leaf is a pointer).
- `TypeKeys` folds `Place` arguments like any erased argument.

## Tests

`lus_backend/tests/{leaves,layout}.rs` (and the unit tests of the files
you own): each type former's leaves and layout; the niche on
`Option(Ptr(T, id))`, `Option((p: Ptr, fact))`, `Option(ref T)`; LUS6002
on an array of a runtime length at a local and on a bare `Str`; two
`Ptr` of two identities are one instance. Take off the `#[ignore]` of
each test that waits for the layouts of cells and passes; report each
`LATER` entry that can go (rule 12). Acceptance: `compiler/check.sh`
passes.

## Owns

`lus_backend/src/lower/{leaves,types}.rs`, `lus_backend/src/layout.rs`,
`lus_backend/tests/{leaves,layout}.rs`, the backend snapshots that
change. Nothing else.

## Budget

About 350k tokens; this WP is small. Stop at rule 15 if it grows.
