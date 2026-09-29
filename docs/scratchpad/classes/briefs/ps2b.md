# PS2b: the swap to the spelling of places

Your WP is PS2b of `docs/scratchpad/classes/c5.md`: the one WP of its
wave. The parser reads both spellings (PS1) and the elaborator gives the
new ones the meaning of the old (PS2a). You take the old spellings out,
move the library text of `places.md` into `std/` and `examples/`, and
keep every harness honest about what now waits. Read `c5.md` whole,
`places.md`, `c1.md` S4 (the swap before this one, the model of this
WP), `lang.md` 2.1, 2.7 and 2.10, and the rows PS1 and PS2a of `plan.md`
section 7.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. You are the only agent building. Run cargo with
   `export CARGO_BUILD_JOBS=4`.

## What to do

`c5.md` PS2b, items 1 to 6:

1. `lus_syntax`: every old form marked "the old spelling, read until the
   library moves" goes; `Pat::Path`, `Step` and `Expr::Mut.to` go; a path
   at the head of a binding, `x.f = e;`, is LUS0001 "a path is not a
   pattern: a write is `mut x.f = e`"; a mark before `[`, `ref`, `mut` or
   `const` is no mark.
2. `lus_elab`: the old readings go (a lend type from a `ref`/`mut` prefix
   on a binder's type, a key from `const T` on a binder, `.val`, `[T; n]`
   as a type, a path pattern write); `x = e;` with `x` in scope is
   LUS2032, "`x` already exists: write `mut x = e`" (`lang.md` 2.7); a
   write in a branch that the block reads after the `match` is LUS9001 "a
   write in a branch that reaches the block is not built yet". A tuple
   value or pattern of one field is written by name whatever the class
   of the field (`places.md` P17): `(x = n)` with `n: Nat` is accepted
   (LUS2020 today, since an erased callee takes its arguments by
   position).
3. P18: `Cell`, `cells`, `cell_at`, `cell_at_*` are `Content`,
   `contents`, `content_at`, `content_at_*` in every crate, `Builtins`
   included; "cell" in names and comments of the code names the place
   only (`lang.md` 2.10). Test programs that name the old words go on
   the `LATER` lists of item 5 if the respelling of item 5 does not
   reach them.
4. `docs/scratchpad/classes/lib/std/*` replaces `std/*`, and
   `lib/examples/*` replaces `examples/*`; `lib/` is deleted. A file of
   `std/` that `lib/std/` has not (`rc.lus` and `pool.lus` went at the
   first swap) stays deleted.
5. Every harness keeps its `LATER` list. A fixture or a test that the
   swap breaks, and that a respelling fixes, goes on its list with the
   comment "waits for its program respelled"; one that a later feature
   owes names it (`// waits for lends that name their cell (lang.md
   4.6)`). Do not respell fixtures: two agents do it after you, from
   these lists.
6. The `.ast` snapshots of `std/` and `examples/` and the
   `compiler/tests/elab/dump` snapshots regenerated, and read.

## Tests

The parser's tests of the old forms become tests that refuse them with
the new messages; LUS2032 and the new LUS9001 each get an `elab/fail`
case in the new spelling. Acceptance: `compiler/check.sh` passes; every
`.lus` of `std/` and `examples/` parses with no error; `cargo run -q -p
lus_cli -- check --root std=../std --root examples=../examples ../std
../examples` from `compiler/` reports LUS9001 and errors your report
explains one by one, never a panic (paste it).

## Owns

`compiler/crates/**` for items 1 to 3 and 5, `std/`, `examples/`,
`docs/scratchpad/classes/lib/` (to delete it), the snapshots of item 6,
and the `LATER` lists. Nothing else: no fixture is respelled here.

## Budget

About 300k tokens. If you will not finish, stop where `check.sh` passes,
in the order 4 with 5 (the library moved and the harnesses honest), 1,
2, 3, 6.
