# ME1b: the content discipline and lend typing in the elaborator

Your WP is ME1b of `c3.md` with `c5.md` 3.2's ME1b item, and the
elaborator's side of `reviews/contents.md` (1, 2, 8, 11). Read `c3.md`
1.4, 1.5 and ME1b, `c5.md` 3.1 and 3.2, `reviews/contents.md`,
`places.md` P2, P5, P8 to P10, the rows ME1a1 to ME1a3, MC3, MC5, MK4,
MK5 of `plan.md` section 7, and `lang.md` 2.6, 2.10, 2.14, 4.2 and 4.6.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.
   Another agent writes `lus_core/src/check/{contents,mod}.rs`,
   `lus_elab/tests/elab_cells.rs` and `lus_elab/src/passes.rs`; another
   writes `lus_kernel/**`: do not touch them.

## What to build, in this order

1. **The loop carries** (`reviews/contents.md` 1 and 8): a change a loop
   body makes anywhere, nested blocks and branches included, is carried;
   a cell full at the entry and at every `self` is carried as its value,
   a loop state `v: 0 T` with `twin_of` the cell (`c5.md` 3.1).
2. **A pattern on a lend**: on `ref` and on `mut`, `match ref`/`match
   mut`, `= ref path else`, `as` on a lent scrutinee (`lang.md` 2.10 "A
   pattern on a lend", `c3.md` 1.5); the four LUS9001 at `vec.lus`.
3. **A field moved out of a cell and the record forget** (`c3.md` 1.1
   and 1.4, `lang.md` 2.10): the fields moved out one by one, each
   `.Uninit`, written back by `place = .Ctor(..)`; a record forgotten
   field by field; `chain.lus:96`, `reviews/contents.md` 11 (the
   `alloc` example of `lang.md` 2.10).
4. **Allocation identities** as `c5.md` 3.1 decides.
5. **The rest of `lus check` on `std` and `examples`** (row ME1a3):
   `vec.lus:69` (`Read(Proj)` against `Proj(Read)`), `vec.lus:90` (facts
   in a lent record's fields as hypotheses), `chain.lus:71` (the order a
   binder given by name is checked in), `vec.lus:55,284`,
   `binary_search.lus:165`, `binary_search.lus:138` (LUS2020 on
   `abort(host, status = 1)`); the fuelled path of `loops.rs` with
   writers; a local given `mut x` rebound to the hidden value `v`.
6. `c3.md` ME1b's own list: LUS4005 to LUS4008 with MD1's oracle,
   LUS4009, LUS4015, LUS4016, `Ptr(T, stack)` LUS4013, `alloca` in a loop
   LUS4014, `vec.set` as written.

## Tests and acceptance

`lus_elab/tests/{elab_contents,elab_lends_types}.rs` and `check/fail`,
`holes/ok` fixtures as `c3.md` ME1b lists (the `cells_*` drafts of
`drafts/me1a1d/` and of the row ME1a2 among them); `compiler/check.sh`
passes; `lus check` on `std` and `examples`: paste what is left, each
error named by what it waits for.

## Owns

`lus_elab/**` except `tests/elab_cells.rs` and `src/passes.rs`;
`compiler/tests/{holes,elab,check}/**` for its fixtures (not
`check/fail/cells_*` of another agent), and the `LATER`/`WAITS` entries
a case it makes pass leaves (say which). Nothing else.
