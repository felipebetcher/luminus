# Review of places and twins in the elaborator and the core

The WPs are ME1a1c (commit `ed83b9d`), ME1a1d (commit `79730b5`) and
the core's fixes MC1e (commit `def99b9`). Read the rows ME1a1, ME1a1b,
ME1a1c, ME1a1d and MC1e of `plan.md` section 7, `reviews/me1a1.md` and
`reviews/mk1a.md` (the decisions these WPs owed), `c5.md` 3.1,
`lang.md` 2.10 and 2.11.

Look hardest at:

- twins through blocks, `match` scrutinees and branches, loops: can a
  stale twin still reach a statement that reads the cell (a nested
  block in a branch, a block used as a call argument, a `match` whose
  scrutinee writes, a loop body, a lambda body, which is owed)?
- LUS4005 on a field write: a record cell `.Uninit` in part, an array
  of records, a record behind two pointers.
- the bound of an index that runs: can a read, write or lend with an
  index reach the core with no `Lt(nat(i), n)` in scope, and does the
  core refuse it then?
- the core's side of `reviews/mk1a.md` 1 to 9 and of `reviews/mk1c.md`
  1 to 4 (a `1` item in `[e; n]`, a layout-relevant value parameter, a
  stuck read with no time, a twin through a `Ptr` into `static`): which
  of these does the core let through?
- a program the checkers accept that proves `Empty` or a false `Eq`
  about a cell.

Write cases as `.lus` programs and run them with `lus check` (the tests
of `lus_elab/tests/elab_cells.rs` show the cut-down `std` they need),
and as core terms where the elaborator stands in the way.
