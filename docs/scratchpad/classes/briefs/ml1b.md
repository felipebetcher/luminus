# ML1b: the core's lends pass, fixed and finished

Your WP fixes `reviews/ml1.md` and builds what the row ML1 of `plan.md`
section 7 owes, in `lus_core/src/check/lends.rs`. Read
`reviews/ml1.md`, the rows ML1, MK2, MK2b, MK2c, `reviews/mk2.md`,
`c5.md` 3.2, `lang.md` 2.10 and 4.6, and `lends.rs` whole. The
reviewer's probes are in the path `reviews/ml1.md` gives: start from
them.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. `reviews/ml1.md` 2, 1, 3, 4, 5, 6, each with its tests (finding 7).
2. From the row ML1: citing through the runtime fields of a type's
   constructors, parameters and earlier fields mapped back to their
   cells (P10: a field that lends a cell an earlier inline field holds
   is LUS4013, unless the record's cell is behind a `Ptr`); a runtime
   variable in an erased argument of a call is no runtime mention;
   LUS4010 for storing or freeing the cell of a `mut` parameter.
3. `reviews/ml1.md` 8.

LUS4011 is not yours: it needs the `mut` parameter's exit twin, which
the elaborator does not make yet.

## Tests

`lus_core/tests/lends.rs`: one refusal and one accepted control per
item. Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples` gives no new error (15 LUS9001 today; paste the count).

## Owns

`lus_core/src/check/lends.rs`, `lus_core/src/check/mod.rs` for new
codes or messages, `lus_core/tests/lends.rs`. Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
