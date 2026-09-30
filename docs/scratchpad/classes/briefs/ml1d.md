# ML1d: the core's lends, against the review of both checkers

Fix `reviews/lends2.md` 1, 3, 2, 5 and 6 in
`lus_core/src/check/lends.rs`, in that order, as their decisions say.
Read `reviews/lends2.md`, the rows ML1b, ML1c, MK2d, MK2e of `plan.md`
section 7, `lang.md` 2.10 and 4.6. The reviewer's core probes
(`core1.rs`, `core4.rs`, `core6.rs`, `core7.rs`, `core11.rs`,
`core12.rs`) are in the path the review gives.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## Tests

`lus_core/tests/lends.rs`: a refusal and a control per item, and the
kernel's `a_chain_of_writers_lent_on_used_in_turn_passes` as a core
test. Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples` gives no new error.

## Owns

`lus_core/src/check/lends.rs`, `lus_core/tests/lends.rs`. Nothing else.

## Budget

About 200k tokens, a hard limit.

## Also, after the review's items

From the row ML1c: a local recursive type function (a `Fix` in a type)
that names an outer local's cell directly cites that cell (read the
places its body names, not only its environment's values); `term_place`
cites a stuck `match` of places by its branches without unfolding, as a
stuck type does.
