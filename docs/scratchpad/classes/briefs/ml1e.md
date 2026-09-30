# ML1e: what a move frees, through a type's fields

Read the row ML1d of `plan.md` section 7, `reviews/mk2.md` 2 and
`lus_core/src/check/lends.rs` (`allocations`, `ctor_fields`).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build

1. Probe: a move of `b: Box(a)`, `Box = type (a: 0 Place) { Box(p:
   Ptr(u64, heap, a)) }`, while a reader of `b.p.deref` lives. If the
   core accepts it, `allocations` reads the runtime fields of each
   constructor under the arguments (with the same self-holding guard as
   citing), as `ctor_fields` does, not only the arguments.
2. `fix_cites` skips an evaluation error as `branch_values` does, or
   both report it: make them agree (sound either way; say which).

## Tests

`lus_core/tests/lends.rs`: a refusal and a control per item.

## Owns

`lus_core/src/check/lends.rs`, `lus_core/tests/lends.rs`. Nothing else.

## Budget

About 100k tokens, a hard limit.
