# MC5b: the core's content discipline, taken onto the branch

MC5 (`briefs/mc5.md`) built `reviews/contents.md` 1, 2, 5, 7, 8, 9 in
the core, but its tree fails `check.sh` (8 tests of
`lus_elab/tests/elab_cells.rs` return a `Ptr` whose cell is empty with
no result stating it, now LUS4005 by finding 2; the kernel's `LOOP`
case) and it was cut before ME1a3 and MK5 landed. Its staged work is in
`/home/user/luminus/.claude/worktrees/agent-a289422b9e1f5dc7b`. Read its
report summed up in the row MC5 of `plan.md` section 7 once written,
`reviews/contents.md`, the rows ME1a3 and MK5, and `c5.md` 3.1 (the
new items "Allocation identities", "A writer's content at the end", "A
cell carried through a loop as its value").

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree,
   then `sh docs/scratchpad/classes/briefs/take.sh
   /home/user/luminus/.claude/worktrees/agent-a289422b9e1f5dc7b`; resolve
   the conflicts with ME1a3's edits of `contents.rs` (out twins as
   operations, `lent_root`, `runs_anyway`) keeping both.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build

1. Finding 8's shape as decided: a loop state `v: 0 T` whose binder has
   `twin_of` the cell stands for `.Init(v)` (the kernel's shape), in
   place of MC5's `.Init(v)` `Let` at the top of the body.
2. The 8 `elab_cells.rs` tests: each program is changed so it is lawful
   and still tests what its name says (state the content in the result,
   or free or keep the pointer), not the expectation.
3. LUS4011 for a writer left empty (finding 5), with its `CheckCode`
   variant and its line in `lus_elab/src/passes.rs` `code_of`; LUS4005
   stays for a pointer given back empty, with its own message ("the
   caller reads it as full").
4. The row MC5's hole: a `Ptr` whose cell is empty, stored into memory
   or a constructor field that states nothing, later read back as full.

## Tests and acceptance

`lus_core/tests/contents.rs`; `compiler/check.sh` passes; `lus check`
on `std` and `examples` gives no new error.

## Owns

`lus_core/src/check/{contents,mod}.rs`, `lus_core/tests/contents.rs`,
`lus_elab/tests/elab_cells.rs`, `lus_elab/src/passes.rs` for the code,
`compiler/tests/check/fail/cells_*`. Nothing else.
