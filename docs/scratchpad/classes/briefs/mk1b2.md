# MK1b2: the kernel's content discipline, finished

MK1b (`briefs/mk1b.md`, read it whole) stopped at its budget with
`check.sh` failing. Its staged work is in the worktree
`/home/user/luminus/.claude/worktrees/agent-acb058dc11f22c12b`. Its
report is summed up below; read `lus_kernel/src/contents.rs` whole.

Built: `contents.rs`, a forward pass after the rule of lends, with
`Why::Twin` and `Why::Content`: a twin `Let` only as its operation
prescribes (write, `1` read, `update`, record with a field replaced,
re-key, local array's first twin, forget of a `Many` content, the field
of a block's, `match`'s or loop's tuple checked at every exit); a
runtime read needs the content full (computes to `.Init`, or one `Eq`
in scope); a write to a `One` cell needs `.Uninit`, a field write a full
record; the three mutants. Not built: items 3 and 4.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree,
   then `sh docs/scratchpad/classes/briefs/take.sh
   /home/user/luminus/.claude/worktrees/agent-acb058dc11f22c12b` to take
   MK1b's staged work into it.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **The five tests of `tests/refuse/cells.rs` it breaks**
   (`a_fact_of_a_read_holds_of_a_read_under_the_same_twin`,
   `a_read_of_a_cell_after_a_write_of_another_type_has_the_type_written`,
   `a_twin_of_a_cell_behind_a_pointer_into_the_heap_passes`,
   `a_twin_under_an_index_decided_apart_passes`,
   `two_reads_of_a_cell_under_one_twin_are_one_value`): each tests a
   rule of `cells.rs`, not of contents; rebuild each so its twins are
   lawful (a write before, or a fact `Eq(t, .Init(v))` in scope) and it
   still tests what its name says. The "write of another type" one:
   find whether the refusal is false, and fix the pass if it is.
2. **The ignored false refusal**: `mut p.item = n; known: Eq(p.item, n)
   = .Refl` refused with `Twin` (the record with the field replaced does
   not convert with the elaborator's). Find the cause; fix it.
3. **Reads in erased positions** are not moves: track positions, so an
   erased read of a `1` content owes no `.Uninit` rebind.
4. **Item 3**: at `}` of a body and at `free`, a cell's content
   `.Uninit` or of class `Many`; a forget only on a `Many` cell.
5. **Item 4**: a `Ptr(T, stack)` does not leave its frame.
6. `tests/refuse/contents.rs` and its entry in `tests/refuse/main.rs`.
7. MK1b saw `lus check` hang on some runs, and once disagree with the
   test harness on one program. Try to reproduce it (the same program
   twenty times); report what you find, fix it only if it is in your
   files.

## Tests and acceptance

A refusal and a control per item. `compiler/check.sh` passes; `lus
check` on `std` and `examples` gives no new error (15 LUS9001).

## Owns

`lus_kernel/src/contents.rs`, `lus_kernel/src/lib.rs` for the hook and
`Why`s, `lus_kernel/tests/{contents,mutants}.rs`,
`lus_kernel/tests/refuse/{contents,cells,main}.rs`. Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
