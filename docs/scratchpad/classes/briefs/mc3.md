# MC3: the core's content discipline

The kernel has its content discipline (`lus_kernel/src/contents.rs`,
rows MK1b and MK1b2 of `plan.md` section 7); the core does not: a
runtime read of a `.Uninit` cell is accepted by the core today (row
ME1a1i). Build the core's own, apart from the kernel's (read the rows'
decisions, not the kernel's code: `docs/scratchpad/compiler/m7.md` "Why
a second checker"). Read `c3.md` 1.1 and 1.4, `c5.md` 3.1, `reviews/mk1c.md`,
the rows MC1a to MC1f, MK1b, MK1b2, ME1a1d to ME1a1j, `lang.md` 2.10
and 4.2, and `lus_core/src/check/` (`mod.rs`, `usage.rs`, `lends.rs`
show how a pass is hooked).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.
   Another agent edits `lus_elab/**` and `lus_core/src/check/closed.rs`:
   do not touch them.

## What to build

`lus_core/src/check/contents.rs`, a pass over each body in order with
the twins in scope, hooked in `check/mod.rs`, with the errors of
`lang.md` 6:

1. A twin bound again only to what the operation beside it prescribes
   (the list of row MK1b2: a write, a `1` read, `update`, a record with a
   field replaced, a re-key, a local array's first twin, the forget of a
   `*` content, a field of a block's, `match`'s or loop's tuple checked
   at its exits, a parameter's twin as its signature states).
2. A runtime read needs the content full, decided by 3.2 over the facts
   in scope (`lus_decide`'s `full`), LUS4005 otherwise; erased positions
   run nothing; a write over a full `1` cell refused (LUS4005 wording of
   `lang.md` 6); a field write needs the record full.
3. At `}` of a body and at `free`, a twinned cell `.Uninit` or `*`
   (LUS4006); a forget only on `*`.
4. A `Ptr(T, stack)` does not leave its frame (LUS4013).

## Tests

`lus_core/tests/contents.rs` (new): a refusal and a control per item,
as core terms; and `compiler/tests/check/fail/cells_*` programs for
what the elaborator makes today without lends (a read after a move, a
cell that dies full). Acceptance: `compiler/check.sh` passes; `lus
check` on `std` and `examples` gives no new error (15 LUS9001).

## Owns

`lus_core/src/check/contents.rs` (new), `lus_core/src/check/mod.rs` for
the hook and codes, `lus_core/tests/contents.rs`,
`compiler/tests/check/fail/cells_*`, and `lus_elab/src/passes.rs` only
to map a new code if the build needs it. Nothing else.
