# MK1d: arrays as values in the kernel, and the bound before the read

Two decisions reach the kernel (rows ME1a1b, MC1e and MK1c of `plan.md`
section 7): a `List` term is a value of `Array(T, n)` when the number of
its elements converts with `n`, and a `Repeat` when its count does; and
the proof `Lt(nat(i), n)` of an index that runs is bound before the
statement, so one bound after it counts for nothing. Read those rows,
`lang.md` 2.10 ("Arrays") and 2.11. You build the kernel apart from the
checker (`docs/scratchpad/compiler/m7.md`, "Why a second checker"): do
not read `lus_core/src/check/*` or `lus_elab`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to build

- `cells::list_type` and the typing of `Repeat`: checked against
  `Array(T, n)`, the length decided as above; inferred, `List(T)` as
  today.
- A test pair in `tests/refuse/cells.rs`: a read of `p.deref[i]` whose
  proof `ib: 0 Lt(i, 4)` is bound by an erased `Let` right after the
  read is refused with `Why::Cell`; the same bound right before is
  accepted.

## Tests

`lus_kernel/tests/refuse/cells.rs`: an array literal of the right length
accepted and of the wrong length refused, for `List` and for `Repeat`;
the pair above. Acceptance: `compiler/check.sh` passes, and `lus check`
on `std` and `examples` reports no LUS7001 (paste it).

## Owns

`lus_kernel/src/cells.rs` and `typing.rs` for these, `lus_kernel/tests/refuse/cells.rs`.
Nothing else.

## Budget

About 100k tokens. If you launch an agent to build, write or fix, launch
it on Opus; a reviewer or a helper that searches runs on Sonnet; tell it
this rule.
