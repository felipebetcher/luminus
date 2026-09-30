# MK3: the kernel's parity round for lends and cells

The core took fixes the kernel may not have. Read the rows ML1b, ML1c,
ML1d, ML1e, MC1f, MK1b2, MK2d, MK2e, MK2f of `plan.md` section 7,
`reviews/lends2.md`, `lang.md` 2.10, 4.2 and 4.6, and
`docs/scratchpad/compiler/m7.md` "Why a second checker" (read the
decisions in the rows, not the core's code).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build

1. For each decision in the core's rows above, write its case as a
   kernel term and run it; fix what the kernel gets wrong. At least:
   a type stuck on a variable cites what it names without unfolding
   (and a local recursive type function naming an outer cell);
   evaluated arguments and fields hold their lends until the call; a
   chain of lends at depth 2 and 3; a move of `Box(a)` with a `Ptr` in a
   field frees `a`; LUS4009 for a `Read` argument beside a `mut` of the
   same cell.
2. From the row MK1b2: the frame check (`Why::Frame`) for a tail call to
   another definition of the same cycle; and make the mutants corpus
   test (`every_mutant_that_breaks_a_rule_is_refused`) finish in under a
   minute, or say why it cannot.
3. Report every case where the kernel and the core still disagree.

## Tests

`lus_kernel/tests/refuse/{lends,contents}.rs`: a refusal and a control
per item fixed; a test per item already right.

## Owns

`lus_kernel/src/**`, `lus_kernel/tests/**`. Nothing else.
