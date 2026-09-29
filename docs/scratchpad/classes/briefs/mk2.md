# MK2: the kernel's lends

Your WP is MK2 of `c3.md`, read with `c5.md` section 3.2: the rule of
lends of `lang.md` 4.6 as a refusal in the kernel. You build it apart
from the checker's pass (`docs/scratchpad/compiler/m7.md`, "Why a second
checker"): do not read `lus_core/src/check/lends.rs` or `lus_elab`. The
rule comes from `lang.md` 4.6 ("Alive", "The rule", "Loops and threads")
and 2.7, and `places.md` P7.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to build

`lus_kernel/src/lends.rs`, called where the kernel checks a definition:
alive on a path to the last runtime mention; a type cites every cell a
`Ref`/`Mut` in it names and every cell the types of the variables it
mentions cite, transitively; while a live value cites a cell, no one
else writes, moves, consumes or frees it or an overlapping cell, nor
reads it while the value is a writer; overlap by prefix, `x[i]` and
`x[j]` apart only by a `Decided` term or a proof in scope; a loop is one
statement; a lend of a local that outlives it is refused. Each refusal
is a `Why` of its own. `mutants.rs` gains `WriteUnderLend`: a program
whose write under a live reader is accepted once the checker's pass is
skipped, which the kernel must refuse.

## Tests

`lus_kernel/tests/{lends,refuse/lends}.rs`: one accept and one refuse
per rule, on hand-built core terms; the mutant. Acceptance:
`compiler/check.sh` passes, and `lus check` on `std` and `examples`
reports no LUS7001 the report does not explain (paste it).

## Owns

`lus_kernel/src/lends.rs` (new), `lus_kernel/src/lib.rs` where it calls
it, `lus_kernel/tests/{lends,refuse/lends,mutants}.rs`. Nothing else.

## Budget

About 250k tokens.
