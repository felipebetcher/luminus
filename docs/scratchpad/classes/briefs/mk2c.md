# MK2c: the rest of the kernel's lends

Your WP finishes the kernel's rule of lends (`lus_kernel/src/lends.rs`,
rows MK2 and MK2b of `plan.md` section 7, `reviews/mk2.md` "Weaker, not
probed"). Read those, `lang.md` 4.6 whole ("The body", "`Mut e -> U`",
"A lend stored in a value", "A lend into the same value") and 2.10 ("A
type that holds a lend"), and `places.md` P8 to P10. You build the
kernel apart from the checker (`docs/scratchpad/compiler/m7.md`): do not
read `lus_core/src/check/*` or `lus_elab`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **A move frees every cell reachable through the `Ptr`s it holds**,
   pointees of pointees included: `Ptr(Ptr(T))` moved while a reader of
   `p.deref.deref` lives is `LendFree` (row MK2b).
2. **A reader is not a writer** (LUS4010, `lang.md` 4.6 "The body"): a
   write, a move out, or a consumption through a variable of type `Ref
   e` refuses; the `via` skip of `access` applies to writers only.
3. **A `Mut` is unique in the pass** too: used whole at most once
   (stored, returned or passed on), any number of times through its
   paths.
4. **Citing through a type's fields**: a value of a `type` whose fields
   hold a lend cites what the field types name under its arguments
   (`Collector::value` on a `TypeCon`), and a tuple type's dependent lend
   field cites the cell its earlier fields name, not a fresh one
   (`Collector::telescope`).
5. **A lend into the same value** (P10): a field that lends a cell an
   earlier field owns behind a `Ptr` is allowed, the record moves whole;
   a field that lends a cell held inline by an earlier field is
   `LendScope`.
6. **The promise of a `Mut e -> U`** (LUS4011, `lang.md` 4.6): where the
   lend ends (the `}` of a parameter, the last mention of a local
   writer, where a value that holds it is taken apart), the cell's twin
   holds a `U`; otherwise a refusal with its own `Why`.

## Tests

`lus_kernel/tests/refuse/lends.rs`: one refusal with its `Why` and an
accepted control per item. Acceptance: `compiler/check.sh` passes, and
`lus check` on `std` and `examples` reports no LUS7001 (paste it).

## Owns

`lus_kernel/src/lends.rs`, `lus_kernel/src/lib.rs` for new `Why`s,
`lus_kernel/tests/{lends,refuse/lends}.rs`. Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above. If you
launch an agent to build, write or fix, launch it on Opus; a reviewer or
a helper that searches runs on Sonnet; tell it this rule.
