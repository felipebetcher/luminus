# MC1f: the core's cells, as the kernel's

Your WP brings to the core (`lus_core`) the kernel's fixes of
`reviews/mk1c.md` where the core has the same hole. Read
`reviews/mk1c.md`, the rows MC1e, MK1f and review ME1a1c/ME1a1d/MC1e
of `plan.md` section 7, `c5.md` 3.1, `lang.md` 2.10 and 4.6. Read the
decisions, not the kernel's code: the two checkers are written apart
(`docs/scratchpad/compiler/m7.md` "Why a second checker").

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.
   Another one writes `lus_core/src/check/{lends,mod,usage}.rs`: do
   not touch them.

## What to build, in this order

For each, first write the case as a core term in a test and run it; fix
only what the core accepts wrongly, and report what it already refuses.

1. **Finding 3, the time of a stuck read**: `lus_core/src/eval.rs`
   (about l.350) leaves `Read(place)` stuck when the content is not
   full, and `conv.rs` (about l.862) equates two `Read`s or two `Val`s
   by the place alone. A stuck `Read` or `Val` names the twin it waited
   on; two convert only for the same cell under the same twin (or both
   under none). Cases: two reads of a cell with an unknown twin rebound
   between them, `Eq(a, b)` refused; a fact `Eq(read p.deref, 0)`
   carried past it, refused.
2. **Finding 2, the layout-relevant parameters**: a parameter that sizes
   an array outside a `Ptr` in a runtime field, directly or through a
   nested type, is compared (types by the layout, values by conversion
   or an `Eq` in scope). `Buf(8)` into `Buf(4)` refused; `Buf(4)` into
   `Buf(4)`, a length behind a `Ptr`, `Vec(items) -> Vec(set_nth(..))`
   accepted.
3. **Finding 6**: a field of class 0 by its type, with no `0` mark, is
   out of the layout.
4. **Finding 8**: a bound `Lt(nat(i), m)` with `m` decided equal to the
   length counts, if the core refuses it.

## Tests

`lus_core/tests/memory.rs`: one refusal and one accepted control per
item. Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples` gives no new error (15 LUS9001 today; paste the count).

## Owns

`lus_core/src/{eval,conv,value,quote,zonk}.rs`, `lus_core/src/check/typing.rs`,
`lus_core/tests/memory.rs`. Nothing else.

## Budget

About 200k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order above.
