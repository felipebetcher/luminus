# K5d: a binding matched twice

`s = Nat.Succ(x); match s { .Zero { 0 } .Succ(p) { match s { .Zero { 1 }
.Succ(q) { q } } } }` is accepted by the checker and refused by the
kernel (LUS7001): the kernel defines the binding `s` as `.Succ(p)` with
a fresh `p` in the outer branch, so the inner hypothesis `Eq(Succ(x),
Succ(q))` does not hold of that `s`.

Decided: a binding is transparent (`lang.md` 2.7), so a scrutinee that
is a local bound to a value whose normal form is a constructor
application is that value. Its branch is not a new definition of the
local: the kernel unifies the pattern with the value, and the fields
are defined as its arguments (`p` is `x`). A binding whose value is
stuck, such as the binding with no name that a scrutinee which is not a
name becomes, is defined in each branch as today (the test
`a_scrutinee_bound_by_a_let_is_its_constructor_in_the_branch` stays).

Read `lang.md` 2.6 and 2.7, `c2.md` K5, and the row K5c of `plan.md`
section 7. You build the kernel apart from the checker
(`docs/scratchpad/compiler/m7.md`, "Why a second checker"): do not read
`lus_elab`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Up to three agents share this machine (4 cores, 15 GB). Run every
   cargo command, `check.sh` included, with `export CARGO_BUILD_JOBS=2`
   in the same shell command.

## Tests

The program above as a `holes/ok` case (with one hole before the
`match`, as the harness asks) accepted by the kernel; a unit test in
`lus_kernel/tests/matching.rs` for the binding matched twice, accepted,
and a wrong body refused with `Mismatch`. Acceptance: `compiler/check.sh`
passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_kernel/src/matching.rs`, `lus_kernel/src/typing.rs` only where the
fix needs it, `lus_kernel/tests/matching.rs`,
`compiler/tests/holes/ok/**` for the case you add. Nothing else.

## Budget

About 150k tokens; this WP is small.
