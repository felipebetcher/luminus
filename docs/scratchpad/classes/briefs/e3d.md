# E3d: a decided hole under a branch that defined a local

The kernel refuses (LUS7001, `Mismatch`, at the definition) every hole
in a branch whose index unification defined a variable of the context.
`closed_goal` in `lus_elab/src/holes.rs` writes the goal of a decided
hole as a closed `Pi` over the site's locals, typed from `scope.types`
quoted `Folded`, without the definitions the branch made. A hypothesis
such as `Eq(Vect(n), v, .VCons(x, t, k = k))` is then ill-typed with `n`
a plain binder, and the kernel's `decided_goal` rightly refuses it. The
same bug blocks `absurd()` and `cast(.., _)` in a dead branch.

Read `lang.md` 2.6 (the hypotheses of a branch, a name refined in the
whole context) and section 3 (a decided hole), `c2.md` E3b and K5, and
the row K5c of `plan.md` section 7.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Up to three agents share this machine (4 cores, 15 GB). Run every
   cargo command, `check.sh` included, with `export CARGO_BUILD_JOBS=2`
   in the same shell command.

## What to build (decided)

The closed goal of a decided hole is written this way:

- the goal and every hypothesis it reads are quoted with every
  definition a branch made unfolded: `n` is read as `.Succ(k)` where the
  branch of `match v` made it so;
- the binders are the locals the goal and those hypotheses mention,
  transitively through the types of the binders kept, each type quoted
  with the same definitions unfolded; a local that a branch defined is
  no binder, since nothing mentions it any more;
- the binders stand in the order of the scope where that order has
  every type mention only earlier binders, and otherwise in a
  topological order of those mentions, which exists because a branch's
  definitions come from a unification with an occurs check; the
  `Decided` term is applied to the kept locals in that same order;
- nothing changes for a hole whose branch defined nothing.

The kernel is not edited: it types the closed goal in the empty context
as it does today, and at the site the definitions make the application
convert.

## Tests

`holes/ok` cases: a hole `fact: Lt(k, n) = _;` in the `.LeStep` branch of
`match le` with `le: Le(m, n)`; a hole in the `.VCons` branch of `match
v` with `v: Vect(n)` whose goal mentions `n`; `absurd()` in a dead
branch (`match v { .VNil { .VNil } .VCons(x, t) { match n { .Zero {
absurd() } .Succ(m) { v } } } }` with the result `Vect(n)`); a hole in a
branch that defined nothing, unchanged. Each passes the kernel. A unit
test in `lus_elab` for the order of the binders when the scope's order
does not hold. Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (20 LUS9001, 2 LUS2011,
1 LUS2013, 1 LUS2024; paste both).

## Owns

`lus_elab/src/holes.rs` for `closed_goal` and what it calls,
`lus_elab/tests/*` for the unit test, `compiler/tests/holes/ok/**` for
the cases you add. Nothing else.

## Budget

About 250k tokens.
