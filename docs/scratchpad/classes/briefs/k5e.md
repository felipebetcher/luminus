# K5e: the kernel unifies a pattern with a binding's value only

A fix of the kernel's `match` (row K5d of `plan.md` section 7) unifies
the pattern of a branch with the value of the scrutinee when that value
is a constructor application, so that a binding matched twice is its
value (`lang.md` 2.7). The condition catches more than a binding: a name
an enclosing branch refined reduces to a constructor too, and there it
defines the fields, which `lang.md` 2.6 does not. In
`match v { .VCons(x, t) { match n { .Zero { absurd() } .Succ(m) { v } } } }`
with `v: Vect(n)`, `n` is `.Succ(k)`; the kernel defines `m := k`, the
checker keeps `m` free with the hypothesis `Eq(Succ(k), Succ(m))`, and a
decided hole's certificate is refused (LUS7001).

Decided: the unification applies to a scrutinee that is a local bound by
a binding (a `let` of the context) whose value is a constructor
application or a tuple. A name a branch refined keeps what 0c25c1e gave
it: nothing is defined again, and the fields stay free. The same
unification, for a let-bound tuple (`t = (a, b); match t { (x, y) { .. }
}`), ties `x` to `a` and `y` to `b` (owed by K5d).

Read `lang.md` 2.6 and 2.7, and the rows K5c and K5d of `plan.md`
section 7. You build the kernel apart from the checker
(`docs/scratchpad/compiler/m7.md`, "Why a second checker"): do not read
`lus_elab`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## Tests

The program above as a `holes/ok` case, with its own `Vect`, `same =
function (n: Nat, v: Vect(n)) -> Vect(n)` and `.VNil { .VNil }` for the
first branch of `match v`, accepted by the kernel; the let-bound tuple
in `lus_kernel/tests/matching.rs`, accepted where the body needs `x = a`
and refused where it needs `x = b`; `a_binding_matched_twice` and every
existing test still pass. Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (paste both).

## Owns

`lus_kernel/src/matching.rs`, `lus_kernel/tests/matching.rs`,
`compiler/tests/holes/ok/**` for the case you add. Nothing else.

## Budget

About 120k tokens; this WP is small.
