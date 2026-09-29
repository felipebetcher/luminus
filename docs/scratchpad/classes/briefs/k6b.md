# K6b: the kernel checks the end of defaults and declared types

Your WP closes the kernel's side of a soundness hole a review of
recursion found: `docs/scratchpad/classes/reviews/e4.md` finding 1. The
kernel's `ending.rs` walks the bodies of definitions only, so a loop
that never ends, written in a default (`Binder.default`) or in a
declared type (a forward declaration's type, an `extern`'s type, the
written type of a definition), is accepted by the kernel. Read the
finding, `c2.md` K6, `recursion.md` S5, and `lang.md` 2.8 and 2.14.

You build the kernel apart from the checker (`docs/scratchpad/compiler/m7.md`,
"Why a second checker"): do not read `lus_core/src/check/recursion.rs`
or `lus_elab`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Up to three agents share this machine (4 cores, 15 GB). Run every
   cargo command, `check.sh` included, with `export CARGO_BUILD_JOBS=2`
   in the same shell command.

## What to build

- The kernel's ending check walks every term of a definition that can
  hold a `Fix`: the body, every binder's default in every telescope (a
  function type's, a `type`'s parameters and constructors, a tuple
  type's), the declared type of a definition and of an `extern`, and the
  types of a `type`'s constructors. A `Fix` there is checked as one in a
  body is: structural on a written or inferred fuel, or `unbounded` where
  that is allowed. A `Fix` that is not structural there is refused with
  the kernel's `Why` for a recursion that does not go down.
- The refusal names where the `Fix` stood (a default of the binder `k`,
  the declared type of `g`).

## Tests

`lus_kernel/tests/ending.rs` and `refuse/`: hand-built core terms for a
non-ending loop in a default, in an `extern`'s declared type, in a
forward declaration's type, in a constructor's field type (each
refused), and a structural loop in each place (each accepted); the two
programs of the finding as source, once the checker refuses them too
(if the checker still accepts them in your worktree, a kernel test on
their core is enough). Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (20 LUS9001, 2 LUS2011,
1 LUS2013, 1 LUS2024; paste both).

## Owns

`lus_kernel/src/ending.rs`, and `lus_kernel/src/lib.rs` only where it
calls the ending check, `lus_kernel/tests/{ending,refuse/*}.rs` for these
cases. Nothing else.

## Budget

About 200k tokens; this WP is small.
