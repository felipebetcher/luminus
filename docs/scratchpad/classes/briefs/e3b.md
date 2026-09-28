# E3b: branch hypotheses in the elaborator and the passes, with the kernel's `match` (K5)

Your WP is `c2.md` E3b. You also land K5, the kernel's `match`, which is
already written and waits as a patch: the two cannot be separated, because
K5's kernel requires the `Eq` hypothesis of every branch, which only E3b
builds. Read `docs/scratchpad/classes/c2.md` sections E3a, E3b and K5,
`plan.md` section 3.1 (the core decisions on `BranchData.hypotheses` and on
the certificate of `Empty`) and section 7 (the rows K5, E3a, E1a and E5),
and `lang.md` 2.6 ("The hypothesis of a branch", the stuck unification),
2.7 (a binding with a pattern), 3.1 (`Empty`, what a hole reads) and 3.2.

## Start

1. `git merge --ff-only main` in your worktree (it was cut from `origin/main`;
   `main` is ahead). Confirm `git log -1` is `57c01c1` or later.
2. `git apply --index --3way docs/scratchpad/classes/briefs/k5.patch`.
   It applies cleanly on `57c01c1` (16 files under `lus_kernel`). Read the
   kernel's `matching.rs` after it: the function `hypotheses` says exactly
   what a branch owes, and `ctor_branch`, `tuple_match` and the stuck case
   say which `Owed` each kind of branch gets. This is the contract you build
   against.
3. Known state after the patch, before your work: `cargo test -p lus_kernel`
   passes except `a_pattern_binds_closed_names_from_a_closed_value_only`
   (`lus_kernel/tests/strict.rs:1057`, expects `None`, gets `Some(Malformed)`):
   the test was written before K5 and E5 met. Decide which side is right from
   `lang.md` 2.6 and 2.7 and fix the test or the kernel; report which. The
   holes harness (`lus_cli/tests/holes.rs`, `every_case_of_ok_checks`) fails
   on every `match` of the prelude with LUS7001 because the elaborator
   leaves `BranchData.hypotheses` empty. That is what you fix.

## What to build

- `lus_elab/src/matching.rs` builds the telescope of every branch (today
  `add_telescope(&[])` at two places, the `match` and the binding with a
  pattern). Each binder is erased (class `Zero`, no definition), typed:
  - a constructor branch whose unification solved every equation: one
    binder `Eq(T, e, .C(fields))`, `T` the scrutinee's type under the
    refinement, `e` the scrutinee as the branch reads it (the kernel accepts
    it as the value it had or as the name refined; pick the one the
    elaborator has at hand and say which in a comment), the fields the
    binders of the branch by level;
  - a branch whose unification stopped: one binder per open equation, the
    stuck one and every one after it, in order, `Eq(I, left, right)` with
    `I` the type of the index; no `Eq(e, .C(fields))` there; the scrutinee is
    not refined and the motive stands at the scrutinee (`lang.md` 2.6);
  - a tuple branch: one binder `Eq(T, e, (fields))`;
  - a catch-all branch: none.
  The hypothesis has no name the program can write: its origin is
  `Anonymous::Branch(loc)` of `lus_elab/src/hypotheses.rs` (H1 made it), so
  that LUS3001 lists it as "the hypothesis of the branch `.Succ(n)` at line
  30". A field matched by `_` or left out already has a name the program
  cannot write (E3a); the hypothesis mentions it.
- The body of the branch stands under the fields and then under the
  hypotheses. Every reader of a branch body must push them: in `lus_elab`
  (`ctx.rs`, `matching.rs`, `block.rs`, `hoist.rs`, `loops.rs`, `dump.rs`,
  `holes.rs`, `hypotheses.rs`, `unify/rename.rs`, `print.rs`), in `lus_core`
  (`eval.rs`, `quote.rs`, `zonk.rs`, `print.rs`, `strict.rs` and every
  `check/*.rs`: `typing` types them and pushes them erased, `usage`/`count`
  count them at `Zero`, `recursion`, `ends`, `positivity`, `erased`,
  `closed`, `nosize`, `memory` walk them like erased fields), in
  `lus_decide` (`closure.rs`, `omega.rs`, `proof.rs`) and in `lus_backend`
  (`lower/erase.rs`, `lower/body.rs`, `lower/types.rs`, `lower/externs.rs`,
  `llvm/memory.rs`: a hypothesis is erased, so the backend skips it but
  must count the binder when it indexes levels). Grep `hypotheses` and
  `branches` in each crate: some readers already walk the telescope (K1 and
  K2b left the field), some ignore it. Do not trust the list above; check.
- `Empty`: the goal of `absurd()` (`std/prelude.lus:35`, `match e { }` on
  `e: Empty`) is decided from the hypotheses alone. `lus_decide` gets the
  goal form `Empty` (the certificate of 3.1 with no goal component, a
  refutation of the hypotheses, the same `Certificate` type; the
  counterexample is a model of them). `lus_elab/src/holes.rs` reads the
  hypotheses of the branch into the hole's hypotheses like any erased local
  in scope (the `Hypothesis` list of `hypotheses.rs`). The kernel side of the
  certificate is in the K5 patch (`lus_kernel/src/ending.rs` and
  `matching.rs`, tests `evidence.rs`): match its format.
- The hole of an `Eq` goal in a branch reads the branch's hypothesis too:
  3.2's congruence closure sees `Eq(e, .C(fields))`.

## Tests

- `compiler/tests/holes/ok/a_binding_whose_index_is_a_stuck_call` and
  `an_index_that_is_a_stuck_call` exist and are in the `LATER` list of
  `lus_cli/tests/holes.rs` under `E3b`. Make them pass; do not edit the
  `LATER` list (rule 12): report the entries to remove.
- Add one `holes/ok` program with `absurd()` in a refuted branch and one
  `holes/fail` program where `absurd()` stands in a branch the hypotheses
  do not refute (LUS3001 naming "the hypothesis of the branch ... at line
  N"). Bless with `LUS_BLESS=1`.
- `lus_core/tests/{index_unify,typing}.rs` for the walked telescope (a body
  that mentions a hypothesis by level types; usage counts it at `Zero`).
- The `elab/fail` cases tagged for E3a in `plan.md` section 7 that "pass
  once respelled" are E2's, not yours. `LUS3001 at cell_at_update_other`
  (E1a's row) is yours: find the case, make it pass or report why not.
- Acceptance: `compiler/check.sh` passes with the K5 patch in. Then, from
  `compiler/`, `cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
  must report the same set as before your work: 20 LUS9001, 2 LUS2011,
  1 LUS2024, 1 LUS2013, nothing else, and in particular no LUS7001 (the
  kernel accepts every `match` of the library). Paste the counts.

## Owns

`lus_elab/src/{matching,hypotheses,holes,ctx,block,hoist,loops,dump,print}.rs`
and `unify/rename.rs` for the branch parts; `lus_core/src/{eval,quote,zonk,print,strict}.rs`
and `lus_core/src/check/*.rs` for walking `BranchData.hypotheses`;
`lus_core/tests/{index_unify,typing}.rs`; `lus_decide/src/{closure,omega,proof}.rs`
for `Empty`; `lus_backend/src/lower/*.rs` and `llvm/memory.rs` for the
level count only; `lus_kernel/**` only to make the K5 patch agree with what
you build (report every kernel edit with its reason); `compiler/tests/holes/{ok,fail}/*`;
snapshots that change because a message now lists a hypothesis (re-bless and
report each). Nothing else. `lus_diag/src/codes.rs` is not yours: if a new
message is needed, report it.

## Budget

About 350k tokens for you. K5 is already written; the elaborator's telescope
and the readers are the bulk. If the `Empty` goal in `lus_decide` does not
fit, land everything else with `check.sh` green, tag the `absurd()`
programs in your report as owed, and stop (rule 15).
