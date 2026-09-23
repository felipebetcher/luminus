# Review of WP M6.C2: the facts of a function, read from its types and its calls

You are the reviewer of one work package of the Luminus compiler. You did not
write it and you have no contact with whoever did. You work in a git
worktree. FIRST: run `git reset --hard refs/heads/compiler` in your
worktree; the commit under review is `c2b80ed`, the head of that branch,
and the diff to read is `git show c2b80ed`. Then `cd compiler && cargo
build --release`.

You write no file in the repository. Probes go in your scratchpad or `/tmp`.
You edit nothing; you report.

## Why this review matters

Every fact here is an LLVM attribute on a function the optimizer trusts
without checking. A wrong fact is a miscompile that no test of the checker
sees. The first version of this package wrote three facts its own author
then showed wrong by running programs (`noalias`, `total` from the
checker's answer alone, `readonly` from a variable part). Your job is to
find the fourth.

## Rules of the code you check against

- `CLAUDE.md` and `docs/scratchpad/compiler/README.md` section 2 (the ten
  rules): rule 5, rule 6, rule 7.
- `docs/compiler.md` 4, the table of facts as it reads now (no `noalias`;
  `readonly` for `frozen` written; `nonnull` and `dereferenceable(n)`
  from a permission or a `Block` over a pointer parameter, the latter
  only where nothing the function calls may free; `willreturn
  mustprogress` for a definition that ends and calls only what returns).
- `docs/lang.md` 2.8 (a definition that may not end, counted against the
  caller who passes a loop), section 4 (permissions, `Block`, `whole`,
  `frozen`, fractions; `eq_ptr`; `cast` of 3.4 along an `Eq`), 2.10, 5.
- `docs/scratchpad/compiler/m6.md` C3 whole, including "What M6.C2
  found", and B2 (what the emitter writes for each fact; `EmitOptions::
  facts`); `m5.md` A2 and A5 (`FunctionFacts`, `FactOnALeaf`).
- The LLVM language reference for `nonnull`, `dereferenceable`,
  `readonly` (on a parameter: "does not write through this pointer
  argument"), `willreturn`, `mustprogress`. Read the exact wording of
  `dereferenceable` (at the call, or for the duration of the callee) and
  say which one the rule "nothing the function calls may free" relies on.

## What the implementer reports, as claims for you to verify

1. `noalias` is never written; the ownership mark is not read.
2. `readonly` is written only when at least one permission is over the
   address, every permission over it has a part that is or computes to
   `frozen`, and no `Block` is over it. A variable part or `half(..)`
   gives nothing.
3. `total` is a greatest fixpoint over the program (`facts::settle`, run
   by `lower()` before verification): seeded by the checker's
   `may_not_end` per instance, by the definition's answer for lambdas and
   local functions (`closed_job`), by `true` for a `_dcode` wrapper (it
   only calls its function); a function is dropped when it calls through
   a code address, calls a non-total function (`call` or `tailcall`), or
   calls a symbol other than `puts`, `putchar`, `malloc`, `free`,
   `memmove`.
4. "May free" is a least fixpoint: a function may free when it calls
   `free`, any symbol other than `puts`, `putchar`, `malloc`, `memmove`,
   `exit`, a function that may free, or through a code address. It loses
   every `dereferenceable`.
5. `nonnull` from a `CellPerm`, `ArrayPerm` or `Block` over the address,
   compared by conversion, one level into a record parameter; a
   permission bound at `0` still gives it; `dereferenceable(n)` with `n`
   the largest closed cover times the layout size, the smallest size over
   both targets.
6. The facts left in the snapshots: `vec_dfree`, `rc_dnew`: `v0: ptr
   nonnull`; `through_q`: `v0: ptr nonnull deref 8`, nothing on `q`;
   `overwrite`: `nonnull deref 8`, no `readonly`; `total` off for
   `apply`, its callers, `abort` and its callers, `spin`, the lambda and
   `main` of programs that call through a code address; on for the rest.
7. Three programs under `compiler/tests/build/` run with and without
   attributes: `a_permission_moved_to_another_name_of_its_address`
   (`five`), `a_write_through_a_part_made_whole` (`two`),
   `a_function_value_that_never_returns` (`before`, exit 3).

## What to verify, and how

Build programs, `lus build --emit-ir` (with and without
`--no-attributes`), `lus run`, and read the `.ll`. For each fact, try to
write a program that checks, carries the fact, and behaves differently
at `-O2` with attributes than without. Places to look:

- **`nonnull`**: a permission obtained through `cast` along an `Eq(Ptr(T),
  p, q)` where `q` came from `null(T)`; a `Block` over a pointer that was
  `cast_ptr` from another type; a permission over `at(base, i)` for a
  parameter that is `at(..)` of something; `nonnull` on a leaf of a
  record parameter whose permission field is over a *different* field of
  the same record (the one-level walk must compare the path, not the
  type). Does `malloc(0)` matter (`alloc_array` with count 0: is `some`
  returned with a non-null address, and does any fact then lie)?
- **`dereferenceable(n)`**: a function that receives a `Block` and a
  permission over `p` for one cell of `u64`, and frees `p` through a
  lambda it is given (a call through a code address: the fixpoint must
  drop `deref`); one that frees through a tail call; one that gets a
  `CellPerm` over a record of size 16 but the record type has a field
  whose layout is a variant (is `n` the struct size on both targets?);
  `ArrayPerm` over `replicate(k, uninit)` with `k` a literal but the
  `Block` count different; the LLVM wording on the duration of
  `dereferenceable` against the "may free" rule; a function that does
  not free but *returns the Block* to a caller who frees while... (say
  whether the attribute can be wrong there: it cannot, if the wording is
  "at the call").
- **`readonly`**: a `frozen` permission on `p` and a `whole` permission
  on `q` with `eq_ptr(p, q)` learned, writing through `q`: LLVM's
  parameter `readonly` says "not through this pointer", so this must be
  fine; confirm by running; a `frozen` written as a definition that
  unfolds to `frozen` (`my_part = frozen;`): does "computes to" see it;
  a part that is a `match` returning `frozen` on one side.
- **`total`**: a `_dcode` wrapper of a function that is not total (does
  the fixpoint drop it?); a cycle of two forward-declared functions where
  one calls `exit`; a loop with `decreases` whose body calls a function
  value; a total function that calls `abort` in a branch the checker
  proves unreachable (`match` with no branches on `Empty`: is the call
  emitted, and is `willreturn` then wrong?); a function that calls a
  symbol the program declares itself (`extern my_c: ...`): claim 3 says
  it is dropped from `total`, claim 4 says it may free; check both in the
  code. Run `a_function_value_that_never_returns` at `-O2` with
  attributes and confirm `before` and exit 3.
- **The fixpoints**: read `settle` for termination (a bound or a monotone
  set), determinism (rule 6: no hash map order reaches the facts), and
  that `Program` after `settle` still verifies (`FactOnALeaf`).
- **`--no-attributes`**: every program of `tests/build/` emitted without
  facts has none of `willreturn`, `mustprogress`, `nonnull`,
  `dereferenceable`, `readonly` in its `.ll` (the test of M6.B2 says so;
  confirm it still runs over the new snapshots).
- **Rule 7**: `git show c2b80ed | grep -n -i "milestone\|package\|wave\|round\|review\|orchestrator\|agent\|scratchpad\|compiler\.md"` on added lines.
- **Rule 5**: every `unwrap`, `expect`, `[i]`, `panic!` in the diff.

## Report

For each claim: verified, or what you found (the program, the `.ll`
lines, the output with and without attributes). Then: every place the
diff is wrong or incomplete, with a program that shows it; every rule of
`compiler.md` 4 or `lang.md` the code reads otherwise than written; what
you could not verify and why. No praise, no summary of the diff:
findings.
