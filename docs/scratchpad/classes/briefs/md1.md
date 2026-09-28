# MD1: the normalization step of contents in `lus_decide`

Your WP is `c3.md` MD1. Read `docs/scratchpad/classes/c3.md` sections 1.3,
1.4 and MD1, `cells.md` C4 (the step, its side conditions, the split),
`plan.md` section 3.3 (the bullet "C4 is a rewriting layer"), and
`lang.md` 2.10 (the part on contents and the normalization step), 3.1 and
3.2. Read the `Cell` part of `std/prelude.lus` (from line 680: `Cell`,
`cells`, `cell_at`, `update` and the lemmas `cell_at_*`, `length_*`,
`set_nth_append`), and the crate `lus_decide` entire before you add to it.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.
3. Known state: `compiler/check.sh` passes. Another agent adds the memory
   terms to `lus_core` at the same time (`Val`, `List`, `Repeat`, places)
   and the `Builtins` fields for `cell_at`, `update`, `take`, `drop`,
   `append`, `replicate`, `set_nth`, `length`. You do not wait for it:
   your step works on ordinary applications of the prelude's functions
   and constructors, which exist today.

## What to build

- `lus_decide/src/cells.rs`: a rewriting layer between 3.1 and 3.2.
  `normalize(cx, hyps, term) -> (term, Vec<Step>)` applies the steps of
  `cells.md` C4 and `plan.md` 3.3 to every `cell_at` and every `length`
  under the content term: read over `update` at the same and at another
  index, over `append` left and right, over `replicate`, over `cells`,
  over `take` and `drop`, and the `length` of each. Each side condition
  is asked of 3.1 (`omega`) under the hypotheses.
- A two-way split on an undecided `Eq(Nat, i, j)`: both sides are
  normalized, and the result holds when both give the constructor the
  goal needs. At most eight splits per question; past that the answer
  is an error the caller reports as LUS9006.
- Each `Step` names its prelude lemma (`cell_at_update_same`,
  `cell_at_update_other`, `cell_at_append_left`, `cell_at_append_right`,
  `cell_at_replicate`, `cell_at_cells`, `cell_at_take`, `cell_at_drop`,
  `length_update`, `length_append`, `length_take`, `length_drop`,
  `length_cells`, `length_replicate`, `length_set_nth`, `set_nth_append`)
  and carries its decided side condition, so that a caller builds the
  proof term (`cong`/`trans` chains over the lemma applied to the decided
  `Lt`/`Eq`). Build that proof term here too, as a function over the
  steps, so the elaborator only calls it; the kernel checks nothing new
  but the lemma applications.
- `full(cx, hyps, twin, i) -> Option<(value, proof)>`: the 3.2 closure of
  `cell_at(twin, i)` after the steps contains `.Init(v)`.
- The prelude's functions and lemmas are recognized through ids the
  caller hands in: a `CellNames` struct (the `GlobalId`s and `CtorId`s
  of `cell_at`, `update`, `append`, `replicate`, `cells`, `take`,
  `drop`, `length`, `set_nth`, `Cell`'s `Uninit` and `Init`, `List`'s
  constructors, and the sixteen lemmas), with a constructor that reads
  them from a `Signature` by the fields `Builtins` has today and, for the
  others, by their prelude names looked up in the signature's globals.
  Say in your report which fields `Builtins` should gain so the lookup
  by name can go.
- `lus_decide/src/lib.rs`: the module and the hook, nothing else.
- `Empty` as a goal form is done; do not touch it.

## Tests

`lus_decide/tests/cells.rs`: read-over-write at the same and at another
index; a swap of two cells; `parent[x] = parent[parent[x]]`; `get` after
`set` on `append(cells(items), [.Uninit; k])` (spelled with `replicate`);
a read of a `split` piece through `take`/`drop`; the split limit reached;
each proof term typed by `lus_core`'s typing against its goal on a small
signature that declares the functions and the lemmas (build it with
`lus_core::testing`, or elaborate the prelude if the crate's tests can).

Acceptance: `compiler/check.sh` passes.

## Owns

`lus_decide/src/cells.rs` (new), `lus_decide/src/lib.rs` for the hook,
`lus_decide/tests/cells.rs` (new). Nothing else; `lus_core` is not
yours: if you need something of it, report it.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15): the steps first, then the split, then the proof terms, then
`full`.
