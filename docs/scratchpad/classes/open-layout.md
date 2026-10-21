# layout

Items of the layout session, each closed with its commit or moved on with
why. L<n> is an entry of `findings.md` as of 12e2a18.

## Closed

- R1857a, a deep kernel value dropped without recursion: da869555.
- L564b, a binding that runs a call that is no term at any depth is a new
  value (lang.md 2.7): afda1fef.
- L812a, the kernel refuses a computed tuple type where no term reaches
  one: 9b6056f3.
- L224f, `cong` taken at the type an argument position declares: 1b99906a.
- L284c, the hypotheses 3.1 makes are read in a condition of a step:
  e0396c9a.
- The 3.1 reading of a call no rule reads, in the kernel: fa2d4f3f.
- `plain_array`, Plain at an array by the proof at its element:
  ee994258, 30b95171, 78e058be, 8a43e87a.
- lang.md against std and its examples: 522b206c, 8d437d75, 1cdb0a7f.
- rationale.md against lang.md: 4ae13e76, ffc92f87, b9760af9.
- Section 8 against the codes raised: 2aa0a53b, 4b0cff80.
- LUS4016 in the words of the language: bbeda3b0.
- Speed: a waiting equation tried again only when what it read changed,
  82eb518f; a binding with no definition written once in a solution,
  c68ea0a6; a condition of a step holds only the hypotheses it names,
  266b0924.
- R1853a, two tuples in index unification: the kernel ties a let-bound
  tuple's names to its fields (test
  `a_bound_tuple_matched_ties_its_names_to_its_fields`); all three checkers
  already split two tuples; lang.md 2.6 says so, 79eb02fe.
- `valid.rs` keeps its walk over the type, beside `layout.rs`. The sizes-only
  walk went in cd6366b4, and tags and the size behind a `Ref` already come
  from `layout`. What is left gives what 3.5 asks of each byte, and `Laid`
  cannot carry it: field names for the error path, the type behind a `Ref`
  for its bound, erased against tracked, a function type or `Thread` that 3.5
  reads unlike section 5, and which inner type has no known layout. One
  walker for the proof and the reason is a larger job, not this item.
- Equality goals by pairs of leaves: already model-based (8721d56f); every
  pair asked is proved, nothing to change.

## Paused, in progress

All on `classes-atkt1t-tfmz4j` at the merges d57b7dde and 8d99b913, both
`wip`. Neither branch finished its tests (T2 over lus_elab, lus_core and
lus_cli). Resume by running T2 on the branch, then fixing what fails.

- L1143a, a cut of a range whose base is an `at_offset`: ba9ff808 (moves.rs
  mends a range of a range before cutting it again) and f78e971c (std
  `apart_ranges` loses `mend_whole`; the checker writes the three mends).
  Untested. Next: T2, then the record here.
- L148b, a count spelled another way than the cut leaves it: d6c28075. The
  LUS4018 shows both counts and says they compare by computation (lang.md
  3.2). It touches tokens.rs; check it against backend's work there
  (`rivals`, `ask`, `another_part`, `everything`, `unused_of`) before it
  lands.
- L1123d, a read over a write at another index: 7590f164. `Not(Eq(i, j))`
  in scope is now read, so the read no longer splits on a side the
  hypothesis excludes, and a cell not known full is LUS4005, not LUS4008.
- left.md:47, the LUS4005 of a split read naming an excluded side: 26045368
  is half done. `full` in memory.rs names where the steps of the contents
  stop; its new test and two snapshots were never run. Next: finish the
  error part of `full`, run the test, check the snapshots read right.
- The `Valid` walk (valid.rs) found two gaps against 3.5, not started: an
  array of a non-zero count of zero-size cells must not be whole
  (`Valid(Array(Unit, 2), [])` answers yes), and several constructors with
  no tag hold no value (it answers "not known"). Only the message of
  `holes/fail/a_type_that_keeps_a_part_no_byte_holds_read_from_bytes` is
  wrong today; the program is refused either way.
- Then feed elab (#239) with the branch, the commits and the crates run.

## Handed on

- L235a, L248b, L570: to elab. L570 fixed there, L248b in part, L235a
  reachable and right as it is.
- The kernel's time on std/vec.lus (about 1.4 s, `is_type` in matching):
  to walk as a finding.
- `fn decided` in lus_decide contents.rs, closing over every binder: elab
  owns it.
- L640 and L657c: to messages (#289), by elab. Nothing of mine landed.

## Moved to a later round: the hole state kept along a body

Stopped when the language came first. Nothing of it landed.

What it is for. A hole's cost grows with its scope: widths.main about
0.27 ms per fact, vec.grow about 0.64 (correlation 0.94 and 0.37), so a
long body is quadratic. In vec.grow, 70 of 151 hole decisions fail, mostly
`memory::same_address` asking whether two addresses are equal, and each
rebuilds the closure of the whole scope and the 3.1 merges among its
leaves.

What was built, on the trunk at 6684baea:
- `hole-state-draft.patch`, applies on 6684baea, the commits 86c5dacb,
  a6b186e5, 12746bed and 2ad98ae6 of a local branch that is gone:
  - an undo trail on `Closure` and `Terms` (lus_decide closure.rs,
    proof.rs), a union-find with a trail as SMT solvers keep;
  - `Reads` (lus_elab reads.rs) keeps the closure of a hole's first facts
    for the next hole, cut to the common prefix;
  - the kept state is read under branch definitions too, keyed by the
    definitions in force as (level, push number); a site's definitions
    are put back with the numbers they had (lus_core `push_numbered_def`).
- `hole-state-option-a-unfinished.patch`, on top of the first, unfinished
  and not tested: record-field hypotheses keyed by their root local and
  path.

What it showed. The differential check (every hole decided from nothing
and with the kept state) found no difference over the whole suite, and
3,495 tests passed. But it bought nothing: types and holes of std examples
went from about 23.1 to 21.7 s on a shared machine, vec, arc and widths
unchanged, and the slopes did not move (vec.grow 0.68 to 0.71 ms a fact).

Why, and what is left to try:
- The first hypotheses of these holes are record-field paths
  (`held.self.len_ok`), which have no local, so no prefix starts. The
  unfinished patch keys them.
- The largest piece, `arithmetic_leaves` (about 1.6 s of vec.grow), tries
  the goal's leaf pairs before the pairs among the facts' leaves, which
  depend on what the first merged. Merging the facts' pairs first, as a
  prefix, changes the decided terms but not the answers; that was allowed
  (option a), with a bar of a 20% drop of types and holes over
  `std examples`, median of three on a quiet machine, before it lands.
- The kernel's time on vec (about 1.4 s, `is_type` in matching) went to
  walk. Statement cost outside holes grows with the scope too (messages
  measured it).
