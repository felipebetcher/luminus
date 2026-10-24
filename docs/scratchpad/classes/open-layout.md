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

## In progress

Resumed 2026-10-24 on `classes-atkt1t-tfmz4j` (also pushed as
`classes-atkt1t-tfmz4j-wx2kn0`), with the trunk and `classes-y7xtmu`
merged in. The build tests need clang 21: `apt.llvm.org`
llvm-toolchain-noble-21, then `LUS_CLANG=/usr/bin/clang-21`.

- L1143a, a cut of a range whose base is an `at_offset`: ba9ff808 and
  f78e971c, merged at d57b7dde. T2 below.
- L148b, a count spelled another way than the cut leaves it: d6c28075.
  Its tokens.rs merges with backend's `fix-rivals` with no conflict
  (`git merge-tree`, 2026-10-24).
- L1123d, a read over a write at another index: 7590f164.
- left.md:47, the LUS4005 of a split read: 26045368 and 1ac9c954. The
  steps of the contents record why the first read they could not take
  stopped (`Normal::blocked` in lus_decide contents.rs, agreed with
  elab): the array has no head a step reads, or the step at its head asks
  a condition 3.1 did not prove. The error names the array, or the lemma
  and its condition (`Lt(nat(i), length(items))` for an `append`), and no
  case the length excludes. Five snapshots read and blessed.
- left.md:20 and :21 are no forms of the language (grammar of 2.1): both
  sites are LUS9003. messages had made the same change in 426bbf93, so its
  side was kept in the merge 7266ebce. Mine adds the message of the table
  of 2.1 for `mut x.ref = e;` (c0b66ec3, 2a001bd7: rule test
  `ref_is_no_step_of_a_write`, fixture `ref_step_in_a_write`).
- The work bound of `a_statement_is_checked_once_whatever_the_branches_before_it::320`
  (1,750 a statement) was 1,823 since ba9ff808: the mend walked every step
  above each request. 303e5a85 answers a whole array and a set of uncut
  pieces before the walk, as before ba9ff808; the bound holds again.
- Three `.rir` snapshots number their cycles one lower since std lost
  `mend_whole` (f78e971c): blessed in 2a001bd7.
- The feed of messages, classes-51pr6c at 5dbfbce0, merged at 7266ebce.
- The `Valid` walk (valid.rs) found two gaps against 3.5, sent to data as a
  FOUND and fixed there in 63eaa6c4: an
  array of a non-zero count of zero-size cells must not be whole
  (`Valid(Array(Unit, 2), [])` answers yes), and several constructors with
  no tag hold no value (it answers "not known"). Only the message of
  `holes/fail/a_type_that_keeps_a_part_no_byte_holds_read_from_bytes` is
  wrong today; the program is refused either way.
- Fed to elab (#393) at 65de82bd, T3 green. On the way, messages'
  fixture `mark_on_a_pattern_binding` had markers shorter than their
  messages; fixed in 65de82bd and told messages.
- left.md:28 and :27, from data (#390), one rule: an address is one path
  through cells and fields alike (lang.md 2.10 and 4.6).
  - :28, `grid[i][1]` on a top-level constant array of arrays was LUS4018.
    The inner array's address is the one `index` gives, which only an
    equation in scope says is a cell of `grid`; the walk to the `Frozen`
    read cells as written only. It reads them through the equations now
    (`memory.rs`, `pieces`).
  - :27, `pair.rest[2].ref` on a top-level constant thawed 64 times
    (LUS9002), and `p.rest[2].ref` on a held record was LUS4018. A request
    at a cell of an array that is a field now cuts the record by that
    field first (`moves::array_root`), and the mend of a record mends a
    field whose array was cut from its pieces first (`First::Cells`,
    `cut_from_array`).
  - Tests: three in `elab_tokens_arrays.rs`, kernel-checked, and the build
    test `constant_cells` (runs, exit 3).
  - Fed to elab at 52b84082; in the trunk at 41ce3211.
  - Not in the moves, the same before this change, sent on: a key
    `p: const Pair` passed `p = pair` is LUS9003 in the lowering (backend
    #396); `p: const Pair = pair` inside a function is LUS9003 "an id that
    this store does not hold" at check (data #390, like left.md:38).

- model's FOUND (LUS4023): `entry = table.ref; match i < 4 { .Yes {
  entry[i] } .No { 0 } }`. A branch body with no statement had no retry
  around it (`matching.rs` `branch_body`, elab's file, agreed), so the
  thaw its read asked went in front of the whole `match` and `.No` kept
  the thawed access. The body is a statement for its moves now
  (lang.md 4.6): c9fddbdc. The partial walk through arrays of arrays
  (a9600df9) is reverted (4613a5b4), to be written in M4.

## M4, one path of an address (left.md:84, from messages)

lang.md 4.6 already says it: "An address is one path: a root and its
steps, a field, a cell, a range and the bytes of a cell." The code has
four walks that share nothing, six notions of a root, seven tests of "is
this token at this address" and two readers of the equations in scope
(map, read only: `m4-map.md` in my scratchpad, from a survey of
memory.rs, moves.rs, tokens.rs). Found by reading the map: a request at
`s.a[i].f` with a token at `s` finds no cut (the climb in `pieces`
enters an array only at its start).

Plan, each step green alone (T1, then T2 before a feed):

1. `address.rs`: `Step` (field, range, cell, bytes), one reader of one
   step (written form, the equation of a local, `bytes_of`), `path` to the
   root, and the run of range and cell steps of one array (a cell whose
   base is a cell is a cell of the inner array). `inside`, `step_of`,
   `written_inside`, `cell_parts`, `step_above`, `array_root` and the
   `Frozen` climb become uses of it. No change of behaviour.
2. `pieces` as one outward walk over the asked path: at each level, a
   token held there is cut by the next step (field, cell or range,
   bytes); a `Frozen` there is thawed. Fixes `s.a[i].f` and messages'
   arrays of arrays (`pair.rest[1][0].ref`, `r[2][1].b.ref`).
3. The mends: one "was a piece cut from here" (today four), one
   not-found branch for `piece` and `as_they_are`, the `Device` mend by
   the same walk.
4. One test of "a token at this address" (today seven), with one gate.
5. `gives_back` keyed by the kind of use, not its text (messages):
   FREEZE, as_bytes, as_value, CASE and the pair facts give nothing back.

Where it stands:

- Steps 1 and 2: 1faa69ab, 6e6ae398, d7e7be14, e4635b4f. Fed to elab at
  6d766a86 (T3 green, 7,939 tests); in elab's 5a030b34.
  - The one outward walk in `pieces`; `inside` stops where a cell's base
    is a cell, and names that cell as its equation writes it; a token at
    the array asked into is the whole of it (`array_move`); a cut by cell
    or range opens a content that is no list of contents yet first
    (`opened_first`); `restore` mends the cut array a cell holds first
    (`array_cut_at`); `same_address` says two addresses apart where their
    paths part (`apart_by_path`).
  - `at[1][0].ref` on a parameter array of arrays now passes; so do :27,
    :28 and model's branch read.
  - Found on the way, each fixed: a held `bytes_of(p)` is the record first
    at the root of the walk (elab_bytes); at an array's root a token is
    looked for by conversion, not by a proof, which kept the work bound;
    the bytes of an array are no step of it, so the walk does not mend them
    (`packed_offset`).
  - messages' key case `pair.rest[1][0].ref` reached a `debug_assert!` in
    holes.rs (`mentioned_by_each` gave TooDeep): elab fixed it in e0bb1e46.
- Steps 3 and 4: 2a4889d0. `cut_below` is the one climb (through fields,
  arrays or every step, by `address::above`) that `cut_from`,
  `cut_from_array`, `array_cut_at`, `device_inside` and the `Device` arm
  of `record_cut_at` use; `not_held` is the one not-found branch
  (`Part::Before`); `same_or_proved` is the one test of a token at an
  address, used by `at_or_proved`, `found_at` and `cell_here`.
- messages' 181fb068 (`Known` reads) merged at f4f1ce14; the new reads of
  `address.rs` go by `Known` too.
- Step 5: 7c320340. A use carries `By { text, back }`; a call reads `back`
  off its callee's `Known` row (`GIVES_BACK`, `gives_back_global`), so a
  function of the program named `read` keeps the half it takes (test
  `a_function_named_read_keeps_the_half_it_takes`). FREEZE, the three
  `as_bytes` and two `as_value` sites, CASE and the pair facts use
  `used_by_kept`.
- Fed to elab at 2151d72a (T3 green, 7,984 tests).

## m2, three addresses into a local array of arrays (from messages, via #389)

`c = r[2][1].b.ref; d = r[0][2].a.ref; e = r[1][1].ref;` with writes and
reads through them and `mut r[2][2].a = x.a`: LUS9002 after M4, then
LUS4018 for smaller cuts of it. A valid small program at a limit, so the
search is wrong. Three causes, each fixed by the rule it breaks:

1. Pair facts (4.6). An index bound `Lt(2, 3)` read 11 `apart` pairs over
   the pieces of `g` in front of one statement, because every hypothesis
   in scope names its variables. First tried: reading a hypothesis only
   through a variable it shares with the goal. It broke messages' two
   contradiction tests (a pair against `Eq(p, q)` decides an unrelated
   `Eq(a, b)` or `Empty`), so it was dropped. The rule kept: a goal that
   mentions no variable and that 3.1 decides with no hypothesis reads no
   pair (facts.rs `holds_by_itself`); `Empty` still reads them. lang.md 4.6
   and rationale.md written. Test: `a_goal_that_holds_by_its_own_terms_reads_no_pair`.
2. Address comparison (3.2). `apart_by_path` compared paths step by step, so
   `at_offset(at_cell(g,2), 0)` against `at_offset(at_offset(at_cell(g,2),1),0)`
   went to three proofs (equality, its negation, a counterexample), 95
   times. A run of range and cell steps over one array is now one interval
   of cells by the laws of addresses (`address::parts`, `cells_of`): computed
   where its numbers are written out, else `Le(add(i, m), j)` asked of 3.1.
   This is the rule 3.2 already states.
3. Content steps (3.1). A step condition over literal lists read every
   hypothesis and normalized the lengths in each, nested up to 8 deep (one
   hole: 4.1M calls of the 10M of a definition). A goal that names no binder
   is now decided first with no hypothesis (lus_decide contents.rs
   `Run::decide`; asked of elab). It changes no answer.

m2 checks in 33 s (debug); elaboration went from 7.1M calls to 2.7M. Test:
`three_addresses_into_an_array_of_arrays_are_written_and_read`.

## A call that is a term, given values (backend's FOUND)

`counted = counted_of(count = n); counted.items[4999]`, with `counted_of` an
extern, was LUS4005: 2.10 listed no call that is a term as a value in hand.
Rule added to lang.md 2.10 and rationale.md (approved by #389, with its four
readings): a call of a global that runs, whose result is declared at `1` or
`*`, and whose arguments for binders held in the program are in hand or of
an integer type, is in hand, and so are its fields. Core: `filled::in_hand`
and `given_values`/`declared_held` (data's file, agreed). Kernel: kernel's
`cells::given_values`, fb695915, written apart from lang.md. Tests in
elab_in_hand.rs on both sides of the line. Sent on: `give(n)[i]` (an index on
a value that is no path) says "`Ref` is not a name in scope", to messages.

## `.ref` through a field and two array levels (#389's FOUND, last of left.md)

`p.rows[1][0].ref` with `rows: Array(Array(u64, 2), 2)` a field of a record
was LUS9002 for a top-level constant, a key and a local. Two causes:

1. Through a `Frozen` (constant, key): the read thaws, cuts by field and by
   cell twice, and `frozen_again` mends the record to freeze it again. That
   mend asks the inner array mended first; `frozen_again` wrote it with
   `make`, so the `MendArray` escaped as a move to the outer statement and
   was written in front of the read, which cut again: 26 moves, then the
   budget. Now `mended_first` writes the mend's first moves in front of it,
   under the statement (moves.rs).
2. The local: `w == 3` is decided, so the `.No` branch refutes its
   hypotheses and every goal holds there (3.1). The search then proved a
   token at `p.rows` the same address as `p.rows[1]`, 266 times, each proof
   about 20k calls. A token a field, a cell or the bytes above the asked
   address is no token at it, whatever the numbers: `Same::Below`, decided
   by the path (`address::below_by_a_step`), no proof asked.

Tests: `the_address_of_a_cell_of_an_array_of_arrays_in_a_record_is_read`
(three variants, kernel-checked); build case `cells_of_a_record_of_arrays`
(constant and local; exit 1). The key variant builds no binary: the lowering
says LUS9003 `Malformed`, sent to backend as a FOUND.

## A read after a call by value (backend's FOUND, taken from elab)

`pair: Pair = (a = [3; 3000], b = [4; 3000]); s = pair_sum(pair); s ^
pair.a[2999]` was LUS9002 from 1,000 cells on: the 10M calls of a
definition. 3.1's reading of the closure (lus_decide proof.rs `evaluate`)
merged `(rep, rep).a` with what it computes to, and `closed_value` quoted
that unfolded: 3,000 `Cons`, each quoted and typed by `Currying::node`.
lang.md 2.11 keeps `replicate(n, e)` with a closed `n` as that call and never
makes its cells: `closed_value` now keeps such a repeat glued, and
`Currying::node` reads it folded. Test:
`a_record_of_long_repeats_is_read_after_a_call_takes_it`.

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
