# Open items: messages and the search

Items of `findings.md` as of 12e2a18. Each one was checked on the trunk
`classes-atkt1t` at 09e7d2c.

## Closed

- **L318e, L363.8b**, the LUS3001 of a division prints `Empty`. Closed by
  2b1cab1: a failed goal written as a function type shows the goal as
  written. `tests/elab/fail/a_division_by_a_variable.expected` shows
  `goal: NotZero(b)` with the counterexample `nat(b) = 0`.
- **L471c**, a constructor through a some-type that fixes no parameter
  says `?1`. Closed by 8a197f0: the message is "cannot infer `items`;
  write `Stack(...)`", with `binder` and `write` (test
  `a_constructor_that_fixes_no_parameter_left_out_is_refused` of
  `elab_some_types.rs`). The `unknown: ?n` that is left is right by
  `lang.md` 8: the LUS2002 row lists "the unknown that stayed open", and
  `?n` is how the `waiting` equations write it. An ordinary binder left
  out prints the same (`tests/elab/fail/implicit_that_nothing_fixes`).
- **L309a, L354a**, with 24 atoms hypotheses are dropped and a true goal
  is refused. Closed by abd0628: `MAX_ATOMS` is gone, and every atom is
  sorted into the classes of the closure. This matches `lang.md` 3.1,
  "A limit never answers that a goal does not hold". Fixtures
  `..._of_the_scope_is_compared_with_the_closure` and
  `..._term_of_the_scope_is_put_to_arithmetic` in `tests/holes`.
- **L1083**, rule 3 of the search. Its scope was decided by c9a875b:
  `lang.md` 4.6 compares an address, a `Nat`, an `Int` and a `Part` by
  3.2 and 3.1, and any other fixed argument by conversion only.
  `rationale.md` 4.6 rejects comparing every argument. The `Nat` and
  `Int` half of the rule was not built, because `same_argument` took
  anything that was not an address by conversion. Closed by 4bdfab8, with
  `elab_tokens_numbers.rs`: an equation, two bounds, an `Int`, a token
  not proved equal, no proof (LUS4018), and two proved (LUS4020).
- **L1123b-class**: none.

## Found, not mine

None open. The one item, `.Vec(..)` of `std.vec` built in another module,
is LUS1005 since 899e3890, which the trunk carries (checked on 2026-10-24).

## Speed of a statement outside the holes

Measured in release on c0c7e20. The own time of a statement (from its
start to the next one's, minus `Decide::run`) grows with its scope:
widths.main about 1 ms at 10 locals, 9 ms at 75, 24 ms at 175, 44 ms at
275; vec.grow 4 ms at 25, 15 ms at 75, 40 to 45 ms at 125. Zonking the
types of the locals once per statement changes less than 10%.

Closed:
- 12b3de6: `Ctx::closed_over` found each binder of a new unknown by a
  search of every local, the square of the scope per unknown.
- eb895ab: `hypotheses::fresh_env` made an environment of the whole depth
  for each hypothesis read; it is shared by depth.
Together, "types and holes": widths 2955 to 2620 ms, vec 7313 to 6912 ms.

Moved to the round of fast compilation (the language comes first). The
shares are of widths.lus under callgrind, inclusive:
- `Ctx::site_here` and `hypotheses::in_scope`, 9.5%: each hole site
  gathers every hypothesis of the scope again (`gather` 6.0%,
  `refinements` 2.1%). The plan, agreed with elab and layout: a per-local
  cache in `Reads` (`reads.rs`), under its rules, built on layout's
  change of it.
- `moves::step_of`, 4.9%: each call scans every local for an `Eq` of
  addresses. The plan: an index of address equations by forced side in
  the same per-local state. Backend, which owns `moves.rs`, agreed.
- Unknowns applied to the spine of the whole scope: `apply_spine` is 25%
  of the program, through forcing and quoting (`unify::mentioned_metas`
  4.0%, `Ctx::rename` 2.5%, `call::Binders::under` 2.8%). That is the
  design of unknowns over the whole scope, in `lus_core` eval.

## Language work of left.md

Branch `classes-51pr6c`. T2 passed on 2026-10-24 over the merged tree
(c8368708): fmt, clippy and nextest of `lus_elab`, `lus_kernel`,
`lus_core` and `lus_cli`, the backend tests with `LUS_CLANG` at clang 21.
Two failures came from a9013e4 and are fixed: the snapshot of
`elab_static` (8ed9ffac) and the list-length mutant of `static_table`,
whose `length_computes` now sees through a `let` (22cfae1d, agreed with
kernel).

Closed:
- left.md:82, the counter's join, plus `Law` kinds (left.md:34, :56, :64)
  and hints in 3.2 (left.md:63): 7ecb69c, text only.
- left.md:62, stale comments and the two empty lists of waiting cases in
  `lus_cli/tests/elab_fail.rs`: 6222502.
- left.md:22 and :79, a hole in a `type` in a block: 1d20269. Decided at
  the end of the `type`, and what its solution reads is a parameter
  (lang.md 2.4, 3.1 "When", rationale 2.4). Agreed with elab. Tests:
  `elab_holes_of_a_type_in_a_block.rs`. compiler.md keeps one narrow
  LUS9001: a decided term that names a captured local directly.
- left.md:61, array terms in the rewrite of an `as` branch: 59ba786
  (`elab_as_arrays.rs`).
- left.md:20 and :21: 426bbf9. Neither site is reachable from a program
  the parser accepts (the parser takes only a path after `mut`, and a
  pattern binding has no type). Both are LUS9003 now. Test:
  `tests/syntax/fail/mark_on_a_pattern_binding.lus`. Its `lus_cli` suite
  was not run again after the snapshot was recorded.
- L640, the stale unknown behind `clone`'s LUS9003: 22462cb, a test in
  `elab_tokens_stakes.rs` that fails with LUS9003 without 9362d27.
- L657c, two nested sequential invariants: 3a1bd54 (`elab_sequential.rs`)
  and 496df89 (new `lus_kernel/tests/nested_invariants.rs`, agreed with
  kernel). The kernel agrees with lang.md 4.8 on both sides.

- The merge of the trunk at f69e027c (2026-10-24). Two tests conflicted:
  `elab_fail.rs` keeps the trunk's one test per case, without the two empty
  lists that 6222502 dropped; the test of `elab.rs` that the trunk dropped
  as a copy stays dropped.
- left.md:16 and :19, the LUS9001 of what no statement stands in front of
  and of the address of a local with no cell. a9013e4 binds what a list
  literal runs in front of its statement, makes the local an operator binds
  a cell where `.ref` is taken, and refuses a path through an address in an
  erased position with LUS2011. The sites left are LUS9003; probes of a
  tail, a branch, an argument, a loop state, a local function and an index
  all bind in front. The last site, the address of an element in an erased
  position, is built by c8368708: it is `at_cell(at, nat(i))` and owes
  its bound (lang.md 2.10, rationale 2.10). Tests:
  `elab_bound_in_front.rs`, two in `elab_address_bounds.rs`, the fixture
  `a_path_in_a_type_through_an_address_held_in_memory`.
- From loops through elab: `match done { .Yes { 0 } .No { 1 } } ^ x` was
  LUS2002. An operand with no type of its own is now a literal, or a
  `match` or a block with a literal in some branch (lang.md and rationale
  2.12). Test: `elab_untyped_operands.rs`.

Found, sent to elab on 2026-10-24:
- A `match` with no expected type whose first branch is a literal is
  LUS2002 even when a later branch gives the type (lang.md 2.6).
- `y: u64 = { 0 } ^ { 3 };` is LUS2028 quoting `0 } ^ { 3`: the parser
  folds a grouping block into its value with the value's span.

Moved by elab to layout: L148b, L1123d, the split-read LUS4005.

On 2026-10-24 the fixture `mark_on_a_pattern_binding` of 426bbf9 failed
`lus_syntax::fixtures`, which T2 had not run; layout fixed its markers in
65de82bd, merged here. T2 here now runs `lus_syntax` and `lus_decide` too.
Elab fixed the two defects sent on (f3ebc7f6, 4b9fecd4, on its branch).

## The second task of 2026-10-24, from the coordinator

Merged the trunk 8a16afba and layout's classes-atkt1t-tfmz4j-wx2kn0 at
52b84082 (its fix of left.md:27 and :28).

- left.md:22 and :79. The one LUS9001 left of a `type` in a block was
  reached by a fact that mentions no local, `ok: Lt(nat(size_of(n = 3)),
  10)`: read over its parameters, the `type` still saw the fact of the
  scope, which has the type of its parameter, and a hole took it. While a
  `type` is read over its parameters, no hole reads a fact of a local a
  parameter stands for (`Ctx::stand_for`, lang.md and rationale 2.4), and
  the site is LUS9003 (fa156de6). Test: in
  `elab_holes_of_a_type_in_a_block.rs`. Not changed, by the first rule of
  2.4: a defined local `j = k` that a `type` mentions is a parameter, so a
  fact of `k` says nothing of it there (`Fits(Add, j, 1)` is LUS3001).
- left.md:40: fixed by elab (3f62d314, 4b9fecd4), not here.
- left.md:78, the limit of 64 moves. L547d, `pair.rest[1].ref` of a key,
  passes with layout's fix. With the limit lowered to 8 for a run, std,
  examples, and every program of `tests/build` and `tests/corpus` still
  check; at 4 one of each meets it. So real programs ask 4 to 7 moves of a
  statement. Probes of deep records and arrays of arrays met no limit;
  two arrays-of-arrays cases are LUS4008 and LUS4018 instead, sent to
  layout, which folds them into M4.
- left.md:84, the points of lus_elab:
  - `matching.rs` `as_on_as` is unreachable (the parser puts one `as` on a
    pattern and nothing groups in one): LUS9003 (f4bbe2db).
  - `Fact::name`, `PairFact::name` read `Known` (6ada7d39).
  - `nat_of_u64` is `nat_of`, beside `int_of`, agreed with data (2222bb83;
    `nat` is the type `Nat`).
  - M4, one path of an address: layout writes it, with the arrays of
    arrays, and with `memory::gives_back` keyed by the kind of move (its
    strings are made in those walks). Keep out of the walks of
    `moves.rs`, `tokens.rs` and `memory.rs` until layout feeds it.
  - M7, `Builtins` as a lookup by `Known`: mine, when data sends "quiet"
    (after its candidate of the three rules and the one-word layout).

From loops: an operator in a statement of a block in an erased value was
LUS2016, though the block has statements of its own, erased with it.
8716d9f7: `InFront::Operator` records whether the statement it was bound
in front of is erased, and LUS2016 stands only where that statement runs
or where none stands (a type, an erased argument, `p: 0 u64 = a ^ b;`);
lang.md 2.12 and its LUS2016 row, rationale 2.12. It takes effect with
loops' 24715ad9, where a hoist point inside an erased position binds:
checked on a scratch tree with both, `p: 0 u64 = { z: u64 = a ^ b; z ^ 1 }`
and a block in a type pass, `p: 0 u64 = a ^ b;` and `g(m = a, n = a ^ b)`
stay LUS2016. Both are on the trunk since 978bff1e; the merge needed the
import of `Position` in `hoist.rs` back, and the tests of the accepted case
are in `elab_operators.rs` (e3ea6b3c).

## compiler.md, the sections of this session (2026-10-24)

eb782043, against the trunk cbda8dc4: §3.1 parsing, §3.2 modules and
names, §5 errors (the diagnostic, where each kind is made, the order of a
run, each LUS9xxx as raised today), the §6 rows of the parser and of the
size of a file, and the §7 rows of `lus_syntax` and `lus_diag`. With it,
two test headers of `lus_cli` that cited old section numbers, and a note
of `lus_diag` that spoke of an `import`. Sent to elab: three §6 rows of
`lus_elab` that the code no longer matches (hypotheses 128 and field depth
3 give LUS9002 when a goal is not proved, and the 64 moves give LUS9002).

71813cfa, against the trunk 978bff1e: §1 (libtest-mimic as the third
crate from outside, the table of 364 names in `lus_core::library`, the
checker of certificates in `lus_core::arith::certificate` and the kernel's
own, the one clock of the command), §2 (each row checked against its
Cargo.toml and the modules its `lib.rs` declares; the feature `testing` of
lus_elab; `children` and `Known` among what the kernel shares), §8 (where
each reference is used; Okasaki, Pratt and Tarjan added). The comment of
the workspace Cargo.toml no longer names a milestone.

## M7, `Builtins` as a lookup by `Known` (done)

Data sent "quiet" on 2026-10-24, outside the files its candidate
(classes-atkt1t-3vnbt3-2i4nbg) and backend's (classes-atkt1t-hqa7ft)
touch. The design is rustc's table of lang items: the one table of names
is `Known`, and a read asks it by name, typed by what it gives.

Done, in one commit on classes-51pr6c:
- `Builtins::found`, `global`, `type_con`, `ctor`, and `globals`, `ctors`
  for a group in its order. The groups of the array fields are constants
  of `Known` (`WIDTHS`, `OPERATIONS`, ... `VALID_STEPS`); two tests hold
  that each name reads what it fills and each group is in the order of its
  field.
- 907 reads moved to the lookup by a script, in every file outside the
  two candidates' lists. The fields stay: the lookup reads them for now
  (`library::read`, beside `fill`), so a test that writes a field still
  sets what every reader sees.

Then, once backend's candidate was on the trunk (e27cfd82): the reads of
its files and of the locals named `b` and `self.builtins`, and the writes
of the tests by `Builtins::set`, `clear` and `set_all` (371 by a script,
the rest by hand).

Then, once data's candidate of 2.6 was on the trunk (d1dad6e9), cca3f178:
the reads and writes of its files, the indexed writes of the operations
in the tests (`set(op.known(), ..)`), the slots of `contents.rs`, and
`Operation::slot`, which nothing read any more.

Then, with data's 8088441a and backend's c57b5711 merged in: the reads of
`valid.rs` and `holes.rs`, and the storage. `Builtins` holds one
`Option<Found>` per `Known`; `Signature` keeps no map of its own, and
`Builtins::known_of` answers the one reader by global. The table has no
column of fields; the comments of the fields moved onto its rows. The
reads the scripts missed (a local `b` bound to `&self.builtins`, and the
like) were moved from the compiler's errors.
`Builtins::equations` is not a name of the library and stays a field.
The scripts are `m7-reads.py` and `m7-writes.py` beside this file: each
takes the `compiler/crates` folder and `--apply`, and skips the files in
its list `excluded`, which is the list above.

## The end of LUS9001

07fee5fd: the four sites that fired only in a library lacking a name the
form stands for (`.ref` and a write through an index with no `Ref`, a list
literal with no `List`, a token found by a proof of its argument with no
`cast`) are LUS1004, as an operator whose extern is missing was already;
the row of LUS1004 in lang.md 8 and an entry of rationale 8 say so. Tests:
`elab_library_lacks.rs`; the list case of `elab_stand_ins.rs` moved there.
`ElabError::not_implemented` is gone.

8e9d72e5: with elab's 4eac535f on the trunk, LUS9001 is retired. Its row
of lang.md 8 is a retired row, an entry of rationale 8 says its number is
not used again, `NOT_BUILT_YET` and `not_built_yet` are gone and 9001 is
in `RETIRED`; compiler.md §5 counts 119 rows, 99 codes and 20 retired, and
§6 says no form of the language is left unchecked. The elab_fail list no
longer names it.

## An index step on what is no place

Layout found that `give(n)[i]` gave LUS1004 "`Ref` is not a name in scope"
with `Ref` in scope: `not_an_array` read any index of an `Array` that named
no cell as a library lacking `Ref`. Decided from lang.md 2.10: `x[i]` is
`index(at = x.ref, i)`, so an index step stands on a place, as `.ref` does;
`f(x)[i]` is LUS2038 "keep the value in a variable first", and `x[i]` in an
erased position is LUS2011, the path through an address that names no
content. LUS1004 stays for a library with no `Ref`. LUS2038 is retitled
"`.ref` or an index on what is no place"; lang.md 2.10 and 8 and an entry
of rationale 2.10 say so. Tests in `elab_in_hand.rs`.
