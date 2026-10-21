# Open items of data

Items of group A and of the constants and arrays of the elaborator, each
closed with its commit or moved to the next round with why. L<n> is the
line of an entry of `findings.md` at `12e2a18`, and a letter one claim of
it.

## Paused here

Branch `classes-atkt1t-3vnbt3`. Its last commit is a `wip:`. Everything
before it on the branch is finished; the trunk holds up to 4483c6c2.

- **What is chosen at compile time belongs to a definition** (lang.md
  2.15). Decided with #238. Written: 7c1af0a5, narrowed for `const U`
  results in ea0da7a8, with the rationale 2.15 entry and the LUS2018 row
  of section 8.
  - **Core check, in progress:** the `wip:` commit 11bcab3f, untested, may
    not build. It holds a new `lus_core/src/check/chosen.rs`, changes to
    `check/usage.rs` and `check/mod.rs`, and two drafted check/fail cases,
    not blessed.
  - **To do:**
    - one predicate, "chosen at compile time": `binder.key`, a `Type`
      binder, a binder of a family of types, of a function that runs, not
      in a global that `runs_in_checker`, not in a `0` or tracked function;
    - refuse it on a lambda or a `Fix`;
    - refuse a binder or result in the program whose type holds a function
      type with one, at any depth, as a `Rules` table of `walk.rs`;
    - the error at the `const` prefix, with the data of the elaborator's
      other LUS2018s (elab asked);
    - tests: `Allocator` through a key stays accepted; one refusal per
      position; the programs that reach the backend's LUS9003/LUS6002
      today stop at LUS2018 (samples in the session scratchpad
      `tyfn/`: c1, c1b, c2, c3, d1, d2, c5, plus erased c4e and c5d,
      accepted); an accepted top-level key needs a runtime input too, or
      it is LUS2028.
  - **The other sides:**
    - kernel (#287) has the text and writes its own;
    - elab (#239) is building the `const U` result refusal, which is
      syntactic, and needs nothing from the core.
- **L471b**, decided and written: lang.md 1.3 rule 6, 6a6b14e1, with
  rationale 1.3.
  - **Core, not started:** one change in `check/action.rs` `fill_actions`.
    A call through a parameter or a field of a key counts as a mention of
    an action by `acts_by_type` on the callee's type. The walk is untyped,
    so it must carry the types of the binders it passes: telescopes, and
    the fields of a branch.
  - The elaborator reads `fill_actions` and `acts_by_type`, and the backend
    reads `binds_a_new_value`, so they need no change of their own.
  - Kernel and elab have the text. Backend (#243) adds a build case, `via`
    called twice through a key with a counting `take`, once the core
    commit lands.
- **LUS4026, core side, not started.**
  - The order an instruction admits (4.10) is checked only in the
    elaborator (`lus_elab/src/call.rs` `orders_admitted`).
  - Add `AtomicOrder` and its five constructors to `Known` in
    `lus_core/src/library.rs`. Kernel (#287) writes against `Builtins`
    fields `order`, `relaxed`, `acquire`, `release`, `acquire_release` and
    `sequential`.
  - Judge a closed order at the call, and one that rests on keys at each
    call of the enclosing global, memoized by (global, key values).
  - Reword the LUS4026 row: "an order that rests on keys of the function
    the call stands in is judged where that function is called, in each
    copy".

## Open

- L651b: the `Frozen` fact of a constant names only the outer array. A
  nested array, or a record holding one, gives LUS7001 or LUS4005; a read
  `r = m[1]; r[1]` of a nested top-level constant gives LUS9003. Sites:
  the kernel's `Form::ConstantFrozen`, the core's `At::constant` and
  `At::closed_value`. A read at a runtime index of a nested array is
  LUS4005 even for a plain local, `c: Array(Array(u64, 2), 2)`. It follows
  L644e, whose naming reaches any depth.
- L547d, L644a: `.ref` of a key works at one level; `pair.rest[1].ref`
  gives LUS9002 after 64 moves, in `lus_elab/src/memory.rs` (`bind`,
  `in_constant`, `frozen_fact`, `bind_address`). That is the backend's
  code; to settle with it.

- L471b, decided: rule 6 of 1.3 gains the clause both checkers follow for
  erased functions. A call through a function value is a term only where
  the value is held at `0`; a call through a parameter or a field of a key
  is an action where its function type allows one. To do: the clause in
  lang.md 1.3 and rationale.md 1.3, the core's action walk, the text to
  kernel and elab, and backend's check that it lowers the same.
- LUS4026 (left.md:25): the order an instruction admits (4.10) is checked
  only in the elaborator; the core checks it too, and the kernel from the
  text.
- left.md:38: `x = const { memory.index(at = table.ref, i = 1) };` at the
  top level is LUS9003.
- L318d (left.md:40): LUS2028 names a subterm that is not maximal
  (`lus_core/src/check/closed.rs`).
- left.md:76: the core's rational step may read a derived integer fact
  with no unknown, which 3.1 refuses. To settle, and fix if so.
- left.md:84: `Builtins::nat_of_u64`; `Fact::name` and
  `memory::gives_back` as strings; one path of an address (M4);
  `Builtins` as a lookup (M7). Fix what simplifies, record the rest.

## Moved to the next round

- The cost of many reads of one constant: the fact of each read names the
  constant (2.10), so a hole compares its goal with the fact of every read
  before it, and twenty reads take about 1,157,000 calls. An index of the
  hypotheses in scope by head and closed arguments in
  `lus_decide/src/contents.rs` `Run::by_hypothesis` would cut it. Moved:
  the language comes before the speed of the checker.

## Closed

- L837a (eaf7dab), L471a at one level (6421505), R1857b in the core
  (9c73ec8).
- L471a nested: the value form drops the casts of the items, and a `const`
  where an array is expected is checked against the array (514dd82).
- Closed on `049876a` before any change here, each tried again: L208b
  (`.ref` of a constant that is not top level), L208c (a top-level array
  constant copied to a local), L208d (an erased local array as a plain
  binding), L224a (a static cell with an array literal), L224b (a key given
  an array literal), L1032 (a top-level array constant in an erased
  position).
- L51 is no defect: 2.11 now makes a literal at a key's sign or width one
  literal per copy, checked against every type the keys can give, and
  `rationale.md` 2.11 rejects the goal of 3.1 the entry asked for. `0`,
  `1` and `255` at `Integer(.Unsigned, width)` pass; `256` is LUS2015.
- L644e: a top-level constant kept folded in a type (2.10). Core: the
  branch `folded`, merged in 4836f0d. Kernel: walk's df98a4a9, and
  cc1ecd3, where a constant is a value in hand. Its value is shared across
  mentions in a6485ce.
- L564b is no defect, by 1.2 and rule 6 of 1.3. A call that gives a new
  value is LUS4021 in a type, and an erased function holds its function
  binders at `0`, so no bound value is read back into a type. The search
  for it found that the core did not read the declared result type of a
  function that runs, nor the type of a declared one: aa13ca7, with tests
  in 26efe33.
