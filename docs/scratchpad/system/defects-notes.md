# Defects notes: where the two checkers disagree, and defects of the compiler

Base `5f3276a9` of `research/defects`. The items are those of
`allocator-notes.md` (7 to 14), the README's list (R1 to R13), the open
items of `driver-notes.md` (D1 to D4) and `layout-notes.md` (L1, L2), and
two sent while the work ran: the meet defect of `machine-notes.md`, and
`eq(x, 5)` from the trace branch. Each was reproduced on this base first.

## Fixed

- **11. A type that holds itself further on at each level** — `e6bb6220`,
  both checkers, lang.md 3.6 and 4.8.
  - Each level was compared with every open one by conversion, and
    conversion compares two chains of `add` call by call before it unfolds
    them: about 120 s in the checker and 15 s in the kernel for one
    declaration, with no error.
  - Both walks now force the parameters first: two stuck variables that
    differ, or one variable with spines of two lengths, are never
    convertible, so conversion is not asked. The rule is unchanged.
  - The original shape, `Holds(block, lo, chunks)` with `more:
    Self(block, add(lo, k), after)`, checks in 0.7 s and 17 ms. Fixture
    `build/a_type_that_holds_itself_further_on_at_each_level`; test
    `a_type_that_holds_itself_further_on_is_declared_at_once` of
    `tests/kernel.rs`, bound 10 s.
  - The arena should not go back to it. With `lo` an index that each
    constructor binds, the walk meets `Self` at once. With `lo` a
    parameter it reads 256 levels to the limit of 3.6 for every
    declaration that holds `Holds`: correct now and fast, but work for
    nothing.
- **10 and R13. A `0` on a function its result erases already** —
  `c2c0532d`, `2cab9051`, the checker was wrong, lang.md 1.2 and 2.5.
  - The checker asked LUS2018 of the type of a definition only; the kernel
    asks it of every `0 function` it types. The elaborator now asks it
    wherever the type is written (`function::zero_mark`), with the rule on
    the binders used once.
  - The prelude (and the steps of its ladder) wrote that `0` on four
    lambdas given to `cong`, because `function (d: Nat) -> Nat` did not fit
    `0 function (x: A) -> B`. lang.md 2.5: two function types are one when
    they are of one kind. Conversion now reads it so (`09b5ecdc`, below), and
    the four marks are gone.
  - Fixture `elab/fail/a_zero_function_written_inside_a_definition`.
- **The meet defect of `machine-notes.md`** — `7965e842`, the checker was
  wrong, lang.md 2.6 and 2.7.
  - A binding with exits in a block that is a value: each branch after
    `else` is an end of the block and a branch of the `match` the binding
    is. Both were entered as paths of one place, so the end gave its tokens
    twice: the first ask took the `Host`, the second found none (LUS4023).
  - `meets::enter_path` pushes no frame for a body whose ends the frame
    around it ends at already (`ExitFrame::ends_at`).
  - Fixture `build/an_exit_before_a_call_that_gives_the_host_back`. The
    async bodies of the machine branch were not tried here.
- **8. A call that reads a cell whose type holds the token of an instance**
  — `96a5a484`, the kernel was wrong, lang.md 1.3 rule 2.
  - Smaller than in the allocator notes: `Held = type (K: Kit = kit) {
    Held(n: u64, m: u64, gate: K.Gate) }` and a call that finds the access
    of a local `Held`.
  - The kernel reads the class of a former as a formula over its
    parameters. `gate: K.Gate` became a constant, a class not known, so
    `Held(kit)` had no layout, and the evidence of a `Full` hole naming that
    layout did not convert. A field whose type is a parameter with a
    projection or a call after it is now `Formula::Field`, read at the
    instance (`class::Walk::field_at`).
  - Fixture `build/a_call_reads_a_cell_whose_type_holds_a_token_of_an_instance`.
- **9. `depth(P)` where a part of `P` is not computed** — `e6d0f30d`, the
  kernel and the sentence of lang.md 3.6.
  - The sentence said such a part leaves `depth(P)` an atom; the rationale
    says `depth(P)` in any goal means the number the goal form reads, where
    the part is a bound, `depth` of it. The rationale's reading is taken:
    `depth(Alloc(at, heap, part))` is `depth(T)`. lang.md and rationale.md
    edited in place; the kernel's `arith` `depth` follows, and keeps the
    atom where the part is `P` itself.
  - Fixture `holes/ok/a_depth_with_a_part_that_nothing_computes`.
- **14. `size_word` of a type with no layout here** — `e4e535e0`, the
  backend, lang.md 5.
  - The backend lays the type out first: LUS6002 at the call, with the
    length that runs, in place of LUS9003. Section 5 names `size_word` and
    `align_word` among what lays a type out.
  - Test `build_of_the_size_word_of_a_type_whose_length_runs_is_lus6002` of
    `tests/cli.rs`.
  - Follow-up: the message ends "allocate it", the advice for a local. For
    a size, the advice is to multiply the size of the element by the count.
- **R1. The kernel refuses the content equation at the `self` of a fill
  loop** — `698b8842`, the checker (`lus_decide`) was wrong, lang.md 2.10
  and 3.2.
  - The decider took `cong` at the type of the node, `cells: Array(u64,
    n)`, while the position of `update` declares a list and the proof was
    the hypothesis on the cells, an equation at the list. The checker does
    not type the terms the decider writes; the kernel does. Where an erased
    array stands for a list and the chain proves its equation at the list,
    `cong` is now taken at the list (`proof::at_declared`, `proves_at`).
  - Fixture `holes/ok/a_loop_fills_an_array_and_its_content_follows`.
- **R6 and R5. A loop whose array state starts from a closed `[0; 256]`** —
  `d05fba88`, the checker, lang.md 3.1 and 2.8.
  - The read of the scope for tokens and facts goes down `Filled` of the
    closed array, a tuple 256 deep, and compared each record type with
    every one above it: four minutes, then LUS9002. Only a declared `type`
    can hold itself, so only it is compared, and only with the same former
    (`tokens::walk`).
  - 256 cells: 0.3 s. 4096 cells (R5): no error, 11.5 s. What is left at
    4096 is the walk copying its path at each level (`Rc` slices of steps
    and projections): quadratic in the depth, not traced further.
  - Fixture `holes/ok/a_loop_over_a_closed_array_of_256_cells`; test
    `a_loop_over_a_closed_array_is_checked_at_once` of `tests/kernel.rs`.
- **R4. A CRC table as a `const`** — `25289e52`, the checker, lang.md 1.3
  rule 2.
  - Today it ran out of the 10,000,000 steps of a `const` (LUS9005; the
    README had LUS9002). The run of a `const` asked the class of each
    binder by reading `Filled` of the cells through its body, a tuple as
    deep as the array, at each turn. A call of a definition whose type ends
    in `0 Type` or `* Type` now has that class, read off the sort
    (`strict::class_by_head_at`).
  - 256 entries: 0.25 s in the checker. Open: the kernel's re-run of the
    `const` (`strict::agrees`) takes 4.2 s at 256 entries and grows as the
    cube; its time is in `whnf` unfolding globals.
  - Fixture `build/a_crc_table_built_by_the_checker`.
- **D3. A start's decided hole** — `dc548031`, `a680e69f`, the checker was
  wrong, lang.md 3.1.
  - A goal `rules.Inv(.Some(value = 1))`, a field of a record that gives
    `PartLe(p, 1)`: the checker read `PartLe` only at the head before
    anything unfolded, and forced the rest to the cross products in `Nat`;
    the kernel unfolds call by call up to `PartLe(1, 1)`. The checker now
    does the same (`translate::part_order`, sharing `order_call` with
    `int_order`).
  - Fixture `holes/ok/an_order_of_parts_reached_through_a_field`.
    `std/driver.lus:615` still writes `holds = le_succ_both(le_zero())`; it
    checks without it now, and was left as it is.

- **D1. A function of a record that takes only a counts-as token** —
  `974583d0`, both checkers and lang.md 1.3 (rules 2 and 6), decided so.
  - A type that counts as `tracked`, `P` with `P: tracked Type` or `O.Right`
    of sort `tracked Type`, is now read as one known to be used once
    wherever a binder or a result makes an action or a kind of function:
    the core's `erased::used_once_under`, the kernel's `class::acts`
    (`Class4::Absent`). lang.md states it under rule 2; the rationale entry
    on what makes an action says why.
  - `lus check` of `std/` and `examples/` gave no error: no change in the
    library, and no pattern became unwritable.
  - Fixture `build/a_call_through_a_function_of_a_record_on_a_tracked_type`.
- **D4. A function whose result is a variant of no size** — `09ff9747`, the
  checker and lang.md 3.3.
  - 3.3 defines no size by the layout, and section 5 lays out a type whose
    every constructor but one is never built as that one, with no tag. The
    bullet for a `type` asked for no tag by its result types alone, and the
    checker's `NoSize` followed it (`nosize::formed`); the kernel, which
    answers by its layout, and the backend's layout read none. The checker
    now asks `layout::built_alone` first, and the bullet says so.
  - The backend needed no change: once `NoSize` answers, its walk lowers
    the value as nothing on the path it had.
  - `std/workers.lus` drops the byte `ended` of its worker's result; the
    RIR of `build/tasks_on_the_threads_driver` loses it. Fixture
    `build/a_thread_gives_back_a_result_of_no_size`.
- **Two function types of one kind** — `09b5ecdc`, both checkers, lang.md
  2.5.
  - Where one is written `0` and the other's class is computed, conversion
    reads the kind of the computed one, with no type for the variables in
    scope (`Conversion::one_kind`, `lus_kernel::conv::one_kind` under a
    context of locals whose types say nothing): a type variable leaves it
    running, so one kind holds whatever the variables stand for.
  - The elaborator's rule for a lambda written with its signature
    (`expr::of_the_kind_asked`, from `c2c0532d`) is gone: conversion covers
    it. Fixture `build/a_function_value_of_one_kind_with_a_zero_function`.
- **Formatting** — `a9fe3e96`, `style: cargo fmt` of the eight files the
  base left unformatted.

## Obsolete on this base

- **7. A fact on a whole type.** Both checkers accept the repro as written,
  and with `Vec(items, T = T, A = A)`.
- **12. A token search too deep in the arena's `open`.** With the hand
  written `cast` removed and `offset_whole` in scope, the arena checks, in
  less time than with the cast.
- **R2 and R11. A recursive function with an inferred measure that takes a
  token.** It checks with an `Access`, with the `Host`, and with the `Heap`
  where each level allocates a cell and frees it.
- **R3. A read at `i * dim + k` under `Eq(nat(dim), 128)`.** Checks.
- **R7. The fill example of 2.14.** Checks as written: the text was updated
  since (`Content.Init`, `fill_step`, `fill_done`).
- **R8. A token out of a loop result whose type mentions an erased field.**
  With the access found after a read, it checks. Naming it after a read
  that took it is a double use, as it should be.
- **R10. Cutting a block of a closed count.** `cut` of an array of 4096
  cells at 2048 checks in 0.24 s.
- **R12. The RIR snapshot test passes when the snapshot is missing.** A
  missing snapshot now fails ("snapshot missing").
- **L1. `cargo test -p lus_elab --lib` fails on LUS1002.** 120 passed.

## Working as lang.md states

- **R9. A range search cannot name `[c, 2c)` of a block of `2c`.** lang.md
  3.2: "the two counts are the same by computation, and a program that
  names a range a cut left writes its count as the cut leaves it". The
  error says it: write `count = sub(mul(2, c), c)`.

## Open

- **13. A stuck `match` compared by the environment it captured.** Both
  checkers refuse `Eq(held_of(rest), held_of(.Pieces(variable_join(.Free,
  rest.book), n)))` with `held_of(state) = match state.book {…}`: the
  checker compares the entries the `match` names (the hypotheses of its
  branches name `state`), the kernel the whole environment. Both sides
  reduce to one term. Comparing the branches instead risks no end (the
  checker's comment records that on `vec.lus`). lang.md says nothing of
  this. The arena's `held_of(book)` is the way around.
- **`eq(x, 5)` on a value read from a closed literal (from the trace
  branch).** Not reproduced on this base. An index computed by `match x ==
  5` with `x = xs[0]` of `[5, 6, 7]` converts in both checkers; branches
  that leave a token at two indices are LUS4023 here. lang.md 2.10 decides
  it for the checker: "the value read is the content read, by conversion",
  and `eq` reduces on two literals. The fix is in the kernel of that
  branch, where it reads `eq(…, 5, 5)` stuck.
- **A some-type at an explicit instance (found narrowing 8).** `Held =
  type (K: Kit) { … }`, `box: Held(kit) = .Held(…)`, then `last(at =
  box.ref)` with `at: Ref(Held(kit))`: LUS2001, "expected
  `Ref(Held(kit))`, found `Ref(Held)`". With `K: Kit = kit` as a default it
  checks. Not traced.
- **D2. Equality holes and a projection of an instance.** `naps_ask` is no
  longer in `std/` or `examples/`; not reproduced.
- **L2. The kernel's `record_layout` and the levels of `closed_laid`.** The
  tuple and the former cases open their fields at the depth of the
  context and push them in order, so the levels agree there. A former laid
  out under the empty context with an argument that names an outer
  variable could meet a field at that level; conversion's layout reads
  such a variable as not known and stops. No program found that breaks.
- **Costs for later.** The kernel's re-run of the CRC `const`
  (`strict::agrees`) takes 4.2 s at 256 entries and grows as the cube, its
  time in `whnf` unfolding globals. The loop over a closed array of 4096
  cells takes 11.5 s in the checker: the read of the scope copies its path
  at each level.
- **The arena's time.** On a machine at load 17 the arena takes 12 to 15 s
  in the kernel with this branch and with the base binary alike; no
  difference shows at that noise.

## Pending, from `research/machine` (`machine-notes.md`)

Not reproducible here until that branch merges:

- a lambda in a curried erased field that the kernel refuses;
- a capture of `args` that the checker accepts without `Objective` and the
  kernel refuses;
- `memory.move_out` of a whole some-type cell giving LUS7001 or LUS9003;
- a field marked `0` that makes the kernel refuse four types.

## Tests run, second part

After `09b5ecdc`, once, one filter per command:

- kernel agreement: 202 passed.
- `--test kernel_library`: 45 passed.
- `cargo test -p lus_testkit --test sections`: 7 passed.
- `lus check` of `std/` and `examples/`: exit 0, after each of D1, D4 and
  the conversion by kind.
- Each new fixture with its own filter; the one of one kind seen failing
  with the base binary (LUS2001).

## Tests run, first part

Once at the end, one filter per command, after `2cab9051`:

- `cargo test --profile checked -p lus_cli --test kernel --
  the_kernel_refuses_nothing_the_checker_accepts`: 195 passed and the four
  ladder steps failed (the `0` marks); after `2cab9051` the ladder filter
  passed, 8 of 8. 199 runs in all.
- `--test kernel_library`: 45 passed.
- `lus check` of `std/` and `examples/`: exit 0 (also run after each fix
  that touched a checker).
- `cargo test -p lus_testkit --test sections`: 7 passed (after
  `a680e69f`).
- `cargo test --profile checked -p lus_elab --test ladder`: 5 passed;
  `--lib`: 120 passed.
- Each fixture added, with its own filter: green, and each seen failing
  before its fix where it was a refusal or a time bound.

Not run: `check.sh`, clippy, `cargo doc`, the full suite.
