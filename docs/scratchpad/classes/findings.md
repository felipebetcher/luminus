# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the next agent that writes it

Everything found before the sixth pass is written, but these:

- **Section 8**: three codes, LUS3007, LUS4026 and LUS4027, with their
  constants, in the commit of the lane that raises them.
- **3.1, 5, and the forms**: the guarded facts of `size`, one pass for
  `p > 0` and the bounds, `part_*` on literals, a read of a record as one
  load for each leaf, what `End` gives, what a cut gives of a `tracked`
  field of an `.Uninit` content, the order of the tuple of a dependent
  field's cell. The entry names the report of the kernel as its source, and
  the report is not in the tree: each needs its sentence from the lane that
  found it.
- **`rationale.md`** has no entry for `AtomicUpdate`: no reason was given,
  and the rule has no signature to read one off.

Found by the sixth pass, and not fixed:

- **3.1, `Int` in the problem.** The text of the problem does not say how
  `int(x)` of a signed `x` is stated (the decision is below). Nor does it
  give the facts of `int_div`, `int_rem`, `int_floor` and
  `int_mod` by a literal, which 3.1 now names as interpreted, nor of
  `magnitude`. `half_up` of `widths.lus` and every shift of a signed
  integer rest on them.
- **3.1, `align` in the kernel.** The text makes `size(T)` and `align(T)`
  atoms to the kernel, and `tagged.lus` is decided from `align(u64)` being
  eight (the decision is below).
- **3.8, a `* type` over a fact.** "A type of class `*` is objective", and
  `Dec(In(v))` is of class `*`: its `.Yes` holds a fact of one thread, and
  a content that mentions one gives it to the thread that opens it.
  Decided: no class is objective by itself. A declared type is objective
  by the list; a `type` and a tuple type of any class when the type of
  every field of every constructor is, erased fields too; a type variable
  of any sort is not decided, and generic code takes `Objective(T)`, which
  a call decides at its `T`. `Array(T, n)` is objective when `T` is.
- **2.10**: a length that is not decided is LUS3001. Decided as written.
- **2.3**: `Guarded(P = Q)`, with `P` a positional type parameter written
  by name and `state` left out, is a some-type, as `Vec(T = u64)` is.
- **2.11, a literal at `Integer(sign, width)` under keys that are not
  closed.** Decided: a literal owes that it is in the range of its type, a
  goal of 3.1; with closed keys it is computed, and with open ones it is
  decided from the facts in scope (`0` fits every width).
- **3.1, `Int`.** Decided: an unknown of the integer sort stands for a
  `Nat` and carries `x >= 0`, or for an `Int` and carries nothing, and the
  problem says which. **`size(T)` and `align(T)`** at a closed `T` are
  numbers in both checkers, by the layouts of section 5.
- **2.13**: a some-type and a record of the same fields are two types;
  equality "up to renaming of fields" does not rename `self`. **2.10**: the
  cell of a local stands only as a binding, which gives its frame mark an
  end, and a cut taken apart is bound first. **Rule 6 of 1.3**: `x: tracked
  T` with `T: Type` makes its function an action by type. **3.8**: a
  declared type of class `*` or `0` that the list does not name is
  objective; 3.8 and the row of LUS4028 still say "class `*`" and "`0
  Type`" where the rule is any sort; "a call of a definition that does not
  reduce when its body is" is not what the checkers do (not decided, in
  3.8; an atom, in 3.6). **3.6**: for a `type` only its fields reach, for a
  declared former its type parameters; a `Mask` whose bound is an earlier
  field is refused (LUS3006). LUS3006 is a content that reaches a `Mask` at
  or above the level, not "an invariant of its own level". **Section 8**
  has no LUS4027, and needs none: `Runs` says it with a type.
- **3.5, `Valid` forges a proof.** Bytes are `Valid` at a type of one
  constructor when the bytes of each field in the program are, so
  `from_bytes` at `(n: u64, ok: Lt(nat(n), 10))` gives a value with a false
  `ok`. Decided: bytes are `Valid` at a `type` or a tuple type only when it
  has no erased and no tracked field; a value with a proof is built by its
  constructor from the plain tuple of its fields. **2.10**: a `Byte` value
  is a number or a piece of an address; a byte nothing defined is the
  content `.Uninit` of its cell and no value, so padding is `.Uninit`.
- **Section 5**: what C type an integer is (`uN` is `uintN_t`, `iN` is
  `intN_t`, `Byte` is `unsigned char`; `Unaligned(T)` by value crosses as
  `T`, and a record with such a field as the packed C struct); `Unaligned`
  is missing from the list of declared types with a layout; a shift owes
  the count in range on both signs.
- **4.8, LUS4024, decided with the code.** An `Opened` is held from the
  call that gives it to the call that takes it (written). A binding with a
  pattern that one constructor fits is no jump and may stand (written).
  A read or a write of a cell, and the frame of a local cell, run: they are
  refused as any call that runs, and so is a machine operation in an
  argument of the instruction, which is computed before `open`. An `Opened`
  whose kind is not forced, `kind: Kind`, follows the rule of `.Atomic`.
  The row of section 8 does not name `.Sequential`.
- **3.6, a `type` that holds itself.** `Self` at all the same parameters
  reaches nothing more; the former at other parameters reaches what it
  reaches there, and a reach that does not end is a limit. A bound that is
  a binder inside the type is never below a level. **3.8**: a sort is
  objective, a `Type` as a field holds no token.
- **Rule 6 of 1.3**: a call of a tracked function is no term, whatever its
  type: with `P, Q: tracked Type`, `step: tracked function (held: P) ->
  (got: Q)` has no binder known to be used once by the letter. **2.13**:
  two some-types are equal up to the names of the fields left out, so
  `(n: 0 u64, self: Rows(n))` is the cell type `(cap: 0 u64, self:
  Rows(cap))`. **Section 5**: a `.Sequential` store on arm64 is `stlr` and
  `dmb ish`, after a `compare_exchange` whose success order is
  `.Sequential` too, done or not; `device.read` and `device.write` are one
  volatile access for each leaf.
- **4.8, the mask a step lends.** The model proves each move of an
  `.Atomic` or `.Sequential` invariant with a second token, the shared mask
  that one step of the machine lends and takes back, and proves that no
  statement with the thread's `Mask` alone is true. Decided: the library
  keeps its one `Mask`; the rule of what stands while such an `Opened` is
  held is what supplies the lent mask, and 4.8 and its rationale say so.
  With it, decided from the kernel's reading: a function that runs neither
  takes nor gives the `Opened` of an `.Atomic` or `.Sequential` invariant,
  only a tracked function passes it on; there is one count of instructions
  while any such `Opened` is held, so a nested invariant shares it, and a
  tracked call that takes one and gives one does not start it again. The
  text does not name erased calls, constructors and `resolve` among what
  is admitted, nor a list literal, a lend or the address of a field.
- **4.2, `main`.** Nothing says `main` may not be called; a call of it
  would get a second `RootMask(first)`. Decided: `main` is called by
  nothing, itself included. Which `main`: the one of the root module.
  **4.8**: "mentions" of LUS4025 does not read a function type nor the
  `Give` and `Get` of a `Trade`; a generic `f(S, state: S)` that spawns is
  not caught at `S = Mask(..)`. **2.12**: no code for a literal whose keys
  are not closed (LUS2002 today) nor for a negative literal at an unsigned
  type (LUS2015) or at `Nat` (LUS2001). **2.10**: `array_eq` is written.
  **Section 5**: the alignment of an integer, of a `Ref` and of a `Byte`,
  the size and place of a tag, the size of a record with no field left, of
  `Thread`, of a function value; which convention a call through a
  function type uses for a binder given back in place; a tail call in a
  cycle whose two functions do not give the same fields back in place is
  no jump; a `pub` constant is no data symbol; what C prototype a `pub`
  definition has.
- **4.9, a prophecy is resolved beside the instruction.** `prophecy.resolve`
  stands between `open` and `close` with the one atomic instruction and is
  not counted by LUS4024. **4.10**: `fetch_add` and `fetch_sub` owe that
  the rule has no `.Held` value. **2.12**: `==` on the addresses of two
  live cells decides whether they are one cell; the text says less.
  **Section 5**: a `.Sequential` store on arm64 is followed by a full
  barrier until the model states RC11's order.
- **4.9 and section 6** name `AtomicUpdate`, which `trade.lus` does not
  have (the entry of "waiting" below).

## `std/` and `examples/`, taken by the next agent that writes it

- **`lend` of `vec.lus` takes `flat: Lt(depth(T), 1)`**, so a `Vec` of
  a `T` that reaches a `Mask` is not lent. The general form puts the
  depth in the trade, `bound = depth(T)`; nothing uses it yet. A program
  that names the range after a cell writes its count as the cut leaves
  it, `sub(sub(n, k), 1)`: a count spelled another way is an error that
  says nothing of why. The checker should say it, or write the counts of
  its cuts in one normal form.
- **`ghost.lus:252`, `step`** captures `from: S` with `S: 0 Type` and no
  `Objective(S)` in scope (LUS4028, reported in every file that imports
  it): the lambda takes `from` as a binder, or the fact is in scope.
- **`atomic.lus`, `fetch_add` and `fetch_sub`** owe that the rule has no
  `.Held` value, `no_turn`, and not only that the present value is `.Open`:
  an update may land right after a `.Held` write that is not the last. The
  model proves `cell_rmw` with that premise.
- **Generic code that puts a `T` in a content any thread opens** takes
  `objective: Objective(T)`: `arc.lus` at least.
- **No example uses `device.lus` or `eq_ref`.** `Int` has no lemma.
- **Every body of `mutex.lus` and `arc.lus`** is one reading of the rules: no
  checker has accepted it, nor `dlist.lus`, nor the four examples of
  threads. The same holds of what the sixth pass wrote: `length_take_any`
  of `prelude.lus`, `aligned_bytes`, `unaligned_at`, `numbers_len` and
  `content_bytes` of `bytes.lus`, `with_address_back` of `memory.lus`, and
  the bodies of `tagged.lus`, `halves.lus` and `widths.lus`.
- **`ghost.lus`**: only `Variable` is written of the fields of a `Law`: a
  map and a multiset have no form under `Eq`. **`trade.lus`**:
  `AtomicUpdate` is not written.
- **`threads.lus`**: `mutex_counter.lus`, `flag.lus` and `arc_shared.lus`
  still abort where `spawn` gives the state back. `halves.lus` goes on.
- **A list given for an array** owes its length (`lang.md` 2.10). The
  signatures of `memory.lus`, `bytes.lus` and `vec.lus` were brought to the
  rule. The bodies of `vec.lus` were not read against it: `grow`, `push`
  and `lend` give contents by `append`, `take` and `drop`, and each length
  has to be decided there.
- **`Fits`** is a name of `machine.lus`, in scope in every file, and of
  `ghost.lus`. `arc.lus` takes the second by name and hides the first.
- **`machine.lus`**: `int_inj` is over a signed type only. On an unsigned
  type it follows from `nat_inj` and `int_nat`, and no lemma says so.

## `compiler/`, taken by the next agent of the core lane

- **From `grow` and `lend`**: a result left out at an exit below part 1
  is still LUS2001: conversion has no eta for tuples, in the core and in
  the kernel, and a mend below part 1 gives only the content of the
  shell, so `Access(v, held, p)` is not `Access(v, (held.items,
  held.self), p)`. `Term::Array`, `Term::List` and `Term::Repeat` are
  read by `lus_decide/src/proof.rs` as mentioning what their parts do
  (they blocked congruence at `from` of `at_offset`).
- **For `words.lus`** (the moves between a cell and its bytes are built:
  `as_bytes`, `as_value`, `as_uninit`, with `placed` called inside the
  move): `size(u64)` is an atom to 3.1 in the checker
  (`arith/translate.rs` says "the layouts are not known here"), so
  `freeze_bytes(count = 8, ..)` cannot owe `Eq(8, size(u64))` and the
  read at line 30 is LUS4005. Behind it: `Valid(T, bytes)` is taken only
  from a fact in scope; the decision of 3.5 is not built in the checker
  nor the kernel (a new `Evidence` variant, which the kernel matches
  exhaustively). Behind that: LUS9003 from a definition keyed by level
  that `known_at_index` leaves and a renumbering of `Ctx::rename` lands
  on, with the whole example. No test for a request at a range of
  `bytes_of(at)`. The checker writes `const A` for a key given a key only
  after an `as` pattern; without it the call carries bare `A`.
- **For slice 6, from `table.lus`**: a function with a `const` result
  is LUS9001 (`call.rs`, "the checker, which has no memory yet").
  `strict.rs` stops at `Stuck::Cell` for a function that runs with a
  cell; it needs cells and addresses as values, the `Cell` and `End`
  forms, `read`, `write`, `set` and their `_at` forms, the allocators and
  `checker_heap`, and the write-back of an array as a value form; the
  call then settles as a `const` does, with LUS2033 and LUS2034; the
  kernel computes every `const` again and builds the same memory from
  the text. `.ref` of a constant is LUS9001 for a top-level constant and
  LUS2038 otherwise: it needs a core form for the address and one for its
  `Frozen` fact, as a string literal has, and read-only data in the
  backend. A top-level array constant copied into a local is a mismatch
  in the kernel (`contents(u64, table)` with `table` an `Array`). `items:
  0 Array(u64, 8) = [0; 8];` as a plain binding is LUS4001, "used more
  than once": an erased local array is taken for a local with an
  address.
- **Static memory, left by the code**: a cell whose value is an array
  literal passes the checker and is LUS7001 in the kernel, as any key
  given an array literal is (`pick(i = 1, table = [1, 2, 3])` with
  `table: const Array(u32, 3)`): the checker wraps it as a `const` whose
  value form is a list of contents. An operator inside the value
  (`value = 4000 + 96`) is LUS2002. A field step through the name of a
  cell (`mut point.y = 9;`) is LUS2011. A cell that fails to elaborate
  makes `main` report LUS4018 where "not checked" is due. The closure of
  3.2 can still emit a `cong` over a bare list under `Init(Array, x)`
  where the goal itself is an equation between two contents of an array;
  no cast asks that goal now.
- **From the reads through a record at a part**: `known_at_index`
  defines `got` before the pattern, trusting that the core solves the
  same equation; the closed pass binds every `Let` with `push_defined`
  where typing uses `push_let`, which gives no definition to a call that
  is no term; the value inside an asked `.Init(v)`, and the values other
  moves carry across a rewind, can hold unknowns that the rewind undid
  (only the type of the cell is rewritten, `at_cell_type`); `occurs` of
  `index_unify.rs` now reads an array type through its two parts, which
  also reaches `Matcher::mentions_an_unknown` of `nosize.rs`. A record
  freed with a field used once still in it is LUS3002, not the LUS4006
  of 2.10: no `free` reaches LUS4006 today. `drop` of `arc.lus` is
  LUS3001 at 1280 (`Eq(nat(left), 0)`); `pop_front` and `pop_back` of
  `dlist.lus` are LUS4023 at 507 and 672.
- **`dlist.lus` takes 17 to 23 s in "types and holes"** (46 s on a
  loaded machine), and the test of the kernel over the library gives a
  file 120 s for it. Nothing measured yet. The cache of renamed binder
  types in `Ctx::closed_over` is cleared on `clear_locals` and trimmed on
  `rewind` only, with no drop at a new definition; the first `quote` of
  `Ctx::rename` still runs with the definitions of branches in force.
- **The work of checking**: what a goal reads of its scope is read once
  per scope, and `lus_cli/tests/work.rs` bounds the checker's own count
  (N statements, `grow` of `vec.lus`). Left: `tokens::scan` walks every
  token in scope for each request, and `path::fields_of` opens a record
  telescope per candidate, so past a hundred statements the cost per
  statement grows with the scope (N=160: 4.2 s); the same goal is asked
  several times in one scope (`same_address` asks `Eq`, then `Not`, per
  candidate, and a retried statement asks all again), with no memo, since
  the store is not interned. `grow` of `vec.lus` reports LUS2001 at line
  244, `.None { (room = .No) }`: expected `Access(vector, ?)`, found
  `Access(vector, held)`, which LUS9002 hid.
- **Rule 6 of 1.3 is on for a value of class `1`** (the flag is gone).
  A call found to be no term is bound in front of its statement by a
  rewind of the hoist point (`ElabError::Bind`); each point with a call
  takes a checkpoint, cost not measured. Left: a top-level value has no
  statement in front, and `pub top: u64 = close(h = open(x = 1));` is
  LUS4001 "used more than once" where the same in a body passes; the core
  takes every binder a function type brings itself as held at `0` and the
  kernel goes by the kind, so `function (f: function (x: u64) -> u64, h:
  Eq(f(1), 2)) -> u64` passes the core and not the kernel (the kernel is
  right); the core still has the LUS6001 logic for a `0 function`
  declaration with nothing of a size, and the kernel refuses any mention
  of an erased declaration where code runs. `set` of `vec.lus` casts the
  access to the block along an equation of lists with a family over
  `List(Content(T))`: 2.10 asks the family over the array, through
  `array_eq`, and the kernel refuses it. `content_length` reads `take(k,
  c)` as `sub(k, sub(k, length(c)))` where the text writes
  `sub(length(c), sub(length(c), k))`. `table.lus` line 39: `[0; 8]`
  given for an erased `Array(u64, 8)` against the content of the cell,
  LUS3002 with two sides that print the same.
- **For slice 2, not started**: the facts the checker states of the
  tokens in scope (`fn facts` of `memory.rs` is empty): `tagged.lus` line
  37 needs `placed`, with `Aligned` read by 3.1 (`align(u64)` is an atom
  there). A field of a call of a definition is one leaf in the closure of
  3.2 (of a declared function it is read through). The conditions of a
  step of the contents do not identify `nat(len)` with `nat(held.len)`
  through an equation at `u64`. No split on an undecided `Eq(i, j)` for a
  goal that is not `Full`. `memory.static` is LUS9001 ("a function with a
  `const` result"): `counter.lus`. A table that is a closed computation
  and its address: `table.lus` (LUS2028, LUS2038). The bytes of a cell:
  `words.lus`.
- **The old language is deleted from the core.** `Builtins::ptr` stays
  for six backend tests that set it to `Unaligned` or `Thread` so that
  `nosize::in_table` gives them a size: in production `in_table` knows
  only `u64`, `Integer` and `Ref`, so `Thread` and `Unaligned(T)` have no
  size by rule 1. `PiClass::Runs` and `Stuck::Cell` ("a function type
  with a `mut` parameter") are constructed by nothing. LUS4009 to LUS4013
  of `lus_diag` are raised by nothing; the LUS5004 text still says "the
  cell of a lend". `docs/compiler.md` section 4 still describes twins.
- **3.1, the checker behind the kernel**: a function of the program
  whose body is an interpreted call (`double(n)` with body `add(n, n)`)
  is an atom to the checker, and the text and the kernel read the sum, so
  a hole that numbers an unknown after such a call gets a certificate the
  kernel refuses; `Not(Not(Le(a, 3)))` is refused by the checker and
  accepted by the kernel.
- **3.1 in the checker, what is left**: the limit `MAX_ATOMS` (24) on
  the atoms compared reads fewer made hypotheses when it is hit, with a
  note shown only if the hole then fails; so a goal that 3.1 says holds
  can be refused with a counterexample, against "complete". It should be
  an error of a limit (LUS9006), or no limit. `Not(Not(P))` is taken for
  an arithmetic goal by `holes.rs` and refused by the translation.
  `main` of `widths.lus` is refused by the kernel as a mismatch when its
  three conversions (`convert` to `.W64`, to `.W16`, `convert_checked` to
  `.W8`, lines 124 to 137) stand together, and by none or two of them.
- **Operators as calls, where they still fail** (each has a test or a
  fixture case kept aside with this reason): an operator in a lambda
  given to a key is LUS2016 (`ord = .Ord(lt = function (a, b) { a < b },
  ..)` at a call); an operator on two literals has no type even where one
  is expected (`limit: u64 = const { 4000 + 96 }`, the example of 2.15),
  LUS2002; the check is exponential in the number of statements `match
  f(closed) == literal { .Yes { } .No { puts(..); } };` in a row (`main`
  of `widths.lus`; the test of the kernel over the library gives a file
  five minutes for it); LUS2028 names the wrong term (`0` for a loop
  state, the first binding of a closed block); the LUS3001 of a division
  by a variable prints its goal as `Empty`, not `NotZero(b)`. `pop` of
  `chain.lus` is LUS9003 from `At::mend` of `check/tokens.rs`, reached
  through `moves::mend` and `memory::forget`. `const` runs before the
  holes are reported, so `const { y + 10 }` with `y: u8 = 250` is LUS2029
  and not the LUS3001 of `Fits`.

- **The old language is deleted from the core.** Left: the flag
  `resources_act`, which production never sets: forced on, 58 tests
  outside `lus_cli` fail and three of its targets change. A call through
  a function value, or with a binder of class `1`, stops being a term
  (LUS9001, "a call that is no term inside an expression"), and a fixture
  definition with a `1` binder becomes an action in the kernel
  (`Why::Actions` where `Why::Marks` is expected). `Builtins::ptr` stays
  for six backend tests that set it to `Unaligned` or `Thread` so that
  `nosize::in_table` gives them a size: in production `in_table` knows
  only `u64`, `Integer` and `Ref`, so `Thread` and `Unaligned(T)` have no
  size by rule 1. `PiClass::Runs` and `Stuck::Cell` ("a function type
  with a `mut` parameter") are constructed by nothing. LUS4009 to LUS4013
  of `lus_diag` are raised by nothing; the LUS5004 text still says "the
  cell of a lend". `docs/compiler.md` section 4 still describes twins.
- **3.1, the checker behind the kernel**: a function of the program
  whose body is an interpreted call (`double(n)` with body `add(n, n)`)
  is an atom to the checker, and the text and the kernel read the sum, so
  a hole that numbers an unknown after such a call gets a certificate the
  kernel refuses; `Not(Not(Le(a, 3)))` is refused by the checker and
  accepted by the kernel.
- **3.1 in the checker, what is left**: the limit `MAX_ATOMS` (24) on
  the atoms compared reads fewer made hypotheses when it is hit, with a
  note shown only if the hole then fails; so a goal that 3.1 says holds
  can be refused with a counterexample, against "complete". It should be
  an error of a limit (LUS9006), or no limit. `Not(Not(P))` is taken for
  an arithmetic goal by `holes.rs` and refused by the translation.
  `main` of `widths.lus` is refused by the kernel as a mismatch when its
  three conversions (`convert` to `.W64`, to `.W16`, `convert_checked` to
  `.W8`, lines 124 to 137) stand together, and by none or two of them.
- **Operators as calls, where they still fail** (each has a test or a
  fixture case kept aside with this reason):
  1. an operator in a lambda given to a key is LUS2016
     (`ord = .Ord(lt = function (a, b) { a < b }, ..)` at a call);
  2. `const` of a comparison is LUS9003, "an id that this store does not
     hold" (`const { lt(a = 3, b = 4, ..) }`, `const { three < 4 }`);
  3. `/`, `%` or `add_wrap` in a branch of a `match` is LUS9003
     (`match o { .Yes { v / 2 } .No { 0 } }`); `+` and `^` pass;
  4. a division after a binding with exits is refused by the kernel as a
     mismatch, and inside a `loop` as "the wrong number of arguments"
     (`.No(refutation = differ) = n == 0 else { .Yes { n } }; n / 2`);
  5. an operator on two literals has no type even where one is expected
     (`limit: u64 = const { 4000 + 96 }`, the example of 2.15), LUS2002;
  6. `const` does not compute an exact operation: LUS2029, "stuck at
     `add_exact`, an extern with no equation";
  7. (the test of the kernel over the library gives a file five
     minutes for this reason: under the load of the whole suite
     `widths.lus` passed thirty seconds) the check is exponential in the number of statements `match
     f(closed) == literal { .Yes { } .No { puts(..); } };` in a row (six
     take 0.3 s, eight 7.9 s, ten over 200 s): `main` of `widths.lus`,
     85 s, and the `library` suite takes 140 s for it;
  8. LUS2028 names the wrong term (`0` for a loop state); the LUS3001 of
     a division by a variable prints its goal as `Empty`, not
     `NotZero(b)`.

- **Since the operators are calls of `machine.lus`**: the old path of an
  operator stays in `hoist.rs` and `top.rs` (`add_u64`, `sub_u64`,
  `half_u64`, `lt_u64`, `eq_u64`, `succ_u64`, `add_u64_checked`,
  `note_equations`) for the test libraries of the elaborator that still
  declare those names; it goes when those tests read the real library.
  `lus_elab/tests/memory_lib/` keeps copies of `machine.lus` and
  `memory.lus`: with the real two, twelve tests fail, since `memory.rs`
  builds `nat(x)` with one argument (near lines 1504 and 2395) and tests
  `u64` by name. `examples/widths.lus` takes minutes in the checker
  (types and holes 45 s, passes 74 s), not in the kernel. `sum_of` of
  `halves.lus` is accepted with an unknown left in its term, which the
  kernel refuses. The kernel computes what the checker does not: `const
  add_exact(..)` on literals is stuck, `const lt(..)` and `const eq(..)`
  are LUS9003, `const xor(..)` and `const shl(..)` do not end in
  `strict.rs`, and `mul`, `div`, `rem` of large closed numbers are
  LUS9002. The `_checked` and `_wrap` forms and the conversions do not
  reduce on literals. Three LUS9003 where a function used to stop
  earlier: `drop` of `arc.lus` (`form_type` of `memory.rs`), `set` of
  `flag.lus` (the hypothesis of a branch `.Refl` between two `Write`),
  `settle` of `mutex.lus` (the contents pass). `magnitude` is an atom to
  3.1; shifts, `bitwise` and a product of two unknowns are as they were.
- **3.1 as written and `arith/translate.rs` differ on one point**:
  `int_div(x, 0)` is `0` and `x` is not read, as `div(a, 0)`; the code
  reads `x` and scales it by zero (`int_shape`, the arm
  `(true, true) => IntShape::Scaled(BigInt::ZERO, ..)`), so the unknowns
  of `x` are numbered. `why_not` still names the goal forms as `Le`, `Lt`
  and `Eq` over `Nat`.

- **`check/erased.rs`** still tries a function whose result is of a class
  not known as one that runs, and erases it when every error is of an
  erased kind. `lang.md` 1.2 says it runs. It goes when the library is
  switched.
- **The table of 2.4** is not followed for a field of a class not known in
  a `*` value: it is held at `*`, since `Dec(less(a, b))` of the old
  `ord.lus` needs it. The new library writes `-> 0 Type`.
- **The test for a tag in `class.rs`** is weaker than 3.3: it tells two
  constructors apart only by constructors or numbers at an index.
- **The result of a call of a tracked function** is held at the class of
  its type, with no look at the callee (`check/usage.rs`, `binding`). 1.2
  holds its fields as in a value held `tracked`: `(n: u64, heap: Heap) =
  tracked_fn(..)` has `n` erased. The backend erases it by the callee, so a
  use of `n` in the program would be its error and not the checker's.
  Found by the writer of the backend.
- **A branch on a scrutinee out of the program** gives each field its
  declared class (`enter_branch_at`); the table of 2.4 holds them lower.
  The backend applies the table itself.
- **A tracked definition is known only from `CheckInfo`**; with none, the
  backend would lower it as code. **`Cx::in_program`** is set by no caller
  of the backend.
- **The core has one literal, `Term::U64`.** A literal of another integer
  type needs a core term that carries its type; the backend has `Op::Const`
  with a width ready.
- **`check/nosize.rs`, `in_table`** knows the size of `u64`, `Ptr` and
  `Ref` only: `Thread(R)`, the integers of other widths, `Byte` and
  `Unaligned(T)` have none, so a binder of one is lowered as holding
  nothing. `Builtins` has no entry for them, and the elaborator sets none.
- **`depth` through a `type` that holds itself is wrong, and lets a
  `Mask` in**: with `Far(t, n) { Halt, Step(m: Mask(t, n), other: Self(t,
  9)) }` the core accepts `Lt(depth(Far(t, 3)), 4)`; the kernel computes
  the bounds 3 and 9 and refuses.
- **LUS4024 has three holes the kernel refuses** (`lus_kernel/tests/
  atomic.rs`, the tests named `..is_where_the_checkers_differ`): an
  `Opened` passed through a tracked call starts a new count; a function
  that runs and returns the `Opened`, or takes it, lets a second
  instruction in. Also left: a call inside an index of a place is not
  followed; a tracked local function of no binder is not told from a jump;
  no test runs the real `mutex.lus`. `depth` stops at 256 formers nested
  or 10,000 read (LUS9002), and the row of LUS9002 does not say so.
- **The moves of memory in the elaborator, left** (`moves.rs`): the mend of
  the pieces of an array (`restore`, `mend_two`, `spelled`) fails after
  `as_array`; the cut by range has no test; `forget_at` for a length that
  is not closed needs a lemma in `memory.lus`; the facts (`facts()` is
  empty); a read through a `Frozen` (LUS9001; `thaw` before and `freeze`
  after); an address that is a `match`; `split_alloc` and `join_alloc`; a
  content that is a variable of a some-type is not taken apart; three
  requests of one access in one call are halved again and again; at most
  64 moves in a statement, and `forget_at` is one for each cell. The
  kernel refuses, as a mismatch at a checker-made term: a local array
  bound to a list literal; the address of an element; a fact of a record
  decided again after a write; a part that is a variable halved and
  joined; `size` of `vec.lus`. `Not(Eq)` of two addresses is never proved
  by `Ctx::ask`. `tests/memory_lib/` holds old copies of the prelude and
  of `machine.lus`.
- **A list whose length only 3.1 decides** is accepted by the elaborator
  and `Malformed` to the core's `of_type` (an item of a list literal, a
  `const`): the proof has no place in the term. `fill_actions` reads bodies
  by global names only, so a function whose only action is a call through
  a key field, and whose type shows no token, is not listed. A constructor
  through a some-type that fixes no parameter says `?1`. The CLI locks
  stderr before `run` (`lus_cli/src/main.rs`).
- **The rules of invariants, not started**: LUS4025, a
  `Mask`, `RootMask`, `Opened` or `Above` stored (the walk of `depth.rs` is
  a model for "mentions"); LUS4026, the
  orders an instruction admits (no constant, no row); the `RootMask` of
  `main`. LUS4027 is not needed: `Runs` says it.
- **`Objective` and `depth`, left**: a call of a definition that does not
  reduce is not decided, and an atom for `depth`; `depth(P)` outside
  `Lt(depth(P), level)` is an atom; the check of LUS4028 reads variables in
  scope and not fields of records; a loop is not checked as a lambda is.
  A hole of `Splits` is not decided in `holes.rs`.
- **The integers of the new `machine.lus`**: `Integer(sign, width)` as a
  declared, injective former with `u8` to `i64` unfolded; the keys of an
  operation found from an operand; the operators mapped to `add_exact` and
  the others (`add_u64`, `sub_u64`, `lt_u64`, `half_u64` are still looked
  up); literals at every width and at `Int`, negative ones too, each owing
  its range; `[.Uninit; n]` where an erased `Array(T, n)` is expected; in
  3.1, `div` and `rem` by any literal, `mul` by a literal, the `Int`
  functions, `Int` unknowns with no bound, `int(x)` of an unsigned `x` as
  `nat(x)`, `size` and `align` closed where layouts are known.
- **Marks and defaults, left**: `x: tracked T` at an instance of class `*`
  is still counted, and is a mention; `x: 1 T` is not checked at each
  instance; a default on an implicit binder of an erased callee goes in
  before unification; a request that waits for the end of its statement
  sees a default already put in; a binder whose type becomes `Unit` only
  when a waiting request is answered is not built. The parser takes a mark
  before the old words `Ref`, `Mut` and `Const`.
- **`check/usage.rs`, `result_position`**: a function that runs with a
  result of class `0` counts its body at `1`, so `{ pinned = freeze(token =
  t); pinned }` is LUS4001. **`branch`**: the types of hypotheses are read
  under too many binders. **`action.rs`, `eval.rs`**: with the switch off a
  call through a local function that is an action is a term. No core test
  covers the four fixes the elaborator's writer made in `usage.rs` and
  `closed.rs`.
- **`CheckInfo.action`** is read by nobody; the table of the signature is
  the one. **`0 function` redundant** is refused by the kernel under the
  switch and by the core always.
- **The elaborator**: `as` on a tuple pattern read by a path gives LUS9003;
  `fix::infer_fix` ignores the mark before `function`; a call that is no
  term for another reason than its callee, and is not the value its
  statement binds, is LUS9001 (`call.rs`, `in_code`); in a cycle of forward
  declarations an action known only by a later member is not known while
  the earlier bodies are elaborated; `0` on a type of class `0` is still
  accepted.
- **The forms of memory** (`check/tokens.rs`): the core does not type the
  arguments of the content of a mend, so its erased fields are checked by
  the kernel alone; only a direct `Splits(X)` in scope is read, not a
  family; `Shell` does not split, and the model has `shell_split`; `Stake`
  and `Device` are not known, so below part 1 only `Access` and `Alloc`
  come out; the old pass of lends still runs on a body that holds forms;
  an error path prints `cell._`. The `Frozen` of a string literal has no
  lemma in the model.
- **Goals decided in place** (`holes.rs`, `Ctx::ask`): a local with an
  unknown in its type makes every goal there wait; a budget fault inside
  the arithmetic leaves of a goal of 3.2 is read as "not equal";
  `cast_before` decides with the scope's `match` definitions in force. A
  `const T` binding whose value is closed and no value form is LUS9001;
  LUS2029 and LUS2030 are not built for it.
- **A product of two parts** is one unknown, told by its two arguments in
  order: `part_of(p, q)` and `part_of(q, p)` are two. They should be one.
  **The equation a refused form is short of** is given by
  `form_type_owing` only, not in the `CheckError`, and not where two token
  types differ only by a part.
- **Where the core differs from the kernel and from `lang.md`**
  (`lus_kernel/tests/agree_forms.rs`, four tests not run): `tracked`
  written on the fields of what a cell and a cut give (the writer of the
  elaborator's memory has it); `type_of` accepts a read with a `Full` proof
  of another content, and a mend whose content is ill typed in an erased
  field. The last two are refused by the elaborator's own unification
  today, and by the kernel; the core should refuse them itself.
- **From the writer of the elaborator's memory.** `Full` is no goal form
  of `Ctx::ask`, and `content_at(contents(items), nat(i))` is not brought to
  a constructor, so a read at an index is LUS4005. A read is bound in front
  even inside an argument for a `0` binder, where it is a mention.
  `forget_at` is not written. `.ref` of a constant is LUS2038.
- **From the writer of tokens through `match` and `loop`** (`meets.rs`). A
  `match` or a loop nested inside an expression is not threaded (LUS9001
  for a loop that would give a token back); a plain block statement that
  uses a token loses it; `(pattern) = match ..` is LUS9003 or LUS2002; a
  `match` whose every branch never returns, followed by a use of the token
  they took, is LUS4018; a later branch that leaves more than the first is
  the core's LUS4001, one that leaves less is LUS4023, so the answer
  depends on the order of the branches; a branch that ends in a call that
  gives `Empty` is not excused unless written `match halt() { }`; a local
  with no address rebound in a loop is still carried as a hidden state,
  where 4.6 says LUS4023; a loop in tail position of a branch passes its
  tokens on, so "as it found it" is not checked at its exits.
- **`strict.rs` knows no action.** **Quoting a value bound to a call that
  is no term** writes a new binding.
- **A field that a pattern binds** is told to evaluation as a variable of
  the program by its declared class alone (`ctx.rs`, `holding`): a `*`
  field of a value held `tracked` is held at `0`. The search has the class
  right (`set_held`); `in_program` does not.
- **A request that waits for the end of its statement** is answered at a
  depth that may differ from where its node stands. Its node then keeps
  the unknown, and the token is written from its value: one bound to a
  constructor by name, `b = .Box(..);`, is written as that constructor
  and not as `b`.
- **A token that the search opens for a request that waits** comes into
  scope after the request was made, so the request does not see its
  fields and is LUS4018.
- **A branch that never returns** adds its uses to the tokens used after
  the `match` (`leave_branches`), so a token only it used is no candidate
  after it. `as` on a pattern keeps a `tracked` field that is left out in
  the value; the field is still a candidate.
- **The binding of a call bound in front** is named by the core term of
  the call, and by the text of the source when the call asks a token:
  two forms for one thing. The core term of a call that found a token
  names the call before it, so a name grew with the body.

- **The capture check reads a fact `Objective` through a private field.**
  `objective_facts` in `lus_core/src/check/usage.rs` reads the fields of
  every record in scope with no constructor visibility, where the hole of
  the elaborator follows the path rule of 2.10. It accepts more, never
  less. Carry visibility into `lus_core` or say in 3.8 that the fact is
  read whatever the visibility.
- **The layout of a closed record or tuple** is not read by the checker's
  arithmetic (`lus_core/src/arith/layout.rs`), and the kernel reads it.
- **Facts not stated yet**: `apart`, `agree`, `apart_ranges` (two tokens
  in one call; pairs are quadratic in the accesses).

- **Where a fact is stated.** 4.6 says right after the binding that
  brings the token into scope. The code states facts in front of the next
  statement of a block, and skips a statement while a request of the one
  before still waits: a token that arrives inside an expression or from a
  move has no fact until then. The cure is a call of `stated` from
  `with_tuple` in `memory.rs`. `below_frozen` does not find a `Frozen`
  that is a field of a record. The bytes move writes its own `placed`
  beside the stated one.
- **`Valid`, left in the checker** (`lus_core/src/valid.rs`): a `type`
  with a tag is LUS9001; the length is checked only where every count is
  closed, and 3.5 now owes `Eq(length(bytes), size(T))` by 3.1; `to_bytes`
  of a value with an address in a field reads full bytes where 3.5 now
  says pieces. A `valid` left as a hole inside the content of a cell is
  LUS9003 in `branch_hypotheses` (`check/typing.rs`).

- **A pattern binding over a `match`**: `(a = x) = match c { .Yes { f() }
  .No { match abort(status = 1) { } } };` reports LUS4018, "`host` went to
  `abort`", at the next use of the `Host`; bound to a plain name it is
  accepted.
- **`Device`** is split by part by 4.6, and `std/device.lus` declares no
  split or join.
- **`0 Nat`** is not refused, and 1.2 calls `0` on a type of class `0`
  with no token in it an error.
- **`Eq(length(items), 4)`** fails (LUS3001) where a proof taken apart
  defines `items` as a written list: the atoms of 3.1 do not see the
  definition the closure of 3.2 has.
- **The `.Error` branch of `halves.lus`** is checked and was never taken
  at run time.

- **The checker's memory** (`lus_core/src/strict/memory.rs`): a cell
  holds a value and not bytes, so casts and byte views do not run; not
  read yet: the address of a field, `index` and `slice` addresses, the
  allocators, `alloca`, `memory.checker_heap`, a local function with a
  `const` result; an index write into an empty array cell is a core error
  and not "stuck"; cells are not ended. Tokens inside the term a `const`
  computes are not counted, so a `const { ... alloc ... }` that leaks
  passes. LUS2034 in a `match` branch on a value of the program is not
  detected. A 256-entry table takes about 2 s to run in a debug build.
  `-> const Unit` is untested.
- **2.2** says a top-level definition of class `1` is LUS2031, and
  `table` at `Array(u64, 8)` is accepted. `cells[0]` in a file that does
  not import `Ref` reports "LUS1004: `Ref` is not a name in scope".
- **No direct test** for the stale unknown behind the LUS9003 of `clone`
  in `arc.lus` (the asked part written out before the statement is
  undone).

- **`.ref` of a constant, left**: of a key or a local of type `const T`;
  of a field or an element at a closed index inside a constant
  (`pair.left.ref`, `table[3].ref`); of the name of a cell of static
  memory (LUS2038, the name has no body). A field read through any
  `Frozen` (`at.right`) is LUS4018, for a `Frozen` on a parameter too.
  The content of an array constant is the whole list in the type of each
  read, which will cost on large tables.
- **An array inside a record or tuple constant**, and an array given to a
  key, still get the `Cons` form as value form; the kernel would refuse
  them (2.15: the value form of an array is its literal).
- **Closed goals that fail** over `size` report "false as it stands" with
  no counterexample. A nested array whose size passes 64 bits is unsure.

- **`.Sequential`, left**: a kind that is not forced (`kind: Kind`)
  follows the rule of `.Atomic`, so a generic function called at
  `.Sequential(cells)` is not held to `cells` (stated in 4.8);
  `seq_store`, `seq_compare_exchange` and `seq_fetch_sub` run in no
  built program; no test of two nested sequential invariants; the kernel
  reads `objective_by_name` from the shared signature.
- **Bytes, left**: a write over bytes held as pieces, not whole, picks
  `set` and can fail `Valid`; the 3.4 cast under `Ref` and `Array` was
  not run through the kernel.
- **`prophecy.end`, `pack`, `unpack`, `unpack_pack`, `pack_unpack`,
  `split_device`, `join_device` and the externs of `SeqCell`** are new
  trusted externs; the model owes each a lemma (`prophecy_end` is
  proved).

## `compiler/`, taken by the next agent of the backend lane

- **The tables of the library are keyed by file and name, with any root**
  (`file_and_name` in `lower/names.rs`): `machine.add_exact`,
  `memory.read_at`. A file `memory.lus` under another root with an
  `extern read_at` is taken for the library's. The elaborator names the
  library by its root, `std`; the backend should read the same thing, or
  read the declarations from `Builtins` as the kernel does. An extern the
  tables do not know falls back to a C symbol of its own name, which is
  how `puts` linked while every row was missed. A `load` carries no
  `align`. `binary_search.lus` is not a case of the build suite yet: it
  runs through `lus_cli/tests/backend.rs`, which skips the kernel.

- **For slice 1 and 2**: `Term::Integer(ty, bits)` lowers to `Op::Const {
  ty, bits }` beside `Term::U64` (today "a term with no runtime form");
  `Integer(sign, width)` gets its layout by width; `lower/types.rs:950`
  compares only `U64` pairs; `memory.rs:1307` and `:1739` read an index
  literal as `Term::U64` only. The body of `main` is `Let root =
  Global(first_root)` where the library declares `RootMask`: the `Let` and
  the global are of class `tracked` and lower to nothing; today an extern
  value whose class is not `0` goes to `NotBuilt`.

- **`.ref` of a constant has no form in the core** (a string literal has
  three: `Term::Str`, `Form::Bytes`, `Form::Frozen`). The backend emits
  static data for every value form, reached today only through
  `lower_entries`, a stand-in. The join is one arm in `form()` of
  `lower/body/memory.rs`. The address of a field or an element inside a
  constant is not built. LUS9004 is still raised at its two old sites.
- **No source test of the backend runs**: the elaborator does not yet give
  a whole program of the new library. The rows of `bytes.lus` and of
  `machine.lus` are planned by hand in their tests, and the tests of
  threads and of the widths set `builtins.ptr` or `builtins.u64_type` to
  the type under test, since the core gives those types no size.
- **`lower/body/memory.rs:368` tells a some-type by its marks**
  (`tokens::leaves_out`); it is `tokens::is_some_type`. For `(k: 0 u64, v:
  Point)` in a cell the address of a field is wrong today.
- **Not started, each a small task**: what `lang.md` 5 owed before (a
  parameter named in the result given back in place; the `pub` definitions
  of the root module as C symbols and a re-export as an alias; `Ref(T)`
  crosses as a pointer already); the driver finds clang before it emits
  and calls `emit_for` with its dialect (`lus_cli/src/build.rs`;
  `Clang::dialect()` exists); the `.Error` path of `spawn` under a thread
  budget in the interpreter; `print_program` writes a constant on one line
  and the reader refuses a line over 65,536 bytes; a declared value, `extern
  UART0: Ref(u64)`, as the address of a device, which no test uses.
- **Left**: two families of ops at 64 bits, the old rows and the new; an
  exact divide is a plain `udiv` or `sdiv`, undefined at zero in LLVM even
  with no attributes; x86-64 is held by comparing declarations with clang
  and by compiling, since it does not run here; `b8` and `ptrtoaddr` run on
  no LLVM, the clang here is 21. **The interpreter** runs a thread to its
  end at its `spawn`.

- **What the optimizer is not told yet**: nothing on results (a returned
  `Ref` has no `nonnull`), nothing for an address inside a record
  parameter (the pointer of a `Vec`), nothing from a `Frozen`, nothing
  for parameters a cycle of calls goes through, no `dereferenceable`
  where the size is not closed. No generator of programs exists for a
  differential test.

## `compiler/`, taken by the next agent of the kernel lane

- **`main` is told to the kernel** (`check_program`, a list of globals):
  `check_named` still exists and reads `main` by type and bindings, for
  the tests of `lus_elab` and of the kernel that call it; once they call
  `check_program` the fallback goes. A loop that is an action is not
  unfolded, by a set filled while typing: a loop inside a global the run
  does not type is still unfolded if that global is; a stateless loop is
  no call and unfolds to its body.
- **Time**: a substitution reads only what mentions its variables
  (`Reach` on values and environments), and `lus_kernel/tests/matching.rs`
  bounds the work of a run of statements. The kernel takes 140 ms on
  `widths.lus`. What still grows faster than the program: the goal of
  each hole binds every local of its site, so N statements with a hole
  each make a term of about N squared binders (437, 1637 and 5068 for 10,
  20 and 40 statements), which the kernel types at a steady cost each;
  the checker grows faster on the same programs and is LUS9002 at 80.
  The cure is in the term: a `decided` term that is open under the names
  in scope, holding only the hypotheses its certificate used, as 3.1
  says, and not a closed function applied to every local. An `eprintln!`
  from inside a check blocks for ever (the lock of stderr).
- **The kernel follows 3.1 as written, and compares two `decided` terms
  by their goals.** Left: two reads through one access in one function,
  `(first = values[i], second = values[j])`, are refused as a mismatch;
  the cut and the mend of a record (`size`, `set`, `clear` of `vec.lus`);
  `main` of `widths.lus` (`add_wrap(bytes[2], bytes[1])` then
  `add_checked` of the same two is evidence refused, the whole a
  mismatch); the kernel takes the first list of binders of a bare goal as
  locals, since the text does not say how a hole with no name in scope
  and a goal of function type is told from a hole under locals.
- **Arithmetic**: the kernel reads 3.1 whole now: `Int`, the quotients
  and products by a literal, the bounds, the parameters of a hole of
  function type as hypotheses after the stored ones. `IntLe` and `IntLt`
  are read by name before they compute (`eval::whnf_to`). A list literal
  checked as an array is the `contents` of its items where a type names
  it. A checked form whose result does not fit stays stuck: its `.Error`
  needs an equation hole that `note_equations` makes only for
  `add_u64_checked`. An `eprintln!` inside the kernel blocks `lus check`
  for ever (the CLI holds the lock of stderr). No hand-built test for the
  array literal.
- **For the slices**: the kernel reads `main` by its type and by the `Let`
  its body starts with, not by name, so another function of type
  `function (host: Host) -> (host)` that starts with the same `Let` passes.
  The driver tells the kernel which global is `main`, as it tells
  `some_value`. A `RootMask(first)` left inside a loop of `main` is
  excused; the leave rule of 4.2 is for the end of `main` only. A
  `Term::Integer` at `u64` and a `Term::U64` of the same bits are not
  equal in the kernel; `Term::U64` goes with the old language. LUS4025 is
  not in the kernel. A function that runs with an `Opened` binder or
  result is not refused at its declaration. `no_turn` of `arc.lus` is
  refused, "the uses of a binder do not fit the class of its type", and
  who is wrong is not settled; `Summed` of `halves.lus`: the kernel does
  not take the erased fields of a record in scope as hypotheses; `size`
  of `vec.lus`: a cut and mend through the address of a `Vec`.

- **LUS4024 is in the kernel** (`atomic.rs`). A list literal, a repeat, a
  lend and the address of a field are admitted while an `Opened` is held,
  pending the text; a constructor field of type `Opened` is not a take, and
  LUS4025 is not in the kernel; no test has the frame of a local cell.
  `depth` has no count of formers read. **Eleven length tests of
  `tests/source.rs`** take either the checker's refusal or the kernel's,
  since the elaborator now refuses first: they need core terms built by
  hand. A stuck `match` whose head is a hole or a local function is not
  read by branches in `Objective` and `depth`; the list of 3.8 is read
  through the table the elaborator fills by name.
- **Done, kept for the record of what the kernel reads**: `Evidence::Objective` and `Evidence::Depth` were refused by one arm in
  `arith.rs` that implements no rule. For the first, run the judgment of
  3.8 on `P` with the `X` of every stored hypothesis `Objective(X)` as
  known. For the second, compute what `P` reaches by 3.6 in order (fields,
  constructors, a former's type parameters, `Give`, `Get` then the bound
  of a `Trade`) and check case `i` against `Lt(bound_i, level)`; with no
  reach, one case for `Lt(0, level)`. Two tests in `lus_cli/tests/kernel.rs`
  are ignored for them. Whether the kernel has the rule of what a lambda
  captures at all (LUS4028) is not checked.
- **`size(T)` and `align(T)`** at a closed `T` are atoms; they are numbers,
  by the layouts of section 5. `1` on a type known to be used once is
  LUS2018 in the text.
- **The length of a `take`** is read as its count only where 3.1 decides
  `Le(count, length(items))`; the prelude now proves `length_take_any`,
  with no premise. `Array` lengths in conversion are compared by
  conversion only, where 3.4 asks 3.1. No hand-built core test has a
  variable of type `Array(T, m)` under a list function.
- **The passes that evaluate `binder.ty` directly** (`tuple_type`,
  `memory_field`, parts of `marks`, `lends`, `contents`) refuse a computed
  tuple type as malformed; they go through `eval::binder_type`.
  `matching::refine` pushes a twin without the content `push_twin_holding`
  keeps (`Context::push` in `typing.rs`); the three failing tests of
  `tests/contents.rs` may show it. **The old passes of lends and
  contents** still walk bodies with forms. **The frame mark** is told by
  its place only in typing. **The core carries no visibility**, so the
  kernel cuts any type of one constructor; LUS4022 is the elaborator's.
- **`lus_cli/tests/kernel_library.rs`** expects 3 refusals, each a `take`
  whose length the kernel does not read: `resize_array`, the field of
  `Allocator` that holds it, and `Summed` of `halves.lus`.
- **`lus_decide` is a dependency of the kernel** now: it proposes the
  certificate of a length, and the kernel's own checker runs it.

- **Conversion of two calls that differ by unfolding.** The arguments of
  the outermost call are compared in full before the calls unfold; a
  `bitwise` inside the argument of another, with operands that differ
  only by unfolding, can still reach the limit. The cure is a memo of
  compared pairs in `conv.rs`.
- **`branch_scope` in `matching.rs`** repeats the first half of
  `ctor_branch` and `tuple_match`; factor it. The change of `atomic.rs`
  (the walk of open invariants opens a branch through it) has no test of
  its own, and neither has `Thread` in `in_table` of `size.rs`.

- **The kernel's strict evaluator** does not read yet: `Field`, `Cut`,
  `Mend`, `index`, `slice`, the allocators, `checker_heap`, `alloca`,
  `static`, tracked local functions and tracked loops, a loop that is an
  action bound to an erased result. `marks.rs` counts only the value form
  of a `const`, so tokens inside its term are not counted. Symbols come
  from the placeholder counter, which is not reset. `tests/computed.rs`
  checks source and not hand-built terms; the runaway test runs under a
  limit of 40 steps.

## `model/`, taken by the next agent that writes it

The library states these, and the model proves another statement or none:

- **`invariant.lus`**: `create` with `Kept` and the `.Sequential` branch of
  `objective`; `take_mask`, `give_mask` and `Above` (the model has the wand
  `root_mask_mask`); `open_permanent` (the case `DfracDiscarded` of
  `open`); `split_stake`, `join_stake`.
- **`atomic.lus`**: every instruction, `fence` and `released_view` with the
  `Mask` of the thread; `compare_exchange` giving `found` and `Dec(Eq(found,
  expected))`, with `Wrote(id, r, found)` at `.No`; `fetch_add` with `fits`
  and a `u64`; `fetch_sub` as one instruction, with `Le(nat(by),
  nat(value))`.
- **`at_step`** under the rule that a lambda captures nothing that is not
  objective: `step` is an entailment under facts that hold at every view.
- **`ghost.lus`**: the five externs of `Own` (`make`, `cut`, `join`,
  `valid`, `update`) and `forget`, for the discrete algebra that any
  `Algebra(M)` record gives: `own_alloc`, `own_op` both ways, `own_valid`
  with `Valid` read as a pure proposition, a total discrete update. It
  needs a signature of ghost state that holds the algebras of a program,
  or one universal algebra; the model has three instances. The count of
  `arc.lus` is a `Law` proved in Luminus, so the model owes nothing for it.
- **`prophecy.lus`**: the model has `prophecy_new`, `prophecy_resolve` and
  `prophecy_resolve_atomic`; that `NewProph`, `Resolve` and the operator of
  `from_exposed` are erased from the compiled program is not proved.
  **`invariant.lus`**: `Runs(kind, thread)` is `fam n = Thread k` of
  `threads/local.v`. **`memory.lus`**: the model has `with_address_spec`
  with two laws; numbers count cells, so alignment says nothing, and
  `Exposed` is `True`.
- **`.Sequential` of the model is stronger than what `stlr` and `ldar`
  give on Arm**: a `.Sequential` store reached through a `.Relaxed` load is
  never ordered before an earlier `.Sequential` store of the same cell, and
  on Arm `stlr x; str y` may commit `y` first. Until the model states the
  `seq_cst` of RC11, the backend owes a full barrier after a `.Sequential`
  store on arm64. `.Sequential(cells)` is read as an `.Atomic` invariant
  over a `SeqCell` per cell; Peterson is not proved; an access at
  `.Sequential` to a `Cell` with a rule is stated as `.AcquireRelease`.
- **Done: a `Mask` holds the thread that runs** (`invariants/thread.v`,
  `std/`): each instruction and view move takes the `Mask` and gives it
  back, `take_mask` and `give_mask` with `Above`, and the form with no
  `Above` proved false. What differs from the library: opening an
  `.Atomic` invariant also needs the shared mask a step lends, so `Opened`
  of an `.Atomic` invariant needs two bounds, or one token has to be found
  for both; the instructions are at machine orders, not `Order`, `Did`,
  `Carries`, `Exchanged`.
- **Done: the moves of `invariant.lus`** (`std/moves.v`), each with a
  second token `Lent kd bs` at the kinds any thread opens, and
  `one_mask_twice`: with one token an invariant is opened twice. The
  library keeps one `Mask`, and the rule of the checker stands for `Lent`;
  the model does not prove that rule, only that an open invariant blocks
  the end of a step (`opened_not_lent`). `.Sequential(cells)` is read as
  `.Atomic`: nothing ties the cells to the access.
- **Next, each a small task, with what the last writer learned**:
  `at_step` under an objective context, and a function value as a closure
  `∃ C, Objective C ∗ C ∗ (C ∗ P ⊢ Q)`; the atomics in the shape of the
  library (orders mapped by `Reads` and `Writes`; `fetch_add` with a bound
  `W` and `no_turn`, and then its `turn` is `Unit`); ghost state by a
  signature `ghost_sig`, an index with decidable equality and an algebra
  for each, since one algebra over all needs an axiom; about twelve files
  take the signature in their context; `spawn` that may refuse, and
  `prophecy` lifted through `instr_mask`; the mutex of the library.
- **The integers of every width are done** (`widths.v`), but the bit
  operations and the shifts: the machine has no operator on bits and no
  quotient, so division is a loop and not one instruction. A checked form
  ends in one of two continuations, since a value is one word.
- **Bytes, as far as they were designed** (`model-bytes-draft.patch` in
  this folder is a draft of `lang.v` that was never compiled). ORC11 stays
  at `val`; `lit` gains `LitPiece l k`; `is_byte` holds of poison, a number
  below 256 and a piece; a store, a compare-and-exchange and an update take
  only bytes; pure operators give byte `k` of a number or an address, the
  number of a byte, and join bytes into a number or the eight pieces of one
  address into an address. `alloc_fits` asks a multiple of 16 and an end at
  or below `2^64`, so an allocation may fail: `Alloc` gives zero and `new`
  retries, and adequacy is restated. Padding goes in the shell; an access
  carries alignment. An atomic access of several bytes is a chain of
  machine steps inside one step of the language, with a weak
  compare-and-exchange on one cell as a flag, "the eight cells have the
  same stamps" as a ghost invariant, and a ghost map from stamp to the
  whole value in `cell.v`. Expected not to hold, by reading: `as_bytes`
  below part 1 for the content `.Uninit` of an array, and `as_value` to a
  record below part 1 (its ghost levels are made at part 1 only).
- **Bytes, first step done**: `LitPiece`, `is_byte`, the operators
  `ByteOp`, `NumOp`, `JoinIntOp`, `HighOp`, `JoinRefOp` with a `PureExec`
  each, and their laws in `bytes.v` (`join_ref_loc_inv`: an address comes
  only from its own eight pieces). No store takes only bytes yet. The
  partial address of a join is `LitPiece l (8 + k)`; it gets a constructor
  of its own, `LitPart l k`. What the next step faces: nothing gives
  `addr l < 2^64`, and it has to come from the cell being live; a byte of
  a negative number is two's complement and the join rebuilds only a
  number that is not negative; a piece is not comparable, so `EqOp` and a
  compare-and-exchange on a cell that held a piece or poison are stuck;
  `Rmw` reads only numbers; a cell of an address becomes eight cells of the
  pieces of one address or eight zeros; `NumOp` has no step on poison;
  which byte is first is a choice of the load and store programs.
- **Bytes, second step done**: `LitPart l k` is the partial address, so a
  `LitPiece` is a byte or nothing. A piece is equal to itself and
  comparable with nothing else; poison is comparable with nothing: an
  answer would expose the number of the address, and `NumOp` is where it
  is exposed. The update is `RmwAt w`: `Rmw` on a word as before, `RmwB` on
  a byte, modulo 256, with `iwp_rmw_byte_sc`; nothing above the base rule
  uses `RmwB` yet.
- **Bytes, the next step: an allocation chooses its number.** Today
  `place b = Z.pos b`: the number of a block is its block id, new blocks go
  above every address ever used, and a freed number is never given again,
  which the real machine does. Decided: the number of a block is chosen
  when it is allocated, any number that is a multiple of 16, ends at or
  below `2^64` and overlaps no live block, kept in a map beside the state;
  and `Alloc` may fail whenever, as `malloc` does, giving zero.
  `alloc_fresh_base_step`, `iwp_alloc`, `wp_alloc_offset`, `wp_new_offset`
  and adequacy are restated, `new` gets its failure branch, and the callers
  in `std/` and `invariants/` follow. `addr l < 2^64` for a live cell comes
  from an invariant of the memory kept by each step. Sizes still count
  cells of words: the bound is stated so that the change of unit is one
  definition.
- **Bytes, the allocation step was stopped half way** when the model was
  put behind the slices; `model-alloc-draft.patch` in this folder is its
  diff, which does not build past `lifting.v`. What it settled: a map
  beside the state makes `addr l` no function of `l`, so the number
  operators stop being pure and every statement over `addr l` needs a
  ghost fact; instead `place` stays a function of the block id that is not
  injective, `16 * (1 + (b - 1) mod (2^60 - 1))`, so a number is chosen by
  choosing a fresh block that has it, and a freed number is given again.
  `addr l` counts bytes through `cell_size`; `with_address` asks an
  aligned number; `AllocFailS` is the last constructor; `new` retries on
  zero so its callers keep their statements. `wp_addr_live` fails where a
  wand is held at a view.
- **Bytes** are not in the machine: the cell of ORC11 becomes the byte, an
  access that is not atomic is a program over byte accesses, and an atomic
  access of 2, 4 or 8 bytes is one step over that many cells with one stamp
  in each. Then `ty_size` in bytes, padding, widths, wrapping arithmetic.
- **`mutex.lus`**: `Guard` carries `In(view(w))`; `make` takes `Lt(depth(P),
  level)`.
- **`bytes.lus`**: every extern, `bytes_of_address` and `unaligned_align`
  among them. **`machine.lus`**: `int_nat`. **`ghost.lus`**: `forget`.
- **`placed` and `aligned_bytes`** of `memory.lus` and `bytes.lus`:
  `Aligned(T, at)` is over an address of any type. The model has neither.
- **`model/README.md`** lists a `mutex.lus` and an `arc.lus` that the rules
  of the language refuse. The files of `std` are the statement now.

- **Where the model stands** (`model/README.md`, "The library against the
  model"): it builds whole in 332 s with the opam switch `luminus-model`
  (Rocq 9.2.0), 382 closed statements, no axiom. Of 162 assumed externs,
  93 have a lemma of the extern's statement, 14 a lemma that differs, 24
  (`machine.lus`, in `widths.v`) a lemma by name not yet read against the
  extern, 31 none: the 17 of `bytes.lus`, 7 bit and shift operations, 4
  of `effects.lus`, 2 of `device.lus`, `free_libc`.
- **`placed` in the model** keeps `0 < ty_size T` and states neither
  `aligned` nor `inside`: an access to a type of no cell holds at every
  address there, and its numbers count cells with no bound. The library
  is right by 2.10 (a `Ref` is never null, an access is at an aligned
  address inside the address space); the model's reading of `access` has
  to carry the address, and the bound and alignment need bytes.
- **Model, other differences**: `create`, `open`, `open_permanent`,
  `close`, `cancel` take one more token (`Lent`) and premise (`Under`) at
  kinds other than `.Local`; `fence` has no lemma at `.Relaxed` or
  `.AcquireRelease`; `prophecy.new` is an instruction and `resolve` wraps
  an atomic instruction; `spawn` never refuses, has no `Host` and gives
  one word; `array_len` is read off an access; `Trade` is a proposition
  and not a code, so `bound` and `shallow` are unused.
- **Model, next in order**: read the 24 `machine.lus` lemmas; bytes (the
  cell as a byte), which gives alignment and widths; `fence` at the two
  orders; `Trade` as a code; `open_heap`/`close_heap` with a `Host`;
  `free_libc`; device; the bit operators.

- **Model, bytes** (`model/README.md`, "Bytes", has the design in eight
  costed steps): the route is the copied machine with the byte as the
  cell of ORC11. Done: a block ends strictly below `2^64` and an
  allocation may give no block; `load_int` over loads of one byte
  (`wide.v`). Next, in order: `Alloc` takes its alignment; the store of
  several bytes and the load and store of an address; `FreezeOp`;
  `types.v` in bytes with the layout of section 5 and the facts of the
  address in `access` (where `placed` loses `sized`); atomic access over
  2, 4, 8 cells (`atomic_ops.v` is 2465 lines over one cell); a store has
  a step only for a byte; the 17 lemmas of `bytes.lus` and the widths.
- **Model obstacle, not a proven hole**: `as_bytes` and `as_uninit` at a
  part below 1 cannot both hold beside `agree` where `bytes_of` and
  `value_at` are the identity (`T = Array(Byte, n)`): half of an access to
  `[.Uninit; n]` goes through `as_uninit`, the other half stays, and
  `agree` equates `.Uninit` with a list. No law of the library makes
  `value_at(raw)` and `raw` one term, so no derivation is known. The
  README proposes the two moves as entailments only where marks and part
  agree byte by byte, and as updates at part 1 elsewhere. To decide: ask
  part 1 of `as_bytes`/`as_uninit`/`as_value` in the library.

## `docs/lang.md`, waiting

- **2.15 and 2.10**: whether a top-level array constant mentioned in an
  erased position is the list of its contents or of its values is not
  said for a global; 2.10 says "an `Array(T, n)` in an erased position is
  the list of the contents of its cells", and the checker does not apply
  it to a global.

- **2.15 and the row of LUS2029** list three ways a `const` is stuck and
  none for an operation whose operands do not meet what it owes; the
  compiler says "stuck at `add_exact`, whose result does not fit the type
  of its operands", and the like for a divisor, a count and `convert`.
  The text does not say whether the `const` or the hole of the operation
  is reported first.
- **3.1, sentences the kernel found missing**: "only when no rule fits
  the head is the term computed" does not say how far (the kernel stops
  at the first head 3.1 names); a call of closed arguments that does not
  compute to a number falls to the other rules, unsaid; "the kernel knows
  no layout: to it every `size(T)` and `align(T)` is an atom" is false,
  the kernel computes the layout of a closed type; the opening lists
  "`Not` of one of these" as a goal, and "Numbering" reads `Not(P)` as a
  function type with `P` a parameter: they differ on a `P` that is no
  goal form.
- **3.1, two more silences**: an atom that names a parameter of a goal
  of function type cannot stand in a made hypothesis `Eq(s, t)`, which is
  a term under the names in scope at the hole; the checker compares such
  an atom with none, and makes no difference of a `Not(Eq(a, b))` that is
  itself a parameter. The text should say so.
- **4.9, `AtomicUpdate`** has rules and no signature.
- **Bytes of an address.** No function names byte `k` of the number of an
  address, so `value` of a `piece` and `freeze_bytes` of a piece have no
  equation. It waits for bytes in the model.
- **5 and 3.3, a type of several constructors that needs no tag**
  (its indices leave one constructor at each instance, as `Holds` of
  `chain.lus`) and has a field in the program: section 5 does not say
  its layout, and a layout cannot depend on an erased index. The checker
  leaves its `size` unsure and states no `placed` of it; no test says what
  the kernel and the backend do.
- **A declared value in the program is a `Ref(T)` or a function**,
  decided and not written: `extern x: u64;` would make a mention a hidden
  load. It is LUS9001 in the backend today; many test fixtures declare
  `pub extern one: u64;` as an opaque value, so refusing it at the
  declaration changes them all. To do with the corpus.
- **`.ref` of the name of a static cell or of a declared value** is, by
  2.15 now, the address of a read-only word that holds the address. Only
  the alias form (`first = counter; first.ref`) is built; `counter.ref`
  and `UART0.ref` are still LUS2038.
- **A `Device` cut by range** is stated in 4.2 and not built. A read of a
  field and a request for the whole block in one statement loops to the
  move limit (LUS4018), as an `Access` does. The LUS4022 message of a
  `Device` says "the access to".
- **An address of a constant loaded from a table at run time** has no
  `Frozen` in scope.
- **Rule 3 of the search, decided and not built**: a request for a token
  compares every fixed argument by 3.2, not only an address and numbers.
  A probe in `same_argument` broke `arc.lus:1226` and `chain.lus:172`
  with "cannot infer": a candidate that was `No` becomes `Unknown` when
  3.2 waits. It would remove `.Refl = same` and `.Refl = is_last` in
  `arc.lus` and `flag.lus:103`.
- **Hints, rejected for now**: lemmas that 3.2 instantiates on the terms
  of the goal (`length_append`, `first_snoc`); about 35 statements, and a
  search in 3.2, which is deterministic today.
- **Work per statement** is not flat yet: 1,290 to 3,840 calls a
  statement from 20 to 320 statements in `compared`, 385 to 1,930 with a
  hole at each; the scope is read again per hole and the closed
  computation pass types a block from each binding of a new value (in
  work).
- **Model, bytes**: steps 2 to 4 of the design are in (`Alloc` with its
  alignment, `store_word`, `load_ref`, `FreezeOp`); 137 of 176 assumed
  externs have a lemma of the extern's statement, 13 a weaker one, 26
  none. Next is `types.v` in bytes (`ty_align`, `ty_bytes`, the record
  with its padding, the three facts of the address in `access`).
  `to_bytes(pack(x))` has no law that ties it to `to_bytes(x)`.
- **Facts of two tokens: the text is ahead of the code.** 4.6 states the
  rule for a request and for `apart_ranges`; the code states `apart` and
  `agree` at a hole only. The closure of 3.2 reads no disequality
  (`Not(Eq(p, r))` does not follow from `Not(Eq(p, q))` and `Eq(r, q)`),
  and 3.1 does not read a function-typed hypothesis as a guarded fact, in
  the checker or in the kernel. On the request side `apart` turns
  LUS4008 into a decided refusal and no program was found that it makes
  accepted. `Eq(x, y)` at `u64` from `agree` needs `.Init` injective.
- **Bytes, holes of soundness**: closed: `Valid` at `Ref(T)` owes the
  bound of its cell; `device.read` asks `Plain(T)`; `as_uninit` and
  `as_bytes` take the whole access, `as_full_bytes` takes an `.Init`
  content at any part. Open: `as_full_bytes` takes an array of arrays
  with an `.Uninit` element at any part; **`to_bytes(cells)` of a
  variable of array type is read as full**, and an erased array is the
  list of the contents of its cells, so `Valid(u32, to_bytes(cells))`
  holds of four bytes nothing defined (reproduced, accepted by checker
  and kernel; in work). `raw = device.read(at = RAW).got` with `RAW:
  Ref(Array(Byte, 4))` is LUS7001. The pieces of an erased `at_cell` or
  `at_offset` at any number pass the first two cases of the bound of
  3.5; the text does not say why that adds nothing.
- **`lang.md` section 8 against the code, what is left**: the search
  under each case of an address that is a `match` (4.6) is not built, so
  such a request is LUS9001 and no request meets the eight scrutinees of
  LUS9006. A draft is `address-match-draft.patch` (applies on 285fccde):
  a move `Kind::Case` in `moves.rs`, `cases.rs` that splits on the
  innermost local scrutinee under each constructor (nested, up to eight),
  finds the token at the reduced address by conversion, and binds
  `(found, rest..) = match s { .C(..) { (token, others..) } }` in front of
  the statement; every branch takes every token of the set, so none is
  used in one branch only. A field type that differs by case is the head
  they share with a `match` at each argument that differs, the request
  type where it fits every case. The read of the one-scrutinee case goes
  through, and the result asking `left` and `right` back splits again and
  finds each. Then 3.1 fails with TooDeep (LUS9002) on any goal once a
  fact in scope holds such a `match`: `PartLt(1, part_sum(match s {..},
  match s {..}))` and even `Eq(second, first)`. `same_address` asking
  `Eq` of an address that is such a `match` fails the same way, so the
  draft skips that ask when either address is stuck. Left to decide: the
  part and content of a token that a case joins (a `match` of two parts is
  what 3.1 cannot read), the text's own example where the address is
  stuck only through an equation (`same: Eq(larger, match ..)`), and a
  scrutinee that is not a local. Over the real `std`, the one-scrutinee
  program gives LUS9002 before the request is asked. A read whose sides give two values, or a side that fails
  (`Reach::Fails`), is LUS4005 and not the LUS4008 its row describes. The
  kernel refuses the proof of a split read from source ("Malformed"). At
  64 moves a request is the error it would be with no move, with no note.
  A hole that fails after 128 hypotheses keeps its code and has a note;
  the row of a code of its own was rejected (`rationale.md` 8).
- **Externs made lemmas**: `forget_at`, `apart_ranges` and
  `released_objective` are proved in Luminus, with the same statement.
  The rest of the audit is machine: opaque `Ref`, `View`, `Byte`, or one
  primitive move that no other composes. `below_frozen` would follow from
  `thaw`, `agree` and `bounded` but `thaw` asks `Splits(T)`. Seen on the
  way: the checker does not mend again a cut of a range whose base is
  itself an `at_offset` (over a plain array it does), so `apart_ranges`
  mends by hand; the work test bounds every definition of the library at
  28,000 calls, so a long proof is split in private helpers; a definition
  that a builtin of the checker names has to come after the moves its body
  uses, or LUS9003. `model/README.md` still shows `released_objective` as
  an extern in an older listing near line 2089.
- **`Kept` at `Ref(T)`**: the pieces of a `Ref(U)` with `T` other than
  `U` count as kept, and no law of the library says `piece(T, ..)` is
  `piece(U, ..)`. It holds where pieces carry no type, as the model reads
  them; it rests on that reading.
- **Two statements of bytes the model refuted, text ahead of code**: (1) a
  `u64` cell made by `as_value` at part 1 over the pieces of an address:
  the cell keeps the pieces, `to_bytes` says numbers, and `as_full_bytes`
  then a `Byte` read gives a number where memory holds a piece. (2)
  `to_bytes` is not one to one where a value has an empty cell inside:
  `[.Uninit]` and `[.Init([.Uninit])]` at `Array(Array(u8, 1), 1)`. Written
  in `lang.md` 3.5 and `rationale.md` 3.5 (`d8208b7f`): `Kept` asks a number
  at an integer at every part, padding stays below part 1, and the
  `to_bytes` case of `Kept` and `from_to_bytes` ask `Filled`. Code and
  `std/bytes.lus` follow in the review of the kernel's `Kept`. The model
  proves `as_value` weaker: its `Valid` asks a filled value and a type that
  keeps no erased level; a record whose field is an array of cells of no
  size still keeps one.
