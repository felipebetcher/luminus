# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the next agent that writes it

Everything found before the fifth pass is written, but these:

- **Section 8**: three codes, LUS3007, LUS4026 and LUS4027, with their
  constants, in the commit of the lane that raises them.
- **Section 8, a fourth code.** 2.5 says that a lambda captures no variable
  whose type is of class `0` and not objective, and gives the error no
  code: the title of LUS4004 is "captures a runtime variable", and a fact is
  none. The lane that raises it adds the row, LUS4028.
- **3.1, 5, and the forms**: the guarded facts of `size`, one pass for
  `p > 0` and the bounds, `part_*` on literals, a read of a record as one
  load for each leaf, what `End` gives, what a cut gives of a `tracked`
  field of an `.Uninit` content, the order of the tuple of a dependent
  field's cell. The entry names the report of the kernel as its source, and
  the report is not in the tree: each needs its sentence from the lane that
  found it.
- **`rationale.md`** has no entry for `AtomicUpdate`, for "mentions" and for
  the frame mark: no reason was given. Nor for what the fifth pass wrote
  with no reason in hand: `Self` of 3.7 at all the same parameters, the
  access asked by a result after the cell of a local ended (LUS4018), how a
  token leaves a branch, two constants at one address.
- **LUS2018 in section 8** still lists "`const` on a term of class `0`"
  with no word of the head of a result (2.15).
- **Rule 2 of 1.3, from the kernel's writer.** Decided: a call that unfolds
  to a `match` that does not reduce has the class of the sort its
  definition declares, the call's rule first; a declared sort `1 Type` or
  `tracked Type` gives "counts as", as a variable; a branch that is the same
  `match` again is read at the class the others share; a type known to be
  used once and of a class not known counts as `1`, and `1` written on it is
  LUS2018, since no instance is of class `*`.
- **2.3 and 2.10, what a some-type is in the core.** Decided: a tuple type
  whose last field is named `self` and whose other fields are erased. No
  source field has that name, so a tuple written with erased fields, `(k: 0
  u64, v: Point)`, is a record and is cut field by field. The cell type of
  a dependent field is a some-type, with its value in `self`. Today both
  checkers tell a some-type by its marks, and differ on that tuple.
  Also from the writer of some-types: only a `type` leaves parameters out,
  not a declared former; a former with a positional parameter that is a
  type has no some-type by a bare name; LUS2037 is raised for an index as
  for a parameter; `x.ref` leaves out every positional value parameter.
- **2.10, a list of contents for an array.** "Of length `n`" is what a list
  given for `Array(T, n)` owes: the length is decided equal to `n`, from a
  list written out, `[e; n]`, or `length(v)` with a proof in scope.
- **2.2, 2.11, the integers.** Decided: one declared former,
  `Integer(sign, width)`, of class `*`, and `u8` to `i64` are its eight
  definitions, so a call finds its keys from the type of an operand. The
  conversions are three, generic in both ends: `convert` (owes that the
  value fits), `convert_checked`, `convert_wrap`; today there is none
  between signs. `Int` division rounds towards zero, with `int_floor` and
  `int_mod` beside it. Section 6 and 2.11 list no name of `Int`, no `mul`,
  `div`, `rem`, `bitwise` of `Nat`, no operation of `machine.lus` by name;
  3.1 names `nat_inj` and not `int_inj`; a shift on a signed type owes
  `int(b)` in range, not `nat(b)`; signed division owes that the divisor is
  not `-1` where the dividend is the lowest, not "the quotient fits".
- **4.6, addresses.** Decided: `align(T)` beside `size(T)`, and `Aligned(T,
  at)` is the definition `Eq(rem(nat(address(at)), align(T)), 0)`, so a tag
  in the low bits is proved free. "Inside its allocation" of `placed` is
  `Le(add(nat(address(at)), size(T)), pow2(64))`. The laws that bring an
  address back (`with_address_same`, `with_address_twice`) have no name in
  2.10. `address(to)` and `address(a)` are `address(at = ..)`;
  `memory.static(value = 0)` gives the literal no type; line 681 names
  `u64_bound`; the example of 2.12 leaves `half(nat(t1))` for a division.

- **4.9, ghost state, from `ghost.lus`.** The text gives rules and the file
  the signatures: `Algebra(M)` with a total `core`, `Own`, `make`, `cut`,
  `join`, `valid`, `update`, `forget`, `Law(S)`, `Token`, `Fits`, `start`,
  `step`, `Variable`. As written, 4.9 is not sound: `valid` gives
  `Valid(value)` and an `Own` is objective, so an algebra whose `Valid` is
  an `In(v)` carries it to another thread. `valid` owes
  `Objective(algebra.Valid(value))`. An `Own` is ended by `forget`.
- **4.8, a local invariant.** `Runs(kind, thread)` is `Eq(owner, thread)` at
  `.Local(owner)` and `Unit` otherwise; `create`, `open`, `open_permanent`
  and `cancel` take it. The four formers declare `-> 0 Type`.
- **4.2, `spawn`.** `.Error` gives the state with the fact that it is the
  state given, `(back: S, same: Eq(back, state))`: with no equation an
  access that comes back is at an address the caller cannot relate to its
  own. Section 5 does not say what the block of a thread holds (the handle,
  the result, the code address, the state), nor that `join` frees it.
- **Rule 2 of 1.3**: an application whose head is a projection,
  `algebra.Valid(value)`, has the class of the sort that ends the type of
  the field, as an applied variable has. **2.3**: the head of an
  application is no occurrence that makes a binder implicit. **3.8**: a
  hole of `Objective(P)` reads the facts `Objective` in scope for what is
  not decided. **4.6**: two tokens that are definitions over one `Own`
  differ in a value argument; a request that leaves it open is LUS4020.
- **Section 5, the branch after a read.** It follows every read whose order
  does not acquire, `Reads(order) = .No`: a `.Relaxed` load, and the read
  of a `fetch_add`, a `fetch_sub` and a `compare_exchange` at `.Relaxed` or
  `.Release`. The text says `.Relaxed` only. `bytes.value` is a `freeze`
  where a byte is `i8`, and no instruction.
- **4.9, a prophecy is resolved beside the instruction.** `prophecy.resolve`
  runs and compiles to nothing; it stands between `open` and `close` with
  the one atomic instruction and is not counted by LUS4024. **4.10**:
  `fetch_add` and `fetch_sub` owe that the rule has no `.Held` value.
  **2.12**: `==` on the addresses of two live cells decides whether they
  are one cell; the text says less. **Section 5**: a `.Sequential` store on
  arm64 is followed by a full barrier until the model states RC11's order.
- **Section 6**: the new names of `ghost.lus`, `prophecy.lus`, `dlist.lus`,
  `machine.lus`, `prelude.lus`, `memory.lus`, `device.lus`, `ord.lus`.

## `docs/scratchpad/classes/lib/`, taken by the next agent that writes it

- **`atomic.lus`, `fetch_add` and `fetch_sub`** owe that the rule has no
  `.Held` value, `no_turn`, and not only that the present value is `.Open`:
  an update may land right after a `.Held` write that is not the last. The
  model proves `cell_rmw` with that premise. **`compare_exchange`** is
  proved giving the value found.
- **`machine.lus`**: `Integer(sign, width)` becomes one declared former and
  `u8` to `i64` its definitions; the keys lose their defaults and are found
  from an operand; `nat` is over `Integer(.Unsigned, width)` and `int` over
  any `Integer`; `widen`, `narrow` and `narrow_checked` become `convert`,
  `convert_checked` and `convert_wrap`, generic in both ends. **`memory.lus`**:
  `align(T)`, and `Aligned` as a definition over it.
- **`arc.lus` and `mutex.lus`** name `eq_u64` and `add_u64_checked`, which
  are `eq` and `add_checked` now.
- **No example uses `device.lus` or `eq_ref`.** `Int` has no lemma.
- **Every body of `mutex.lus` and `arc.lus`** is one reading of the rules: no
  checker has accepted it, nor `dlist.lus`, nor the four examples of
  threads.
- **`ghost.lus`**: a move that ends an `Own`, `forget`, which `count_end`
  of `arc.lus` uses in place of a permanent invariant, and gives its `Mask`
  up. Only `Variable` is written of the fields of a `Law`: a map and a
  multiset have no form under `Eq`. **`threads.lus`**: `.Error` of `spawn`
  gives `(back: S, same: Eq(back, state))`; the examples abort there today.
  **`trade.lus`**: `AtomicUpdate` is not written.

## `compiler/`, taken by the next agent of the core lane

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
- **A false equation is proved.** A binder `a: 0 Array(T, n)` becomes `a: 0
  List(Content(T))` in the core, with `n` dropped (`lus_elab/src/memory.rs`,
  `content_of_array`), and the core's rule for a list where an array is
  expected compares no length (`check/typing.rs`). So `array_len(.Nil, T =
  u64, n = 5)` proves `Eq(Nat.Zero, 5)`, and both checkers pass it. The
  kernel has the rule with the length now. First entry of the lane.
- **`lus check` on `arc.lus` does not end** since some-types came in; every
  other file ends in a second.
- **A call through a field of a key that takes or gives a token** is no
  action: `A.alloc(T = Node).made` loses the `state` of its result (LUS4018
  in `chain.lus` and `vec.lus`). `hoist::calls_an_action` reads globals
  only, and `eval::gives_a_new_value` reads no type. Bound in the
  elaborator alone, the core says LUS2028. Rule 6 of 1.3 is by the type of
  the callee, whatever its head.
- **`check/nosize.rs`, `in_table`** knows the size of `u64`, `Ptr` and
  `Ref` only: `Thread(R)`, the integers of other widths, `Byte` and
  `Unaligned(T)` have none, so a binder of one is lowered as holding
  nothing. `Builtins` has no entry for them, and the elaborator sets none.
- **The table of actions lists every instance of a trait**: `malloc =
  Allocator(heap, Heap, alloc, ..)` is a constructor applied to names, a
  value form that unfolds, and no action. The core refuses `Kept(odd)` and
  `Eq(memory.malloc.State, memory.Heap)` in a type (LUS4021), against 4.7.
  The writer of arrays and of actions through a key has it.
- **A some-type is told by its marks** in the core and the elaborator, so
  `(k: 0 u64, v: u64)` in a cell is malformed to the core where the kernel
  cuts it. It is told by the field `self` (the entry of `lang.md` above).
- **A variable that a branch of a `match` binds, and a lambda parameter**,
  are no cells yet: `.ref` of one is LUS9001. A constructor through a
  some-type whose parameter nothing fixes says "cannot work out `?1`".
  The CLI holds the lock of stderr while the worker runs.
- **`lus_core/src/objective.rs`** takes a type known to be of class `1`
  as objective. A `1 type` that holds a token is not: `Vec` holds an
  `Access`. Only class `*` is objective by its class; a `type` of another
  class is read field by field, and `T: 1 Type` is not decided.
- **A hole of `Objective(P)`** is not decided (LUS3007 is not raised): it
  needs a kind of evidence the kernel accepts. `mutex.lus` waits for it.
  LUS4028 shows the variable and not the part of its type that is not
  objective; a local function's captures are not checked.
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

## `compiler/`, taken by the next agent of the backend lane

- **`.ref` of a constant has no form in the core** (a string literal has
  three: `Term::Str`, `Form::Bytes`, `Form::Frozen`). The backend emits
  static data for every value form, reached today only through
  `lower_entries`, a stand-in. The join is one arm in `form()` of
  `lower/body/memory.rs`. The address of a field or an element inside a
  constant is not built. LUS9004 is still raised at its two old sites.
- **No source test of the backend runs**: the elaborator does not yet give
  a whole program of the new library. The rows of `bytes.lus` are planned
  by hand in their tests, and the tests of threads set `builtins.ptr` to
  `Thread`, since the core gives those types no size.
- **`Unaligned(T)`** has no layout at alignment 1. **`u8` and `Byte`** do
  not cross to C, have no constant in static data and no operator; `narrow`
  and `widen` are in the IR and no extern lowers to them. The rows of
  `machine.lus` are keyed on the old names. **The `.Error` path of `spawn`**
  is taken by no test. **The interpreter** runs a thread to its end at its
  `spawn`, so a thread that waits on its parent hits the step bound.
- **A `.Sequential` store on arm64** is `stlr` and owes a full barrier
  after it, `dmb ish`, while the model states the stronger order (the entry
  of `model/`). On x86-64 it is `xchg` and owes nothing.
- **`b8` and `ptrtoaddr`** are written and run on no LLVM: the clang here
  is 21. `lus_cli/src/build.rs` emits before it finds clang; it has to find
  it first and call `emit_for` with its dialect.
- **`Row::LtU64` and `Row::AddU64`** are found through `Builtins` only;
  the text form of the runtime IR puts a constant on one line and the
  reader refuses lines over 65,536 bytes; the check of the new `main` does
  not look at how a token binder is marked.

## `compiler/`, taken by the next agent of the kernel lane

- **A list given for an array**: the kernel takes a length that converts or
  an `Eq(length(v), n)` in scope. The rule reads `length` through `.Nil`,
  `.Cons`, `[e; k]`, `append`, `take`, `drop`, `update`, `contents` and a
  term of type `Array(T, m)`, and gives the equality to 3.1.
- **`copy` of `ghost.lus`** is refused: `algebra.core(value)` in its result
  type, a call through a field of a binder of a type of class `0`, is "a
  call that is no term". Who is wrong is not settled.
- **A cell, a cut, or the address of a dependent field** is typed only
  where its place states the type; as the direct body of a function, a
  scrutinee or a call head it is refused as malformed. The elaborator has
  to bind each. **The old passes of lends and contents** still walk bodies
  with forms, and type terms again in a context with no definition of a
  branch; only the binding of a call is fixed. **The frame mark** is told
  by its place only in typing; the marks walk is looser. **The core carries
  no visibility**, so the kernel cuts any type of one constructor; LUS4022
  is the elaborator's alone.
- **`lus_cli/tests/kernel_library.rs`** runs the kernel on every accepted
  declaration of the library named by `LUS_LIBRARY`, and lists the
  refusals it expects: 21 today, 18 of them a list for an array that the
  library still writes as a bare list, `malloc` (the core's table),
  `Rest` of `vec.lus` (the elaborator names the value of a dependent cell
  by its field), `copy`. With the variable unset it reads nothing.
- **`check` with no name** is what `mutants.rs`, `evidence.rs` and
  `strict.rs` call; it reads every tuple as a record. `tests/source.rs`
  filters the refusals of the three instances of its library; it flips
  when the core's table is fixed. `matching::refine` pushes a twin without
  the content `push_twin_holding` keeps.
- **Left by the writer of the classes**: a call is read before its caller
  unfolds it, and no caller was audited; a `match` under a `let` in result
  position is not checked branch by branch.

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
- **Bytes** are not in the machine: the cell of ORC11 becomes the byte, an
  access that is not atomic is a program over byte accesses, and an atomic
  access of 2, 4 or 8 bytes is one step over that many cells with one stamp
  in each. Then `ty_size` in bytes, padding, widths, wrapping arithmetic.
- **`mutex.lus`**: `Guard` carries `In(view(w))`; `make` takes `Lt(depth(P),
  level)`.
- **`bytes.lus`**: every extern.
- **`placed` and `aligned_bytes`** of `memory.lus` and `bytes.lus`:
  `Aligned(T, at)` is over an address of any type. The model has neither.
- **`model/README.md`** lists a `mutex.lus` and an `arc.lus` that the rules
  of the language refuse. The files of `lib/std` are the statement now.

## `docs/lang.md`, waiting

- **4.9, `AtomicUpdate`** has rules and no signature.
- **Bytes of an address.** No function names byte `k` of the number of an
  address, so `value` of a `piece` and `freeze_bytes` of a piece have no
  equation. It waits for bytes in the model.
