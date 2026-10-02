# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the next agent that writes it

Everything found before the sixth pass is written, but these:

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
- **`rationale.md`** has no entry for `AtomicUpdate`: no reason was given,
  and the rule has no signature to read one off.
- **LUS2018 in section 8** still lists "`const` on a term of class `0`"
  with no word of the head of a result (2.15).

Found by the sixth pass, and not fixed:

- **3.1, `Int` in the problem.** "Every unknown of the integer sort carries
  `x >= 0`", and an `Int` atom is of that sort with "no at least zero": the
  text of the problem does not say how `int(x)` of a signed `x` is stated.
  Nor does it give the facts of `int_div`, `int_rem`, `int_floor` and
  `int_mod` by a literal, which 3.1 now names as interpreted, nor of
  `magnitude`. `half_up` of `widths.lus` and every shift of a signed
  integer rest on them.
- **3.1, `align` in the kernel.** `size(T)` and `align(T)` are atoms to the
  kernel. `tagged.lus` is decided from `align(u64)` being eight and
  `size(u64)` being eight, so its certificate is one that the kernel cannot
  check as the text stands.
- **3.8, a `* type` over a fact.** "A type of class `*` is objective", and
  `Dec(In(v))` is of class `*`: its `.Yes` holds a fact of one thread. In a
  content it is only mentioned, and a tracked function takes it apart.
- **3.8, `Array(T, n)`** is written as objective when `T` is, by the rule
  of `Splits` for an array. Nobody decided it.
- **2.10, the code of a length that is not decided.** The text says
  LUS3001, since the equality goes to 3.1. Nobody decided the code.
- **2.3, a positional parameter that is a type, written by name.** With
  `Guarded = tracked type (P: tracked Type, state: u64)`, the text does not
  say whether `Guarded(P = Q)` is the some-type that leaves `state` out.
- **2.11, a literal at `Integer(sign, width)` under keys that are not
  closed.** The text asks a closed sign and width. A function that is
  generic in both and writes `0` has no rule.
- **4.9 and section 6** name `AtomicUpdate`, which `trade.lus` does not
  have (the entry of "waiting" below).

## `docs/scratchpad/classes/lib/`, taken by the next agent that writes it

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
- **A some-type is told by its marks** in the core and the elaborator, so
  `(k: 0 u64, v: u64)` in a cell is malformed to the core where the kernel
  cuts it. It is told by the field `self` (the entry of `lang.md` above).
- **"Known to be used once"** (D7) is not what the core's `class.rs` tests:
  it asks the class to be known. The kernel has it. Nor has the core the
  class of a call and of a `match` that do not reduce, or a `match` checked
  branch by branch against a sort.
- **A variable that a branch of a `match` binds, and a lambda parameter**,
  are no cells yet: `.ref` of one is LUS9001. A constructor through a
  some-type whose parameter nothing fixes says "cannot work out `?1`".
  The CLI holds the lock of stderr while the worker runs.
- **What the fifth pass of `lang.md` wrote and no crate has**: `0 match`
  and `1 match` in the parser; a mark on a type of a class not known read
  at the instance; a binder of type `Unit` built and left out; a default on
  an implicit binder taken after unification; LUS4028 for a lambda that
  captures a fact that is not objective, and LUS4004 only for a lambda that
  runs; a declared function to `Empty` accepted; `-> const Unit`.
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
- **`b8` and `ptrtoaddr`** are written and run on no LLVM: the clang here
  is 21. `lus_cli/src/build.rs` emits before it finds clang; it has to find
  it first and call `emit_for` with its dialect.
- **`Row::LtU64` and `Row::AddU64`** are found through `Builtins` only;
  the text form of the runtime IR puts a constant on one line and the
  reader refuses lines over 65,536 bytes; the check of the new `main` does
  not look at how a token binder is marked.

## `compiler/`, taken by the next agent of the kernel lane

- **A cell, a cut, or the address of a dependent field** is typed only
  where its place states the type; as the direct body of a function, a
  scrutinee or a call head it is refused as malformed. The elaborator has
  to bind each. **The old passes of lends and contents** still walk bodies
  with forms. **The frame mark** is told by its place only in typing; the
  marks walk is looser. **The core carries no visibility**, so the kernel
  cuts any type of one constructor; LUS4022 is the elaborator's alone.
- **A some-type is told by its marks**; it is told by the field `self`.
- **A callee whose type is of class `0`** (a type former, an erased or a
  tracked function) has no binder in the program: `count = function (held:
  0 Rack(T = u64, K = odd))` is refused with "a call that is no term stands
  where no code is". **`malloc` of the new `memory.lus`** is refused with
  "the table of actions is wrong". **A read of a local with an address and
  an operator bound in front of one statement inside a branch**, `.No {
  pass(v = x, w = n - 1) }`, is refused.
- **The kernel has not read the new library.** It runs on `lus build`, and
  no file of `lib/` gets that far yet.
- **Left by the writer of the classes**: a call is read before its caller
  unfolds it, and no caller was audited; a `match` under a `let` in result
  position is not checked branch by branch; the rule of a list for an
  array types the term twice and reads a typing error as "not this rule".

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
- **`prophecy.lus`**: `new` and `resolve`. **`invariant.lus`**: `Runs(kind,
  thread)` is `fam n = Thread k` of `threads/local.v`. **`memory.lus`**:
  `with_address_same`, `with_address_twice`.
- **`mutex.lus`**: `Guard` carries `In(view(w))`; `make` takes `Lt(depth(P),
  level)`.
- **`bytes.lus`**: every extern. The model has no bytes yet.
- **`placed` and `aligned_bytes`** of `memory.lus` and `bytes.lus`:
  `Aligned(T, at)` is over an address of any type. The model has neither.
- **`model/README.md`** lists a `mutex.lus` and an `arc.lus` that the rules
  of the language refuse. The files of `lib/std` are the statement now.

## `docs/lang.md`, waiting

- **4.9, prophecies.** Nothing declared resolves a prophecy at an atomic
  instruction: `prophecy.resolve` runs, so it is refused while an `.Atomic`
  invariant is open (LUS4024), and "an erased value that reads no prophecy"
  has no type. It waits for prophecies in the machine of the model.
- **4.9, `AtomicUpdate`** has rules and no signature.
- **Bytes of an address.** No function names byte `k` of the number of an
  address, so `value` of a `piece` and `freeze_bytes` of a piece have no
  equation. It waits for bytes in the model.
