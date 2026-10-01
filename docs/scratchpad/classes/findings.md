# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the next agent that writes it

Everything found before the third pass is fixed. Found by it:

- **2.10 "Bytes", 3.3, 3.5, 4.6, 5, section 6, `rationale.md` 2.10**:
  `Byte` is a plain `* Type` of one byte, in the program, with
  `bytes.number`, `bytes.piece` and `bytes.value` (D51). The rules written
  for it as a type of class `0` with a size go: that it fits `T: 1 Type`
  only as the cells of an array, that a read of one is LUS2019, that its
  content is forgotten by a rule of its own. Reason: every system that has
  a raw byte makes it a value (Rust, C++, LLVM 23); the first design kept
  it out of the program for fear of what a `load i8` does to a piece of an
  address, and paid four exceptions for it. Bytes all `.Uninit`, the
  alignment and `freeze_bytes` are as D53 and D54 say.
- **2.10, 2.3**: what "mentions" is, and that the cut of a cell of a
  some-type goes through to the fields of its value (D20). **0, 2.10**: the
  frame mark has the built-in type `Frame(at)`. **2.10**: the mend at part
  1 takes any content whose fields are what the cells hold, not only a
  constructor that is written. Found by the writer of the forms.
- **3.1**: which guarded facts `size(Array(T, n))` gets and in what order
  (with `s` its unknown and `e` the term of `size(T)`: guard `s - 1` gives
  `n - 1` and `e - 1`; guard `n - 1` gives `s - e`), that `s` is numbered
  after the unknowns of `size(T)` and then of `n`, that the facts `p > 0`
  and the bounds of `nat(x)` are one pass in the order of the unknowns,
  and that `part_sum`, `part_half` and `part_of` compute on literals. The
  kernel numbers a goal from this text. **5**: a read or a write of a
  record is one load or store for each leaf; the cell of a local of a type
  with no size is a slot of no byte, with an address.
- **From the kernel's writer, on the forms** (0, 2.10, 3.7): what the end
  of a cell gives (`Unit`); what a cut gives of a `tracked` field when the
  content is `.Uninit` (nothing); the order of the tuple that is the cell
  type of a field that mentions others (parameters left out in the order
  they are declared, then fields in order, each `0`, then the field);
  `Self` in 3.7 is the former at all the same parameters, value parameters
  too, since one can choose a field's type; a part is whole when it is `1`
  by conversion, or by a proof the elaborator casts along; a tuple type is
  a record for a cut.
- **Section 8, LUS2031**: its title says "class `1`" and it is raised for
  `tracked` too. The title changes in the elaborator's lane, with its
  constant.
- **2.15**: a constant of class `1` is "a constructor with no token
  inside", and `.Nil` of `Holds` is a token; say whether `const` over an
  empty `Stack` is ever allowed.
- **2.11, 4.7, section 6** describe eight integer types and `Int`; the
  library has `u64` only until its file is written.
- **`rationale.md`** has no entry for D63 and D76: no reason was given.

Found by the writer of the search:

- **4.6, an unknown and an open argument.** "A request that mentions an
  unknown waits for the end of its statement" and "the arguments that the
  request leaves open are found by unification with the candidate" name
  the same thing twice: nothing tells the two apart. The search reads an
  unknown of a binder that the same call leaves out as open, and any other
  unknown as one the statement fixes.
- **4.6 against section 8, a build outside its module.** "Building" says a
  request is built where the constructor is visible, and is LUS4018 where
  its type does not allow a build. The row of LUS4022 says a build outside
  the module is LUS4022. The search follows the row.
- **4.6, the fields of a record.** "The `tracked` fields of a local that
  holds a record" states no condition, and "opening" asks a visible
  constructor of a `tracked` value. A path reaches a field only where the
  constructor is visible (2.10), so the search asks it of both; a tuple is
  always open.
- **2.7, 4.6, a call bound in front.** The end of its statement is not
  said. The search takes the binding in front as a statement of its own:
  its requests are asked for the last time right after it.
- **4.6, a fact that the search reads.** Two facts of one type in scope
  both answer. The search takes the first: a fact is copied and both say
  the same. `lang.md` does not say so.
- **4.6, which token is opened.** A token is opened when a field of its
  one constructor has the type former that is asked, read off the
  declaration; the arguments are compared after it is open.

## `docs/scratchpad/classes/lib/`, taken by the next agent that writes it

- **`vec.lus`, `lend`** ends in `(element = cell)`; the parser now reads
  `(element)`.
- **`memory.lus`, the comment of `Shell`** says "holds what it was cut
  with"; it is "what the content of the shell has".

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
- **"Known to be used once"** (D7) is not what `class.rs` and the kernel's
  `class.rs` test: both ask the class to be known. An `extern` that gives
  `(x: T, token: Tok)` is a term in both today.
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

- **LUS6008 and a `tracked` instance.** Section 5 refuses a body that reads
  a binder erased at an instance of class `0` or `tracked`. A mention of a
  token is nothing, so it fires for class `0` only.
- **A `match` on an erased value of a sized type with one constructor** is
  still `ERASED_MATCH`; rule 5 of 1.3 allows it.
- **No source test of the backend runs**: most wait for lends, so the arm
  of the differential test for a call that is no term is not exercised.
- **`memory.alloca`** gives a plain `Ref`, and the verifier of the runtime
  IR still refuses the address of an `alloca` in a `return`, a store or a
  tail call. **`main_of`** takes only the old `main`. **`plan_field`**
  repeats the core's rule for seeing through a some-type, which is private
  in `check/tokens.rs`.

## `compiler/`, taken by the next agent of the kernel lane

- **A cell, a cut, or the address of a dependent field** is typed only
  where its place states the type; as the direct body of a function, a
  scrutinee or a call head it is refused as malformed. The elaborator has
  to bind each. **The old passes of lends and contents** still walk bodies
  with forms. **The frame mark** is told by its place only in typing; the
  marks walk is looser. **The core carries no visibility**, so the kernel
  cuts any type of one constructor; LUS4022 is the elaborator's alone.
- **No test runs the two checkers on the same form.** Where they are most
  likely to differ: what `End` gives, the fields a cut gives, how the body
  names the frame mark, a some-type against a tuple written with erased
  fields, the cell type of a dependent field, products of literals.

## `docs/lang.md`, waiting

- **4.9, 4.10.** `Own`'s four moves, `Law`, `prophecy.new`, `AtomicUpdate`,
  the atomic instructions, `Pending`, `At`, `Seen` are rules and tables
  with no signature. The library files of those steps write them, and
  `lang.md` follows.
- **4.8, D67.** How `open` says that a `.Local(thread)` invariant takes the
  `Mask` of that thread is a rule with no type yet.
