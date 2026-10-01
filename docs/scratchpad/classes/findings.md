# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the next agent that writes it

Everything found before the fourth pass is fixed, with concurrency and
bytes written. Found by it, and decided in "Where it stands" of the README:

- **Rule 2 of 1.3**: a call of a definition that does not reduce has the
  class of the sort its definition declares. **Prelude**: `Unit` is a `0
  type`. **4.10, 4.8**: every instruction that names a `thread` takes the
  `Mask` of that thread and gives it back. **3.7**: a `match` that does not
  reduce splits when each branch does; `Self` is the former at all the same
  parameters. **4.6**: `split_stake` and `join_stake`. **0**: which externs
  of concurrency have no lemma yet (`Own`'s moves, `prophecy.new`, a `Mask`
  from the `RootMask`, `.Sequential`).
- **3.1, from the kernel's writer**: the two sides of an order over parts
  are read left then right; `Not(PartLe(p, q))` is `p - q > 0` and
  `Not(PartLt(p, q))` is `p - q >= 0`; a difference over parts is scaled as
  a fact is; the arguments of a product that is one unknown are not read;
  `size(Array(T, n))` met twice is one unknown with its facts stated once;
  `size(T)` at a closed `T` is a closed number only where the layouts are
  known, and an atom to the kernel. **2.10**: the tuple a cell and a cut
  give writes no mark on a field that is a token.
- **2.10, the `escape` example**: the cell ends before the value of the
  block is given, so an access asked by the result is LUS4018, "went to the
  `}` of `x`", not LUS4019.
- **2.6, 2.14**: a token leaves a branch as a token of the scope outside
  it (the entry, not "at an address"); a content the branches leave
  different is the `match` of the scrutinee only where the scrutinee is a
  variable, and an erased field of the branch's value otherwise; what
  holds for a loop in tail position of a branch; a state written `name: T`
  starts from the variable of its name where there is one. **2.15**: two
  constants with equal values may share an address.
- **Section 8**: three codes, LUS3007, LUS4026 and LUS4027, with their
  constants, in the commit of the lane that raises them.
- **3.1, 5, and the forms**: the entries the writers of the arithmetic, the
  backend and the kernel left after this pass started are in the README's
  "Where it stands" and in the report of the kernel: the guarded facts of
  `size`, one pass for `p > 0` and the bounds, `part_*` on literals, a read
  of a record as one load for each leaf, what `End` gives, what a cut gives
  of a `tracked` field of an `.Uninit` content, the order of the tuple of a
  dependent field's cell.
- **`rationale.md`** has no entry for `AtomicUpdate`, for "mentions" and for
  the frame mark: no reason was given. It cites `compiler.md` in 8.

## `docs/scratchpad/classes/lib/`, taken by the next agent that writes it

- **`vec.lus`, `lend`** ends in `(element = cell)`; the parser now reads
  `(element)`. **`memory.lus`, the comment of `Shell`** says "holds what it
  was cut with"; it is "what the content of the shell has".
- **The listings of `mutex.lus` and `arc.lus` in `model/README.md`** are
  refused by the rules of the language in many places: a `match` between
  `open` and `close`; `fill` capturing tokens; `arc` making its invariant
  at level 0, leaving its `Shell`, cutting below part 1 a content that
  holds an `Own`, leaving an `Own` after the last `drop`, with no bound on
  the count; tuple patterns with bare names on erased fields; names bound
  twice; fields that do not exist; `()` as a value; operators in erased
  arguments. The files are written from `lang.md` 4.8 and 4.10, with the
  listings as the sketch.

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
- **Where the core differs from the kernel and from `lang.md`**
  (`lus_kernel/tests/agree_forms.rs`, four tests not run): `tracked`
  written on the fields of what a cell and a cut give (the writer of the
  elaborator's memory has it); `type_of` accepts a read with a `Full` proof
  of another content, and a mend whose content is ill typed in an erased
  field. The last two are refused by the elaborator's own unification
  today, and by the kernel; the core should refuse them itself.
- **From the writer of the elaborator's memory.** `Full` is no goal form
  of `Ctx::ask`, and `content_at(contents(items), nat(i))` is not brought to
  a constructor, so a read at an index is LUS4005. The class of `A.State`,
  a field `State: tracked Type` of a key, is not known, so it is no token.
  `check/erased.rs` raises LUS6001 on `at_cell` and `at_offset`: an erased
  function that gives an address is fine in the new language; LUS6001 goes
  where the new library's names are set. A read is bound in front even
  inside an argument for a `0` binder, where it is a mention. A loop state
  and a parameter of a function that calls itself are no cells yet.
  `forget_at` is not written. `.ref` of a constant is LUS2038. The kernel
  has no rule for a list of contents where an array is expected; the core
  has one now.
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
  a whole program of the new library.
- **`Row::LtU64` and `Row::AddU64`** are found through `Builtins` only;
  the text form of the runtime IR puts a constant on one line and the
  reader refuses lines over 65,536 bytes; the check of the new `main` does
  not look at how a token binder is marked.
- **Two constants with equal values share an address** (`Builder::data`);
  `lang.md` 2.15 does not say.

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
