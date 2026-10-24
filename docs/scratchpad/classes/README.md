# Round: classes

The round changes the language in two moves. The first is written: classes
on types, contents, places, `const`, modules as values, traits as records.
The second is decided here and written nowhere yet: an address apart from
the right to use it, with everything the proposal of the owner built on it,
from a cell to a mutex under weak memory. `Ref(T)` is a copyable address.
`Access` and `Alloc` are tokens the checker counts and the program does not
run. Lends, `Ptr` and twins go. Nothing is left out for its cost. The round
closes when the compiler is in that language. The notes this file replaced
are in git at 22e6b4f.

Beside this file: `proposal.md` is the proposal of the owner, translated;
`reasons.md` is why each entry was decided and what was rejected, for
`rationale.md`; `findings.md` lists what was found and is not fixed yet.

## Done when

- `lang.md` and `rationale.md` state the four classes and the token model,
  up to invariants and memory orders. No lend, `Ptr`, twin or `Const` is
  left in the documents, the library, the compiler or its tests, as a
  construct of the language. Ruled 2026-10-24: the library function
  `vec.lend` (an address and a `Trade`), `examples/lend.lus` and the tests
  that follow them keep the English word, since they are code of the
  library and no construct; history in a retired row or a "Rejected"
  clause and the backend's LLVM pointer type are no such construct either.
- `compiler/check.sh` passes, with no ignored test and no entry in a `LATER`
  list.
- `lus check --root std=std --root examples=examples std examples` reports
  nothing, the kernel included. Under a second in release moved to the next
  round (owner, 2026-10-21): the language comes first, in code of good
  structure and quality, and speed after. `left.md`, "Moved (speed)", lists
  what was measured.
- Every program of `examples/` and `compiler/tests/build/` builds and prints
  its `.expected`, with and without attributes. The differential test and
  the mutants pass: no mutant that must be refused is accepted.
- The hot loop of `binary_search.lus` is at most 10 instructions on arm64
  and 12 on x86-64, measured again.
- Every `extern` that the library assumes of memory and of concurrency is a
  lemma proved in the model (step 16).
- `compiler.md` says what the code is, and this folder is deleted.

## Where it stands

Measured on the tree of this file, in the old language.

- `cargo test --workspace`: 4560 pass, 6 fail, 109 are ignored. The six are
  in `lus_core/tests/contents.rs`, `lus_elab/tests/elab_cells.rs` (two) and
  `lus_kernel/tests/contents.rs` (three). All six test twins. 91 of the
  ignored wait for lends, 68 of them in the backend.
- Skip lists hide more than the ignores: `lus_cli/tests/build.rs` skips all
  32 cases of `tests/build`, `library.rs` all 9 files of the library,
  `check_fail.rs` 22 cases, `elab_fail.rs` 8, `holes.rs` 1, `parity.rs` 1.
  No test builds a program from source today.
- `lus check` on the library: 12 errors in 0.5 s, in `vec.lus`, `chain.lus`
  and `binary_search.lus`. The kernel does not run.
- Fixtures that use what goes: 32 of 32 in `tests/build`, 16 in
  `tests/check`, 4 in `tests/elab`, 8 in `tests/holes`, 26 in
  `tests/syntax`, 1 in `tests/parity`, and 7 of the 9 library files.
- LLVM 22 has `ptrtoaddr` and LLVM 23 has the byte type, `bN`, by their
  references; there a `load` at an integer type of the bytes of an address
  strips its provenance and exposes nothing.
- The clang of this machine has no `ptrtoaddr` and no byte type. It takes
  the address of a dead slot through `musttail` and `ret`, and keeps a
  branch written in assembly after a relaxed load, at `-O0` and `-O2` on
  arm64.
- Step 3 is in. The kernel checks the forms of memory by their rules,
  written from `lang.md` and the lemmas of the model, with 48 refusals and
  three mutants; a second reader found three unsound acceptances in it,
  fixed with a test each. It reads a goal about parts and about `size` on its own;
  on 2,000 random goals its problem is the core's, and every certificate
  found is accepted. The two checkers were run on the same forms
  (`lus_kernel/tests/agree_forms.rs`): they agree on 24 programs and
  differ on four, each kept as a test that is not run, each with `lang.md`
  on the kernel's side: the core writes `tracked` on the fields of what a
  cell and a cut give, where the mark changes nothing; the core's `type_of`
  does not check the proof of `Full` given to a read, nor the erased fields
  of the content of a mend. The gate has one test of time,
  `a_loop_of_a_hundred_thousand_turns..` in `lus_core/tests/strict.rs`,
  that fails when the machine is loaded and passes alone. The
  backend lowers the forms of memory and has the rows of the new library
  (a `Ref` is one word, the cell of a local a slot, the address of a slot
  is returned, stored and passed to a tail call, built by clang at `-O0`
  and `-O2`); a goal about parts is read as a problem of the rational sort,
  with 5,000 random goals checked. The backend takes `main = function (host: Host) -> (host)`
  where the new library is set, lets the address of an `alloca` go where
  any address goes, and emits read-only static data for every value form,
  each built by clang at `-O0` and `-O2`. `.ref` of a constant has no form
  in the core yet, so no body reaches that data.
- The forms of memory are in the core (step 3, its first half): the cell
  of a local with its frame mark, the address of a field, the cut and the
  mend with the shell, `Splits`, `Full`, the string literal, a `Part`
  literal. One term, `Term::Form`, holds them. The kernel and the backend
  refuse them with one arm each until their own halves are written. `Part`
  is not wired to 3.1 yet: "part 1" and "the same part" are by conversion.
- Step 2 is in: the fourth class, the three kinds of function and "an
  action is not a term" in the parser, the elaborator, the core, the kernel
  and the backend. A token is found by its type at a call
  (`lus_elab/src/tokens.rs`): the token set, a statement that keeps what
  its call gives, a result found at each exit, opening and building. Where
  "the same address" will be decided is one function,
  `tokens::same_argument`, and `Ctx::ask` decides a goal where the
  statement stands. Tokens go through `match`, `else` and `loop`
  (`lus_elab/src/meets.rs`): every branch leaves what the first leaves, a
  loop captures what it leaves as found, LUS4023. Not built: cuts and
  mends, parts, the facts, a read through a `Frozen`. The elaborator has the surface of memory
  (`lus_elab/src/memory.rs`): the names of `std.memory`, the literals of a
  `Part`, `.ref` and `.deref`, a local with an address as the cell of a
  local, reads and writes as calls, reading is knowing, forgetting, a
  string literal, and the search by address through `Ctx::ask`, with
  LUS4008. Where cuts, mends, parts, the facts and a `Frozen` plug in is
  five functions at the end of `memory.rs` that answer LUS9001. `lus check`
  on the library of `lib/` reaches every file and reports 19 errors: eight
  for a type with parameters left out (`Ref(Vec(T = T))`), four because
  the class of `A.State` is not known, two LUS6001 on `at_cell` and
  `at_offset`, which the new language has no rule for, two for a cut by
  field and a `Frozen`, two in `binary_search` (`Full` at an index, the
  content of a local array), one loop that captures the `Host`.
- The model builds: `opam exec --switch=luminus-model -- make -C model -j`.
  The switch has Rocq 9.2.0 and the development versions of std++, Iris and
  gpfsl that name each other, since gpfsl has no release. iRC11 and what
  Compass adds to the logic are in gpfsl. The case studies of Compass are
  the folder `gpfsl-examples` of its repository; it is not installed, and
  it builds on the switch. Iris has later credits. It has no invariant
  without a later, and its `counterexamples.v` proves the later is needed
  for an invariant over any proposition: the invariants by level of D68 and
  D71 are built in the model, not taken from Iris.
- The memory of the model stands on the language and the logic of gpfsl,
  unchanged, so nothing is proved twice when the weak orders come. Every
  extern of memory of `memory.lus` has its lemma with the premises of the
  extern and no other, and so have the cell of a local, the address of a
  field and the cut and mend of a record with its shell: 76 statements with
  no axiom, in about 2 minutes. `soundness` in `adequacy.v` says a program
  proved with them, from an empty memory, never has a stuck thread: no use
  after free, no double free, no race on a cell that is not atomic. The
  first pass refuted three externs as first written, and the second showed
  that a mend below part 1 has to compare the fields; D20, D21, D25 and D26
  hold the corrections. What the ground lacks, each to be added to the
  machine with its base rules proved again: a number for an address, bytes,
  widths and padding, a prophecy variable, `fetch_add` and a
  compare-and-exchange that gives the old value. A read of an empty cell is
  no stuck state of this machine; the logic excludes it.
- Invariants by level are proved over the machine of weak memory, with no
  later and no axiom, in `model/theories/invariants/` and `threads/`:
  `.Atomic` and `.Local`, `fork`, the mutex with a compare-and-exchange at
  `.Acquire` and a store at `.Release`, `spawn` and `join` as programs, and
  `soundness_invariants`, one theorem for memory, invariants and threads.
  What it asks of the language is in the next entry.
- The atomics are proved, in `model/theories/atomics/`: every extern of
  `atomic.lus`, `invariant.lus` and `threads.lus` as the section "Atomics"
  of `model/README.md` states it in the language, with the mutex, `Arc`
  and a counter written against them; 202 statements with no axiom, in
  about 2.5 minutes. The orders stand as designed: `.Release` publishes,
  `.Acquire` receives, a read with neither gives a `Pending`, a fence turns
  it, `.Relaxed` moves what is objective. What changed, and is in D64 to
  D82 as the next edit of them:
  - The cell in the content of an invariant is `atomic.Cell(at, id, rule,
    value, w)`, made by `share` and given back by `unshare`, not an
    `Access`. It has one erased state only under a rule that gives each
    value a phase: `.Open` (any thread writes next, by a compare-and-
    exchange that expects it), `.Held` (the holder of the `Turn` writes
    next, by a store), `.Final`. A store with no `Turn` is refused.
  - What a state guards is `At(R(state), view(w))`; a read at `.Acquire`
    gives the `In` that takes it out.
  - "The thread has seen the cell" is a token with a part, `Seen(at, id,
    part)`. Every instruction takes a part and gives it back; the whole
    one turns the cell back into a cell that is not atomic.
  - `create` gives the name to the content; `close` and `create` of an
    `.Atomic` invariant owe `Objective(P)`, a judgment on `P`; a `Stake`
    and an `Alloc` are objective, an `Access`, a `Frozen`, an `In`, a
    `Seen` and a `Turn` are not; `unlock` asks the guard, the `Turn`.
  - The machine lacks: a compare-and-exchange that gives the value found,
    `fetch_add` as one instruction (it is proved as a loop), an access at
    `.Sequential` that reads the last write, prophecies, numbers of
    addresses, bytes and widths. Each needs the machine of gpfsl extended
    and its base rules proved again.
  - Not proved: the two cases where one state is not sound, as theorems;
    the listings of `mutex.lus` and `arc.lus` are read by no checker.
  - `lang.md` 4.2, 4.8 and 4.10 are written from it. Writing them found
    what the statements of the model lack as statements of the language,
    decided so: `Unit` is a `0 type`, so it is the branch of a content that
    holds nothing; a call of a definition that does not reduce has the
    class of the sort the definition declares; every instruction that
    names a `thread` takes the `Mask` of that thread and gives it back,
    since nothing else ties the binder to the thread that runs, and a
    `Pending` sent to another thread would be fenced there; `create` takes
    a kept part for what `fill` uses, as `trade.make` does; `Objective` and
    `Bool` are of the prelude; `compare_exchange` gives the value found and
    `Dec(Eq(found, expected))`; `fetch_add` owes that the sum fits. The
    model proves the statements before these changes: it has to state a
    thread by one name and prove them again.
  - The library of concurrency and bytes is written by hand from 4.2, 4.8
    and 4.10: `ghost.lus`, `invariant.lus`, `atomic.lus`, `threads.lus`,
    `mutex.lus`, `arc.lus`, `bytes.lus`. Every file parses and every import
    resolves; no checker has read a body yet. `lus check` on `lib/` reports
    34 errors with them, 18 before. Writing it found what the text lacks,
    decided so, each a finding for the next writer of `lang.md`:
    - `match` joins the tokens after which `0` and `1` are marks. A `match`
      where a sort is expected is checked branch by branch, and a `match`
      that does not reduce has the class its branches share.
    - A mark on a type of a class not known is read at each instance: where
      the type is of class `0` there, nothing is counted. A hole of type
      `Unit` is built.
    - A lambda captures no variable whose type is of class `0` and not
      objective (an `In`, an `Acquires`, a `Releases`). So a function value
      is objective, and `step` of `at_step` is closed. The other way,
      naming the thread in `In` and asking the `Mask` at `at_intro` and
      `at_elim`, makes every fact objective and puts a mask in every
      tracked helper; it was not taken.
    - A lambda where an erased value is expected only mentions what it
      names, of any class.
    - An implicit binder may have a default.
    - A declared function to `Empty` says that its binders never hold
      together. Only a declared value of type `Empty` is always false.
    - A `Mask` taken from the `RootMask` comes with `Above(thread, bound)`,
      and goes back with it: with no record of the bound, an invariant is
      opened twice.
    - `clone` of `arc.lus` is a compare and exchange in a loop with a
      checked add, and can fail: nothing bounds the count, so `fits` of a
      `fetch_add` has no proof. The language has both instructions; the
      library proves what it states. The count is `.Final` at 0.
    - A content chosen by a state is a `tracked type` with a fact for each
      constructor, not a `match` on a call.
  - `lang.md` has all of it since its fifth pass, and `close_checker_heap`
    gives `const Unit`: at the head of a result `const` says who runs the
    function, on a type of any class.
- Some-types, the class of `A.State`, and a loop state or a parameter of a
  function that calls itself as a cell are in the elaborator. The kernel
  has "known to be used once", the class of a call and of a `match` that do
  not reduce, a `match` checked branch by branch against a sort, and a list
  of contents for an array with its length. `lus check` on `lib/` without
  `arc.lus`, and before the integers: 19 errors, 9 of them a cut by field.
  On `arc.lus` it does not end. Found by the two, and first in the core
  lane: a binder `0 Array(T, n)` loses its `n` in the core, so `array_len`
  proves a false equation.
- The library has the integers (`machine.lus` with every operation once,
  generic in sign and width; `Int`, `mul`, `div`, `rem`, `bitwise` in the
  prelude), the numbers of addresses, `static`, `device.lus`, and seven
  examples. Decided from it: `Integer(sign, width)` is one declared former
  and the eight types are its definitions, so that a call finds its keys;
  three conversions generic in both ends, between signs too; `align(T)`,
  and `Aligned` a definition over the number of the address.
- The library has ghost state (`Own` over an `Algebra`, `Law`, `Token`), the
  count of `arc.lus` proved over it with no extern, `prophecy.lus`,
  `dlist.lus`, `Runs` for a local invariant, and four examples of threads.
  Decided from it: `valid` owes that `Valid` is objective, since an `Own`
  is; an `Own` is ended by `forget`; `.Error` of `spawn` gives the state
  with the fact that it is the one given. How a prophecy is resolved at an
  atomic instruction waits for the machine of the model.
- The backend has the atomic instructions with their orders, `spawn` and
  `join` over `pthread`, the numbers of addresses, `u8` and `Byte` with the
  rows of `bytes.lus`, each run both ways from core terms. On arm64 a read
  whose order does not acquire is followed by a branch on its value. The
  core gives `Thread`, the other widths and `Byte` no size yet.
- The kernel reads the new library: `lus_cli/tests/kernel_library.rs` asks
  it about every declaration the elaborator and the core accepted, 400 of
  some 700, and lists what it refuses. The gate is run with
  the library at the root. It refuses 21: 18 give a bare
  list as the content of an array. Decided from it: the content of an
  array is written `cells: 0 Array(T, n)`, and a list given for one owes
  its length, read through the list functions of the prelude and decided
  by 3.1; a call is an action by the type of its callee, whatever its head,
  a function held at `0` included; an instance of a trait is no action.
  The kernel tells a some-type by the field `self`, and the driver tells
  it which name that is.
- The machine of the model is a copy of the language and the logic of
  gpfsl, changed: a compare-and-exchange that gives the value found, an
  update in place (`fetch_add` is one instruction), prophecies, accesses at
  `.Sequential`, and a number for an address with `expose`, `from_exposed`
  and `==`. ORC11 itself is still the installed one. Bytes are not in it
  yet. Built from clean: 262 statements closed under the global context,
  no axiom, in under four minutes. Found by it: `fetch_add` needs a rule with no `.Held` value; the
  `.Sequential` of the model is stronger than `stlr` and `ldar` give on
  Arm in one case, so until the model states the `seq_cst` of RC11 the
  backend owes a full barrier after a `.Sequential` store on arm64, and
  the barrier goes when the weaker statement is proved; that the
  instructions of prophecies and of `from_exposed` are erased is not
  proved. A prophecy is resolved beside the atomic instruction, with the
  invariant open.
- `lang.md` and `rationale.md` have their sixth pass, from the library:
  the integers as one former, `Int`, the three conversions, ghost state by
  its signatures, `Runs`, the content of an array as an erased array with
  how its length is read, `Aligned` as an equation of numbers, a some-type
  told by `self`, rule 6 of 1.3 by the type of the callee. Decided after
  it and not in the text yet: no class is objective by itself, and no type
  variable is decided, so generic code takes `Objective(T)`; a literal owes
  that it is in the range of its type, a goal of 3.1; an `Int` unknown
  carries no bound; `size` and `align` at a closed type are numbers in
  both checkers.
- `Objective` and `depth` are judgments of the core, and a hole of each is
  decided, with LUS3007 and LUS3006. The kernel has the length of a list
  given for an array, read through the list functions with each equation
  taken from the lemma the prelude proves; a mark read at each instance; a
  `match` after a binding checked branch by branch; a cut and the address
  of a field typed from their parts. It refuses 17 declarations of the
  library, 15 of them until the elaborator keeps `Array(T, n)` on a binder.
  LUS4027 is dropped: `Runs` says it with a type.
- The backend has every width and both signs, each operation of
  `machine.lus` and the three conversions run both ways against Rust's
  integers; every width crosses to C by the rules of arm64 and x86-64,
  compared with clang's declarations; `Unaligned(T)` with loads and stores
  at alignment 1. The core still has one literal and gives those types no
  size, so no source program reaches them.
- An erased `Array(T, n)` keeps its type in the core and a list given for
  it owes its length, in both checkers: the false equation is refused. A
  call is an action by the type of its callee; an instance of a trait is
  none; a some-type is told by `self` in the core, the elaborator and the
  kernel; LUS4024 is in the core; the kernel checks the evidence of
  `Objective` and of `depth`, and found the core's `depth` wrong on a
  `type` that holds itself. The kernel refuses 3 declarations of the
  library. The model has 343 closed statements: a `Mask` holds the thread
  that runs, and the integers of every width. The moves of the elaborator
  for records, parts and arrays are written on a lane that is being
  brought onto the tree.
- The moves of memory are in the elaborator and on the tree: a record in a
  cell cut by field and mended, an access split and joined by part, a read
  and a write at an index, an array spread and gathered, the cut around one
  cell. `binary_search.lus` checks but for its `Frozen`. LUS4024 is in both
  checkers, and the kernel's reading found three holes in the core's. The
  model proves the moves of `invariant.lus`, and that one `Mask` is not
  enough for an invariant any thread opens: the rule of LUS4024 is what
  stands for the mask a step lends, and the library keeps one token.
- Since the order changed: the library is `std/` and `examples/` at the
  root, and the old language is gone from every crate (the passes of
  lends and of contents, the terms of lends, places and twins: 18,900
  lines of the core alone). The model stands at 371 closed statements and
  waits. **Slice 1 is closed: `hello.lus` and `binary_search.lus` build
  from source with `lus build` and run**, through the checker, the
  kernel, the lowering and `clang`; at `-O2` the loop of the search is
  nine instructions a turn, one load, no call and no check. An operator
  is a call of `machine.lus` at the type of its operands; 3.1 decides
  `Int`, the bound of `nat` at every width and `mul`, `div`, `rem` by a
  literal, in the checker and in the kernel, and says how each is read;
  two `decided` terms are compared by their goals; the kernel computes
  integers on literals, reads every declaration from the signature and
  has the leave rule of `main`. Rule 6 of 1.3 holds for a value of class
  `1` as for a token: the flag that kept it off is gone.
  **Slices 2, 3 and 4 are closed.** Twelve programs build from source
  and run: `hello`, `binary_search`, `exposed`, `files`, `counter`,
  `widths`, `heap`, `tagged`, `words`, `halves`, `flag` and
  `mutex_counter`. Every file of `std/` but `arc.lus` and `dlist.lus`
  passes the checker and the kernel whole, and the kernel refuses nothing
  the checker accepts in the library. A cell of static memory is a data
  symbol, and `bump` is a load, an add and a store at a fixed address. A
  function whose result is a type is erased whatever its binders are. The
  checker states `placed`, `bounded` and `below_frozen` of the accesses
  in scope; `size` and `align` of a closed type are numbers in 3.1;
  `Valid` (3.5) is decided by the checker and read by the kernel, but for
  a `type` with a tag; an `Alloc`, a `Stake` and a `Seen` are split and
  joined by part as an access is; the kernel counts uses in a branch with
  what the branch says of the scrutinee. **Slice 5 is closed**:
  `ghost.lus`, `dlist.lus` (checked in about a second), `arc.lus` and
  `arc_shared.lus` pass the checker and the kernel, and `arc_shared`
  runs its four threads and exits with 28. **No file of `std/` or
  `examples/` reports anything, and the kernel refuses nothing.** Sixteen
  cases build and run (`compiler/tests/build/`). `Valid` reads a `type`
  with a tag and the one-word shape; `size` and `align` of every closed
  type are numbers to the checker, from one layout walk, and compute
  in conversion. **Slice 6 is closed, and with it every slice.** What it
  built: `table.lus` builds and runs (a function with a `const` result
  runs in the checker and again in the kernel, each with cells of its
  own; `.ref` of a top-level constant, and the address of a field or an
  element inside a top-level address, are value forms, and such an
  address may be stored in static data); the backend writes `noalias`,
  `readonly` and `dereferenceable` from a walk of the core
  (`lus_core/src/check/alias.rs`), and the loop of `binary_search.lus`
  is still nine instructions a turn; a `Device` is in scope in `main`,
  splits by part, is cut by field, and its accesses are volatile loads
  and stores that `-O2` keeps; a prophecy is made, resolved and ended in
  a program that runs (`prophecy.resolve` has the form of Iris, and
  `prophecy.end` is new); a sequential cell is a token of its own,
  `SeqCell`, whose instructions take no order, and `.Sequential(cells)`
  has a rule (LUS4029); `Unaligned` with `pack` and `unpack`,
  `copy_bytes`, `freeze_bytes` and a union of bytes run in programs.
  Twenty-six cases build and run.
  **Two holes of soundness were found by the model and closed**:
  `fetch_add` and `fetch_sub` on a cell whose rule has a `.Held` value
  (they now ask `never_held`), and a `Ref` that address arithmetic could
  wrap to null (a `Ref(T)` now says its number plus `size(T)` is below
  `2^64`; `with_address` owes `fits`, `index` owes a strict bound).
  The model builds whole, with no axiom: of 163 assumed externs, 130
  have a lemma of the extern's statement, 11 a weaker one, 22 none (the
  17 of `bytes.lus`, 2 of `device.lus`, `puts`, `exit`, `free_libc`),
  before the new externs of `SeqCell`, `pack` and `unpack`; its memory
  is designed in bytes and the first step is in.
  The term of a decided hole holds only the hypotheses its evidence
  names and the locals they mention: three hundred holes in one function
  pass the kernel in under a second, and `vec.lus` checks in about four.
  **The search has started**: 281 named entries that the checker already
  found were deleted from the library. In work: the checker's work made
  linear in the length of a function (an index of tokens, the scope read
  incrementally); three rules that lighten programs (a proposition left
  out is answered by a hypothesis in scope; constructors are injective
  and disjoint in 3.2; a request compares every fixed argument by 3.2);
  the checker and the kernel made to compare how they read a decided
  problem (a `convert` of a literal is read differently by the two
  today, stepped around in `copy_padding`).
- The core and the elaborator have what the fifth pass of `lang.md` wrote:
  a mark before `match`, the class of a call and of a `match` that do not
  reduce, a `match` checked branch by branch, a mark read at each instance,
  a binder of type `Unit` built, a default on an implicit binder, LUS4028,
  a declared value of type `Empty` refused. No `LUS2019` is left on the
  library. The judgment `Objective` is in the core as a function over
  types; a hole of it is not decided yet. Decided from it: only a type of
  class `*` is objective by its class, since a `1 type` may hold a token.

## Decided, not written yet

Each entry becomes a rule of `lang.md` and an entry of `rationale.md` in
step 0 of the plan. The section it goes to is in brackets.

### Classes

- **D1. Four classes, one word each** [1.1]. `*` is in the program and
  copied. `1` is in the program and used once. `tracked` is not in the
  program and used once. `0` is not in the program and not counted. A class
  is two answers: in the program or not, once or not.
- **D2. The class of a type** [1.3]. A declared type writes it. A declared
  `1 Type` or `* Type` has to be in the backend's table (LUS6009); a
  `tracked Type` and a `0 Type` never are. An opaque C type is a `0 Type`,
  held behind `Ref`. A `type` or a tuple is used once when a field is. It is
  in the program when a field is, or when it is used once and needs a tag:
  more than one constructor whose results unify (3.3). So
  `Option(Access(..))` is `1` and has a tag, as `Option(Heap)` has today,
  and held `tracked` it has none (D6). What is not known counts as `1`.
- **D3. A mark before `type`** [2.4] states the class. `0 type` is
  specification data. `tracked type` is a token a module makes: no tag, no
  bytes. `1 type` and `* type` are as today. `* type` over a field used once
  stays LUS2018.
- **D4. A mark on `Type`** [1.3] selects types. `* Type` is class `*`.
  `1 Type` is `1` or `*`. `tracked Type` is `tracked` or `0`. `0 Type` is
  `0`. `Type` is every type. `P: tracked Type` says what a `NoSize(P)`
  hypothesis said.
- **D5. A mark on a binder** [1.2]. `0 T` only mentions the value. `tracked
  T` owns it out of the program: on a type of class `1`, on a `0 type` whose
  fields may be used once, on a type not known. `1 T` uses a `*` once. A
  mark that changes nothing is LUS2018: `tracked u64` says "write `0 u64`".
  In a `tracked type` and a `tracked function`, `0` on a binder of a type of
  class `*` is allowed: the binder is held at `0` either way, and the mark
  makes it found by unification where it would be named.
- **D6. Taking a value apart** [2.4]. A field of class `c`, in a value held
  at `m`, is held at this class:

  | `m` | `*` | `1` | `tracked` | `0` |
  |---|---|---|---|---|
  | `1` or `*` | `*` | `1` | `tracked` | `0` |
  | `tracked` | `0` | `tracked` | `tracked` | `0` |
  | `0` | `0` | `0` | `0` | `0` |

  A `0 type` only sets the class a binder has when nothing is written. Held
  `tracked`, its fields follow the table: `nodes: tracked List(Entry)`.
- **D7. Three kinds of function** [1.2, 2.5]. A function is erased when it
  is written `0 function`, or when its result is of class `0` or is a type
  and no binder is declared of a type known to be used once: of class `1`
  or `tracked` whatever its variables stand for, as `(a: T, access:
  Access(..))` is, with a field that is a token. A binder of a class not
  known, `a: T` with `T: Type`, does not make it run:
  `sym` is erased. `0 function` on a function its result erases already is
  LUS2018. It is tracked when it
  is written `tracked function`. Otherwise it runs. An erased function
  counts nothing, and a binder of a `1` or `tracked` type in a `0 function`
  is written `0` (LUS2018). A tracked function emits no code, counts its
  tokens, admits any `match`, and ends. Its binders are held as row
  `tracked` of D6, with no mark. A function type is of class `0` when the
  function is erased or tracked, and `*` when it runs. A lambda for a
  tracked function type lists the binders a call would write, `function ()
  { .. }` when all are found, and what it mentions from outside is erased
  there.
- **D8. An action is not a term** [1.3, new rule 6]. A definition is an
  action when it runs or is tracked and has a binder or a result declared of
  a type known to be used once (D7); or when its body calls an action or binds a local
  with an address (D17). The checker works it out, as it works out what may
  not end. A call is a term only when its callee is no action and every
  argument that holds a code address is closed and holds no action. Any
  other call stands in code only: never in a type, in a binding written
  `0` or in an erased function (LUS4021). The class of what it gives does
  not matter: `pinned = memory.freeze(at = table);` is a call in code whose
  result is a fact. It never reduces, and its results are new
  values that only its result type speaks of. So a call through a function
  value not known is bound this way, and a function that makes one still
  reduces when it is given a known function. A result of a class not known
  makes no action: `absurd` and `cast` stand in a type. A function held at
  `0` is closed, so a call through it is a term: `Eq(f(a), f(b))` in the
  type of `cong`. A tracked function calls no action that runs (LUS4021). A
  call that is no term is never a closed computation: it is not written
  `const`, and LUS2028 does not ask it to be. An `extern` that runs and takes
  or gives nothing used once is a function of its arguments: an effect takes
  a token.
- **D9. Counting** [1.1]. A position runs, is tracked, or is erased. A use
  in an erased position counts 0. A use in a position that runs or is
  tracked counts 1. A `1` or `tracked` variable reaches exactly 1.

### Calls

- **D10. Who is written at a call** [2.3]. A call of a function that runs or
  is tracked, a constructor of a type that is not `0`, a tuple of such a
  type and a `loop` name their binders declared `1` or `*`. A `tracked`
  binder is found by the search (D28) or written `name = e`. A `0` binder is
  found by unification or written `name = e`, as today. An erased function
  and a type former are positional, as today. A pattern follows the same
  rule: a `tracked` field left out goes into scope with no name. `as`
  stands in any pattern, a plain binding included. A tuple
  pattern of one bare entry binds the field of that name and leaves the
  others out: `(got) = f(..)` on a result `(got: T, ...)`, and `(max) =
  std.ord;` on a module. As a value, `(name)` is the tuple whose field `name` is
  the variable `name`, where a tuple with that field is expected: `(element)`
  as the value of a body. Any other `(e)` is still the error that says to
  write `{ e }`.
- **D11. A statement keeps what its call gives** [2.7]. A call used as a
  statement, or bound with a pattern that leaves fields out, puts each
  `tracked` field of its result in scope with no name, and each fact too:
  a goal form of 3.1 as a hypothesis, and a fact the search reads
  (`Frozen`, `Invariant`, `Permanent`, `Exposed`) as a candidate.
- **D12. A call that is no term is bound in front of its statement** [2.7,
  2.12], left to right, as an operator is. So an action may be an argument
  or the scrutinee of a `match`.
- **D13. A result names what comes back** [2.5, 2.13]. After `->` a
  parenthesized list is a tuple type whatever its first entry. A bare
  parameter name in it is a field of that name with the parameter's type:
  `-> (got: T, read)`. Nothing else gives a token back.
- **D14. `_` in a signature** [2.3]. In the type of a parameter, `_` in the
  place of an argument of class `0` is a binder with no name, new at each
  occurrence. In the tuple type of a result it is a field with no name; a
  result that is no tuple writes none.

### Memory

- **D15. `Ref(T)`** [2.10] is a declared former of class `*`, one word,
  never null. `Option(Ref(T))` is one word. A `Ref` gives no right. Two
  `Ref` of two allocations are never equal, whatever their numbers.
- **D16. Paths** [2.10]. `.ref` is a step that gives the address of a place:
  a variable, a field, an element, a `.deref`. `.deref` is the cell an
  address points to. A field or an index step goes through a `Ref` at any
  depth, and a step through a `Ref` held in memory is a read of it.
  `x[i].ref` owes `Le(nat(i), n)`. `slice` gives the address of a range.
  There is no `+` on a `Ref`.
- **D17. A local with an address** [2.10, 5]. A local whose `.ref` is taken,
  or whose type holds an `Array` not behind a `Ref`, lives in the frame from
  its binding. Its `Access`, whole, is in scope from there with no name. A
  read by name reads through it and `mut x = e` writes through it. At the
  `}` of its scope the access is whole and in scope, and the content is
  `.Uninit` or of class `*` (LUS4019, LUS4006). Any other local is a value,
  and `mut x = e` on it is a rebinding, as today. `x.ref` has the type `Ref`
  of the type of `x` with its erased value parameters left out (D36). A
  `Ref` that outlives its cell is a word nobody can use.
- **D18. `Access(at, content, part)`** [2.10, 4.6] is a `tracked Type`. A
  read needs one at that address with any part, and a full content. A write
  needs part 1, and a content that is `.Uninit` or of class `*`. A read of
  class `1` moves out, needs part 1, and leaves `.Uninit`. A content of
  class `*` is forgotten where `.Uninit` is asked, as today, cell by cell:
  a request for `[.Uninit; n]` of an array whose cells are full of a class
  `*` forgets them.
- **D19. Reading is knowing** [2.10]. The value a read binds is the content
  read, by conversion: the checker takes the equation the read gives apart
  where it binds it. Unification goes under `contents`, which is injective:
  `contents(x)` against `contents(y)` gives `x` as `y`, and against a list
  whose cells are all `.Init` gives `x` as the list of their values. So
  `items` is found from an `Access(values, items)`.
- **D20. A record in a cell is its fields in cells** [2.10]. An access to a
  record whose constructor is visible is cut into one access for each field
  in the program, at the same part, and mended from them. A `tracked` field
  comes out as itself when the part is 1. Below 1 it comes out only when it
  is an `Access`, an `Alloc`, a `Stake` or a `Device`, the four tokens that
  have a part, at its part scaled by the part of the cell; a content that holds any other token is not cut below 1
  (LUS4019: "the content holds a `Prophecy`"). The cut gives one token more, the `Shell(at,
  content, part)` of the record: what is left of the access when its fields
  are taken, which is its erased fields and its padding. A `tracked` field
  comes out at the cut, not when it is asked. Mending takes the shell and
  the fields. Where each field holds what the content of the shell has, it
  gives back the content of the shell, at any part: no rule of conversion
  would make a constructor applied to the fields of `held` equal to `held`.
  A field in the program is compared by its content, and a `tracked` field
  is a request at the type the content of the shell gives it, by conversion
  and then by 3.2. Otherwise the mend needs part 1 and is a use of the
  whole: the constructor applied to the fields as they are, with its erased
  fields found or decided. Where the content asked is known, it says which
  of the two is tried; where it is not, the first is tried first. The cell of
  a field whose type mentions other fields, as `buf: Ref(Array(T,
  nat(cap)))` mentions `cap`, has the type of the field with those left
  out, a some-type (D36): it takes a value of the field's type at any value
  of the others, and the mend checks the fields against each other. A
  field mentions another field, or a parameter left out, when that one
  occurs in its type after evaluation with definitions kept folded,
  directly or through one it mentions. The cut of a cell of a some-type
  goes through to the fields of its value: the parameters left out are
  erased and are no cell. A field may be written while the others stand:
  the whole is checked where it is asked, and LUS4007 is retired. An
  `.Uninit` record is cut into `.Uninit` fields and mended from them.
- **D21. An array in a cell** [2.10]. The content of an `Array(T, n)` is
  `.Init` of its list of contents, or `.Uninit`; the checker goes from one
  to the other, with the whole access only: two parts never spell one
  content two ways. A read or a write at an index leaves `update` in the
  content, as today. An access to an array is cut at an index into two
  ranges, and one cell of it is taken as a cell. The content of a piece is
  spelled one way, whatever cuts made it: the range of `count` cells from
  `from` holds `take(count, drop(from, cells))`, the front `take(k, cells)`,
  the back `drop(k, cells)`, and one cell `content_at(cells, i)`. Mended,
  the pieces as they were cut give `cells`; with one cell changed,
  `update(cells, i, c)`; with a range changed to `r`, `append(take(from,
  cells), append(r, drop(add(from, count), cells)))`. The lemmas that say
  so are proved in the prelude, and the checker calls them.
- **D22. `Alloc(at, by, part)`** [4.2] is the right to free, a `tracked
  Type`. It has a part, as an access has, so a value that holds one is cut
  below 1 (D20); `Alloc(at)` is part 1, and only part 1 frees. `alloc`
  gives an address, its access `.Uninit` and its `Alloc`. `free` takes the
  three back. `memory.leak` takes an `Alloc` and gives nothing.
  `alloca` is a local with an address whose length runs: its access dies at
  the `}` of its block, and LUS4014 stays.

### Parts and facts

- **D23. `Part`** [2.10, 3.1] is a declared `0 Type`: the positive
  rationals. Where a `Part` is expected, `1` and `m/n` are literals.
  `m/n` there is one literal and no operator, so it stands in a type.
  `part_sum(p, q)`, `part_half(p)` and `part_of(outer, inner)`, their
  product, are its functions, and `PartLe`, `PartLt` its orders.
  `Access(at, c)` has part 1; `part = _` is any part.
- **D24. 3.1 decides parts** [3.1]. A second sort beside `Nat`: linear
  arithmetic over the rationals. A product of two parts that are not
  literals is one unknown. The procedure is complete there, with a proof or
  a counterexample. The certificate has no rounding step in this sort.
- **D25. What a request takes** [4.6]. A fixed part, `1`, `1/2` or a `q` the
  signature binds, takes exactly that and leaves the rest. `_` takes all
  that is held. Two requests of any part of one access in one call take a
  half each. Parts of one address in scope are joined when more is asked. An access is
  split by part only when every token its content holds has a part:
  `Splits(T)`, a judgment on the type as `NoSize` is. An `Access` to a cell
  of `U` splits when `U` does. So an access below part 1 never holds a
  `Prophecy`, at any depth.
- **D26. Five facts the checker knows of the tokens the code holds** [4.6].
  It states each itself, by a call it writes of the `tracked function`
  extern of `memory.lus` that assumes it, where a token comes into scope
  beside the others. Never from a `0` binder. The first four are of a cell
  that is not empty, `Lt(0, size(T))`: an access to no cell holds at any
  part, at any address, with any content. `size(T)` is a closed number for
  a closed type, and 3.1 knows that `size(Array(T, n))` is above zero
  exactly when `n` and `size(T)` are.
  1. The part of an access held is at most 1.
  2. Two accesses whose parts sum above 1, on ranges that are not empty, are
     on ranges apart. So two accesses of part 1 are at two addresses.
  3. Two parts of one address hold the same content.
  4. Where a `Frozen` of a cell holds, every part held of it is below 1.
  5. The address of an access is aligned, not null and inside its
     allocation.

### The search

- **D27. A token is found by its type** [4.6]. A request is the type of a
  `tracked` binder with some arguments not known yet. The candidates are the
  `tracked` values in scope, named or not; the `tracked` fields of a local
  that holds a record, at any depth, since a record is its fields; and the
  `tracked` fields of the contents of accesses in scope where D20 lets them
  out. A candidate answers
  when its known arguments are proved those of the request. Exactly one
  answers, or pieces that together cover what is asked; otherwise it is
  LUS4018 with where the token went, or LUS4020 with the candidates. The
  search never guesses and never goes back, and the order of the tokens in
  scope does not matter.
- **D28. For an `Access` the address is the input** [4.6], and content and
  part are found by unification. "The same address" is a proof by 3.2, with
  3.1 for the indices and the ranges in it. A candidate proved at the address
  answers, whatever is known of the others: a token at the address is the
  right to it. Where none is proved the same, a candidate whose address is
  not proved apart is LUS4008, with the
  counterexample: "I do not know that `p` is `q`: `p = 16`, `q = 24`".
- **D29. Where the search runs** [4.6, 5]. Where the statement stands, with
  the hypotheses in scope there: 3.1 and 3.2 are asked at that point and not
  at the end of the definition. A request that mentions an unknown waits for
  the end of its statement, and is LUS2002 if it still does. The requests of
  one call that one candidate answers are taken first, then the rest again.
- **D30. Cutting and mending are the checker's** [4.6]: by field (D20), by
  part (D25), by range and by cell (D21). A request cuts what covers it and
  mends the pieces that together cover it. A request for part 1 that finds
  less is LUS4019, with where each part went.
- **D31. Opening** [4.6, 2.9]. A token inside the content of a cell is taken
  out where it is asked, only where the constructor of that content is
  visible (LUS4022). It is put back where the whole is asked, by D20. The
  same holds of a `tracked` value in scope whose type leaves exactly one
  constructor, by its indices, as rule 5 of 1.3 counts them: its `tracked`
  fields are candidates, and where a request for such a type has no
  candidate the search builds the one constructor that fits, each field
  asked of the candidates first. A tuple is built the same way. A type
  whose indices leave several constructors is neither opened nor built: the
  program writes the `match`, or `name = .Ctor(..)`, which is a valid
  argument for a found binder. More than eight builds nested in one request
  is LUS9006.
- **D32. An address that is a `match`** [4.6]. A request whose address is
  stuck on the scrutinee of a `match` is answered under each constructor of
  the scrutinee, as 3.1 splits a `sub`, and the tokens come back as a
  `match` of the scrutinee over what each case left. More than eight
  scrutinees in one request is LUS9006.
- **D33. `Frozen(at, content)`** [4.6] is a fact, class `0`: the part that
  nobody gets back. `memory.freeze` takes any part of an access and gives
  it. A request for an access that the same call gives back as it took it is
  answered by a `Frozen` at that address when no access answers.

### Blocks, `match`, `loop`

- **D34. Branches leave the same tokens** [2.6, 2.7]. A token leaves a
  branch only at an address in scope outside it, or in the value of the
  branch. The first branch that falls through gives the tokens the others
  have to leave, each asked by the search (LUS4023). A content the branches
  leave different is the `match` of the scrutinee over them, as today. A
  content that names what only a branch has is LUS4023: "give it in the
  value of the branch".
- **D35. A loop captures a token it leaves as it found it** [2.14]. A token
  from outside that is no state has, at every `self`, the type it had at the
  entry (LUS4023: "carry it as a state"). At an exit the value of the loop
  is made first, and finds its `tracked` fields among the tokens in scope,
  the captured ones included; a captured token the value does not take has
  the type it had at the entry. Every exit takes the same ones. A token that
  changes is a state with no start value, found at the entry and at every
  `self`. A state is taken, as a parameter is: it leaves the loop only in
  the loop's value.

### Types with parameters left out

- **D36. A type former with no positional argument written** [2.3, 2.4],
  where it has some, is the type of some value of it: `Vec(T = u64)`. It is
  the tuple type of the erased parameters left out, in order, and of the
  value. A parameter with a default takes it. Only erased value parameters
  are left out. A bare former where a type is expected is the same.
- **D37. In and out** [2.3]. A value of the full type where the some-type is
  expected is packed. A path, a pattern or a constructor on a some-type goes
  through to the value. A parameter left out is reached by its name,
  `held.items`. A `type` whose parameter and field share a name is LUS2037.
- **D38. Nothing of this is in the core** [5]: a some-type is a tuple type.

### `const`, `Host`, literals

- **D39. `const T` is the type** [2.15, 2.1]. `const` before a type is the
  type of its computed values, and before any other expression it computes
  it. `const Type` is `Type`. `Const`, `Ref` and `Mut` stop being words;
  `tracked` becomes one; `ref` stays one, after a dot only; `mut` stays one,
  at the head of a write only.
- **D40. `Host` is a token** [4.2], taken and given back by name:
  `main = function (host: Host) -> (host)` (LUS6005). An effect takes it and
  gives it back, so the order of effects is in the types.
- **D41. A string literal** [2.11] is a `Ref(Str)` where a `Ref(Str)` is
  expected or nothing is, and the bytes, a `Str`, in an erased position. The
  fact `Frozen(literal, bytes)` holds of it.
- **D42. `.ref` of a constant** [2.15] is the address of its value in
  read-only static data, with its `Frozen`. Every value form is emitted, and
  LUS9004 is retired.

### Numbers and addresses

- **D43. `==` on two `Ref`** [2.12] compares the numbers and gives
  `Dec(Eq(address(a), address(b)))`, never `Eq(a, b)`.
- **D44. `address(at)`** [2.10] is the number of an address, a `u64`. It is
  a function of its argument and exposes nothing. It is `ptrtoaddr` where
  the LLVM in use has it, and `ptrtoint` where it has not, which is the same
  number and only tells LLVM more than it needs.
- **D45. `with_address(at, a)`** gives the address of the same allocation at
  another number, and owes `Not(Eq(nat(a), 0))`. It is a byte offset by the
  difference.
- **D46. `expose` and `from_exposed`.** `expose` takes any part of the
  access of the cell and gives the number and the fact `Exposed(at)`.
  `from_exposed` takes a number, an erased `at`, its `Exposed` and
  `Eq(nat(a), nat(address(at)))`, and gives `at` back. It is the only way
  from a number to an address.

### Integers

Bytes need `u8`, so the integers of `rationale.md` 2.12 enter `lang.md`.

- **D47. One type per width and sign** [2.11, 6]: `u8`, `u16`, `u32`, `u64`,
  `i8`, `i16`, `i32`, `i64`, each a declared `* Type` of the backend's
  table. No implicit conversion: `widen` is free, `narrow` takes a proof or
  is checked. `-` right before a number, where an operand starts, is part
  of the literal, for a signed type and for `Int`: `-1`. There is no unary
  minus: `0 - x` owes that it fits, as any difference does.
- **D48. `Int`** is the integers of specification in the prelude, beside
  `Nat`. `nat(x)` is the value of an unsigned word, `int(x)` of a signed
  one. 3.1 reads `Int` as it reads `Nat`, with no "at least zero", and
  `pow2(w)` as a closed number.
- **D49. Operators** [2.12] take the width of their operands, which have to
  be the same. `+`, `-`, `<`, `==` are as today. `*` owes that the product
  fits: of two variables it takes a proof or `mul_checked`. `/` and `%` by a
  literal are decided; by a variable they owe that it is not zero. `&`, `|`,
  `^`, `<<`, `>>` owe nothing but a shift below the width. Wrapping is by
  name: `add_wrap`, `sub_wrap`, `mul_wrap`. They bind as in Rust, from the
  tightest: `*` `/` `%`; `+` `-`; `<<` `>>`; `&`; `^`; `|`; `<` `==`. A
  comparison does not chain. `*` is a mark where an operand starts and the
  product after an operand.
- **D50. The externs of `machine.lus`** are generic in the width and the
  sign, which are keys, and lowered per width. One `Ord` instance for each
  type.

### Bytes, unions, casts

- **D51. `Byte`** [2.10] is a declared `* Type` of the backend's table, one
  byte, as `u8` is: a value in the program, read, written, copied and
  forgotten as any `*` value. What it is differs: a number, or one byte of
  an address. `bytes.number(n: u8)` makes one from a number, and is
  nothing at runtime; `bytes.piece(of, k)` is erased and names byte `k` of
  an address in a content; `bytes.value(b)` gives the number of any `Byte`,
  the byte of the address's number for a piece, and exposes nothing. No
  arithmetic is on a `Byte`. A byte nothing defined is the content
  `.Uninit` of its cell, as for every cell, and is not read. It is what
  `MaybeUninit<u8>` is in Rust, `std::byte` in C++ and `b8` in LLVM 23,
  less the undefined, which stays with the cell. The backend lowers it to
  `b8` where LLVM has it and to `i8` with no `noundef` where it has not,
  as Rust does.
- **D52. `to_bytes` and `from_bytes`** are erased. `to_bytes(value)` is the
  list of the `size(T)` contents of `Byte` a value is, always there, with
  `.Uninit` for padding. `from_bytes(bytes, valid)` asks `Valid(T, bytes)`,
  a goal form the checker decides by looking at `T`, as it decides `NoSize`
  (LUS3005). An integer read from the bytes of an address is its number and
  exposes nothing. No bytes are `Valid` at a `Ref` but the eight pieces of
  one address in order.
- **D53. An access to a cell is an access to its bytes** [2.10]: an access
  at `bytes_of(at)`, a `Ref(Array(Byte, size(T)))` at the same address,
  with the content `to_bytes` gives. It is an `Access` as any other, so it
  is cut by range, split by part and found by the search with no rule of
  its own. It is an access to a `T` again at `value_at(raw)` when `Valid`
  and the alignment hold. The checker goes from one to the other where
  bytes or the value are asked. Bytes that are all `.Uninit` are an access
  to the cell `.Uninit` again, with no `Valid` owed. The alignment is a
  fact, `Aligned(T, raw)`, that `placed` gives of an access and that
  `bytes_of` keeps. A `Ref(Array(u8, n))` is numbers, not bytes: it holds
  no piece of an address.
- **D54. `copy_bytes`** is `memcpy` between two `Ref(Array(Byte, n))`: it
  copies an undefined byte and a piece of an address as they are, which a
  loop of reads cannot, since it reads no `.Uninit` cell. `freeze_bytes` is
  a load, a `freeze` and a store: a byte not defined becomes some number
  that stays, a number stays, and a piece of an address becomes that byte
  of its number. What it leaves is numbers. `Unaligned(T)` is `T` at
  alignment 1.
- **D55. A union is a cell of bytes**, read with `from_bytes` and written
  with `to_bytes`. There is no union type.
- **D56. What is trusted of this** [0]: the table of layouts, the order of
  bytes, what LLVM says of `load`, `store`, `memcpy` and `freeze`, and
  IEEE-754.

### Globals and hardware

- **D57. A cell of static memory** [2.2, 4.2] is made by `memory.static`, a
  function the checker runs, at the top level only: `pub counter =
  memory.static(value = 0);`. The name is the address, a `const Ref(u64)`
  the linker resolves. A read is `counter.deref` and a write `mut
  counter.deref = e`. The access, part 1, is in scope in `main` with no
  name. So no top-level name is ever written, and a local may still take the
  name of one. A constant gives its `Frozen` everywhere instead (D42).
- **D58. No variable of a thread yet.** What a thread owns goes in the
  state it is spawned with. Nothing in the plan needs more, and a form for
  it is under discussion.
- **D59. `Device(at, part)`** [4.2] is a `tracked Type`. A declared value
  `extern UART0: Ref(u64);` is a symbol, and its `Device`, part 1, is in
  scope in `main`. `device.read` and `device.write` take any part and give
  it back; they are volatile, and a value read has no fact. A `Device` has
  no content, and is cut by field, by range and by part as an access is,
  so a block of registers is one record.
- **D60. What `main` may leave** [4.2]: the accesses of static cells, the
  `Device`s and its `RootMask`. Everything else it took or made is given
  back or consumed.

### Threads

- **D61. `Thread(R)`** [4.2] is a `1 type`: a handle that has to be joined.
  There is no detached thread.
- **D62. `spawn`** takes the state by move, tokens included, and the
  function to run on it. The result type is a family over the state, so a
  token that comes back speaks of the address that went in. It gives the
  handle, or the state back when no thread could be made. The thread has a
  `Host` and a `RootMask` of its own.
- **D63. `join`** takes the handle and gives the result. The block that
  holds the state and the result of a thread is allocated by `spawn` with
  `malloc` and freed by `join`: both are instructions of the backend's
  table, lowered per state and result, over `pthread_create` and
  `pthread_join`.

### Invariants

- **D64. The types** [4.8, new]. `Invariant(name, P, kind, level)` is a
  fact. `Kind` is `.Atomic`, `.Local(thread)` or `.Sequential(cells)`.
  `Stake(name, part)` is the right to cancel, a `tracked Type` with a part.
  `Permanent(name)` is a fact. `Mask(thread, bound)` and `Opened(name,
  kind, thread, bound)` are `tracked Type`s: an `Opened` records the mask
  its `open` took, so `close` gives that one back and no other. `P` is a
  `tracked Type` at the lowest level of 1.4: no field of it is a type. The
  model stores the content as a code, a piece of syntax with a meaning, and
  no code binds a code.
- **D65. `create`, `open`, `close`, `cancel`, `make_permanent`** are tracked
  externs. `create` takes the content and a `Mask` whose bound is above the
  level, which it gives back: the content goes into the part of the world
  that mask owns. `open` takes any part of the `Stake`, or the `Permanent`, and a
  `Mask` whose bound is above the level; it gives the content, an `Opened`
  and the `Mask` at the level. `close` takes them back, with the fact `Invariant`
  that says what the content is. `cancel` takes the whole `Stake`, the
  fact, and a `Mask` whose bound is above the level, which it gives back:
  an invariant that is open is not cancelled. It gives the content. A
  `Stake` left is a leak (LUS4001).
- **D66. An `.Atomic` invariant open** admits, until it is closed, tracked
  calls and at most one atomic instruction. The rule is checked at every
  statement while the `Opened` is held, not where it is closed (LUS4024). No
  call that runs, no loop.
- **D67. A `.Local(thread)` invariant** opens with the `Mask` of that thread
  only.
- **D68. The depth of a type** [3.6, new] is the largest bound of a `Mask`
  it reaches, through parameters, results, the binders of an erased or
  tracked function type, and the kept part of a `Trade`. The level of an
  invariant is above the depth of its content: `Lt(depth(P), level)`, a goal
  form the checker decides by looking at `P` (LUS3006).
- **D69. `Mask`, `RootMask` and `Opened` are never stored** [4.8]: no field,
  no state given to `spawn`, no content of an invariant or of a `Trade` has
  a type of the library that mentions one (LUS4025); a result gives one
  back. The `RootMask` of the first thread, `RootMask(invariant.first)`
  with `first` a declared `ThreadId`, is in scope in `main` with no name, as the access of a static cell is, and the function a thread runs
  takes its own and gives it back.
- **D70. Only `make_permanent` makes an invariant last for ever.**
- **D71. No later modality.** A content reaches only masks below its level,
  so a function kept in an invariant never opens that invariant, nor one of
  its level or above. The model proves the rules with this premise, and
  proves `False` from them without it. An invariant may hold the fact of an
  invariant of any level, its own included: the fact reaches no mask. Two
  invariants of one level are never open together, and invariants open from
  the higher level to the lower.

### Ghost state, prophecies, `Trade`

- **D72. Ghost state is an algebra** [4.9, new]. `Algebra(M)` is a record of
  the library: a join, what is valid, the core, and their laws, proved.
  `Own(algebra, name, value)` is a `tracked Type`. Four tracked externs:
  make a name from a valid value; cut and join along the join of the
  algebra; read that what is owned is valid; change `a` to `b` given that
  whatever is valid with `a` is valid with `b`.
- **D73. `Law`** is a record of the library that describes a state machine
  by its fields, its transitions and the invariant they keep, with a
  function to its algebra. `Token(name, value)` is its `Own`. A `Law` takes
  any `S` whose join has its laws under `Eq`; the kinds of field below are
  what `ghost.lus` gives, each with its laws proved. They are the field
  strategies of VerusSync, which D73 follows, built from four pieces:
  - **Three joins of one value.** Exclusive: `Variable(V)` as today, two
    holders clash. Sum: the counter as today, `add`. Idempotent: two
    holders of the same value join to it, two of different values clash.
    The idempotent one needs `eq: function (a: V, b: V) -> Dec(Eq(a, b))`,
    and gives the persistent kinds: a value set once and known for ever
    (`Agreed(V)`), and a lower bound that only grows (`AtLeast`, join
    `max`).
  - **A finite map, canonical by construction**, `Map(K, F)`, joined key by
    key with the join of `F`. A key that holds nothing is not stored, so two
    maps with the same entries are one value and the laws hold under `Eq`.
    It is a canonical binary trie (Appel and Leroy, "Efficient extensional
    binary tries", JAR 2023; the `Pmap` of std++ under Iris's `gmap`): no
    proof inside the value, so no proof irrelevance and no extensionality
    are needed, and a lookup at a closed key is as deep as the key has
    bits. Its key is a positive number in binary; a key type gives an
    injection into it, and `ghost.lus` gives the one of `Nat`, of the
    machine integers and of the number of a `Ref`.
  - From these: a map is `Map(K, Variable(V))`, a set `Map(K,
    Variable(Unit))`, a multiset `Map(K, count)` with the count stored as
    one less, so that zero is not stored, a persistent map `Map(K,
    Agreed(V))`, a persistent set `Map(K, Agreed(Unit))`.
  - **A constant is a parameter of the `Law`**, not a field. The law is in
    the type of every `Token`, so a law made by `queue_law(capacity = n)`
    gives `n` to every holder, as the `Instance` of VerusSync does. No join
    and no decision of equality is needed.

  Rejected: `S` with its own equivalence, the setoids of Iris's algebras,
  which needs an `Own` moved along an equivalence, an extern more to trust
  and to prove; a sorted list with a proof that it is sorted, which is one
  value only with proof irrelevance; a map as a function, whose laws need
  extensionality; leaving the kinds to each program, which makes every
  state machine prove a map's laws again.
- **D74. `Prophecy(name, values)`** is a `tracked Type`. `prophecy.new`
  makes one. An atomic extern whose signature takes `Prophecy(name,
  .Cons(v, rest))` and gives `Prophecy(name, rest)` resolves `v` to the
  value it reads. A prophecy is resolved with a value that runs, or with an
  erased value that reads no prophecy.
- **D75. `Trade(Give, Get, bound)`** is a declared `tracked Type` of
  `trade.lus`, with two tracked externs. `trade.make` takes a kept part of
  some `tracked Type`, whose depth is at most `bound`, and a tracked
  function from the kept part and a `Give` to a `Get`. `trade.use` takes
  the `Trade` and a `Give` and gives the `Get`. `bound` is 0 when not
  written, and the depth of a `Trade` is what `Give` and `Get` reach, and
  `bound`. The kept part is no field: a field that is a type would put a
  `Trade` one level up, out of the content of an invariant. It is used once
  and is not cut by part. `lend` of `vec.lus` gives the access of one
  element and the `Trade` that takes it back for the access of the vector.
- **D76. `AtomicUpdate`** is such a package for a specification that is
  atomic: looked at any number of times, then given up or confirmed once.

### Atomics and memory orders

- **D77. `Order`** is `.Relaxed`, `.Acquire`, `.Release`, `.AcquireRelease`,
  `.Sequential`, a key of `atomic.load`, `store`, `compare_exchange`,
  `fetch_add`, `fetch_sub` and `fence`.
- **D78. What an order moves.** `.Release` publishes accesses of cells that
  are not atomic, and `.Acquire` receives them. `.Relaxed` moves facts and
  tokens of ghost state, and neither a `Stake`, nor an access of a cell
  that is not atomic, nor a `Frozen`: a `Frozen` speaks of what its thread
  has seen. It goes to a thread through `spawn`.
- **D79. `Pending(P, thread)`.** A read with no `.Acquire` receives what was
  published as `Pending`. `fence(.Acquire)` makes every `Pending` of the
  thread its content. `fence(.Release)` lets a `.Relaxed` write after it
  publish.
- **D80. The content of an atomic invariant is objective.** What depends on
  what a thread has seen enters as `At(Q, w)`: `Q`, published by the write
  `w`.
- **D81. `.Sequential(cells)`** is an invariant over cells accessed with
  `.Sequential` only, which it knows by holding the whole access of each.
  Its ghost state is synchronized. `fence(.Sequential)` has a history with
  `Seen(cell, w)`, assumed by an `extern`.
- **D82. A `.Relaxed` load never passes a later store** [5]. On Arm, POWER
  and RISC-V the compiler puts a branch on the value loaded right after the
  load, and after the read of a `.Relaxed` read-modify-write. It is written
  in assembly, so LLVM can neither drop it nor move a store over it. On x86
  nothing is put.

### What LLVM is told

- **D83. Nothing of aliasing is read off a signature** [5]. A right follows
  the token; LLVM's `noalias` follows where a pointer came from.
- **D84. The compiler works `noalias` out from the body** [5]. A parameter
  `p` is `noalias` when the function holds an access of its cell from entry
  to exit, every use of that access in the body is at an address made from
  `p`, every callee that takes it takes it at such an address in a parameter
  that is `noalias` itself, and the access is never stored, sent or given to
  a call through a function value. With a part below 1 it is `noalias
  readonly`. A parameter whose cell it never frees, itself or through what
  it calls, is `dereferenceable`. `nonnull` is written on every `Ref`.
- **D85. Each of these is only as true as the checker**, so
  `--no-attributes` drops them, and every program is built and run both
  ways.

### What the checkers trust of memory

`lang.md` 0 lists it in the place of "the rule for a record in a cell".
Five forms are built into both checkers. Everything else is an `extern`.

- **The cell of a local.** A binder that gives an address, an access of part
  1 and a frame mark, of the built-in `tracked` type `Frame(at)`. The frame mark is used once, by the end of the cell,
  inside the binder's body, and nowhere else. The end takes the access at
  part 1 with a content that may die.
- **The address of a field.** `Ref` of a record to `Ref` of the field.
- **Cutting a record's access by field, and mending it** (D20), with the
  shell.
- **The two sorts of 3.1**, with their certificates (D24).
- **`Valid`, `depth` and `Splits`**, judgments on a type, as `NoSize` is.

```
pub extern Ref:    function (T: Type) -> * Type;
pub extern Part:   0 Type;
pub extern Access: function (T: Type, at: Ref(T), content: Content(T), part: Part = 1) -> tracked Type;
pub extern Alloc:  function (T: Type, at: Ref(T), by: Region = heap, part: Part = 1) -> tracked Type;
pub extern Frozen: function (T: Type, at: Ref(T), content: Content(T)) -> 0 Type;
pub extern Heap:   tracked Type;

read    (T: * Type, at, content, part, full: Full(content), access: Access(at, content, part))
        -> (got: T, same: Eq(.Init(got), content), access)
move_out (T: 1 Type, at, content, full, access: Access(at, content))
        -> (got: T, same: Eq(.Init(got), content), access: Access(at, .Uninit))
write   (T: 1 Type, at, access: Access(at, .Uninit), value: T) -> (access: Access(at, value))
set     (T: * Type, at, content, access: Access(at, content), value: T) -> (access: Access(at, value))
read_at, move_out_at, write_at, set_at   the same at an index `i: u64`, with `inside: Lt(nat(i), n)`
                                       and `update(cells, nat(i), ..)` in the access given back;
                                       `write_at` also takes `empty: Eq(content_at(cells, nat(i)), .Uninit)`
index   (T, n, at: Ref(Array(T, n)), i: u64, within: Le(nat(i), n)) -> (cell: Ref(T), same: Eq(cell, at_cell(at, nat(i))))
slice   (T, n, at, from: u64, count: u64, fits) -> (piece: Ref(Array(T, nat(count))), same: Eq(piece, at_offset(at, nat(from), nat(count))))
eq_ref, address, with_address, expose, from_exposed                                    D43 to D46

The checker's moves, each a `tracked function`:

forget     (T: * Type, at: Ref(T), content: Content(T), access: Access(at, content)) -> (access: Access(at, .Uninit))
forget_at  (T: * Type, n, at: Ref(Array(T, n)), cells, i: Nat, inside: Lt(i, n), access: Access(at, cells))
           -> (access: Access(at, update(cells, i, .Uninit)))
spread     (T, n, at: Ref(Array(T, n)), access: Access(at, .Uninit)) -> (access: Access(at, [.Uninit; n]))
gather     the other way
split_part (T, at, content, p: Part, q: Part, splits: Splits(T), access: Access(at, content, part_sum(p, q)))
           -> (left: Access(at, content, p), right: Access(at, content, q))
join_part  (T, at, content, p, q, left: Access(at, content, p), right: Access(at, content, q))
           -> (access: Access(at, content, part_sum(p, q)))
cut        (T, n, at: Ref(Array(T, n)), cells, part, k: Nat, within: Le(k, n), access: Access(at, cells, part))
           -> (left: Access(at_offset(at, 0, k), take(k, cells), part),
               right: Access(at_offset(at, k, sub(n, k)), drop(k, cells), part))
mend       (T, n, at, front, back, part, k, within, left: Access(at_offset(at, 0, k), front, part),
            right: Access(at_offset(at, k, sub(n, k)), back, part)) -> (access: Access(at, append(front, back), part))
as_cell    (T, at: Ref(Array(T, 1)), content: Content(T), part, access: Access(at, [content], part))
           -> (access: Access(at_cell(at, 0), content, part))
as_array   the other way
freeze     (T, at, content, part, access: Access(at, content, part)) -> Frozen(at, content)
thaw       (T, at, content, splits: Splits(T), frozen: Frozen(at, content)) -> (part: Part, access: Access(at, content, part))
leak       (T, at, by: Region, part, alloc: Alloc(at, by, part))
split_alloc, join_alloc   as split_part and join_part, over an Alloc
as_bytes, as_value                                                                     D53, step 11

The five facts, each a `tracked function` that gives its tokens back:

bounded      (T, at, content, part, sized: Lt(0, size(T)), access: Access(at, content, part)) -> (access, fact: PartLe(part, 1))
apart        (T, a: Ref(T), b: Ref(T), x, y, p, q, above: PartLt(1, part_sum(p, q)), sized: Lt(0, size(T)),
              left: Access(a, x, p), right: Access(b, y, q)) -> (left, right, fact: Not(Eq(a, b)))
agree        (T, at, x, y, p, q, sized, left: Access(at, x, p), right: Access(at, y, q)) -> (left, right, fact: Eq(x, y))
below_frozen (T, at, x, y, part, sized, access: Access(at, x, part), frozen: Frozen(at, y))
             -> (access, fact: PartLt(part, 1), same: Eq(x, y))
placed       an access, and that its address is aligned, not null and inside its allocation    step 9

Part:  part_sum(p, q), part_half(p), part_of(outer, inner): erased externs to Part;  PartLe(p, q), PartLt(p, q): 0 Type
size:  an erased extern, (T: Type) -> Nat: the size of T in bytes by the layout; closed when T is, an atom of 3.1 otherwise

The laws of addresses, erased lemmas the search states where it cuts, as it states the facts:

offset_of_offset  at_offset(at_offset(at, i, m), j, count = k) is at_offset(at, add(i, j), count = k)
cell_of_offset    at_cell(at_offset(at, i, m), j) is at_cell(at, add(i, j))
offset_whole      at_offset(at, 0, count = n) is at, for at: Ref(Array(T, n))

alloc        (T: 1 Type, state: Heap) -> (state, made: Option((at: Ref(T), access: Access(at, .Uninit), alloc: Alloc(at))))
alloc_array  (T: 1 Type, state: Heap, count: u64) -> (state, made: Option((at, access: Access(at, [.Uninit; nat(count)]), alloc)))
resize_array (T, n, state, at, cells, count, spare, access: Access(at, cells), alloc: Alloc(at))
             -> (state, made: Result((to, access, alloc), (access: Access(at, cells), alloc: Alloc(at))))
free         (T: 1 Type, state: Heap, at: Ref(T), access: Access(at, .Uninit), alloc: Alloc(at)) -> (state)
free_array   (T, n, state, at, access: Access(at, [.Uninit; n]), alloc: Alloc(at)) -> (state)
free_libc    (T, at, access: Access(at, .Uninit), alloc: Alloc(at, by = libc))
move_array   (T, n, count, same, cells, source, target, from: Access(source, cells), to: Access(target, [.Uninit; n]))
             -> (from: Access(source, [.Uninit; n]), to: Access(target, cells))

pub extern Host: tracked Type;
puts       (host: Host, text: Ref(Str), bytes, part, read: Access(text, bytes, part)) -> (host, read)
exit       (host: Host, status: u64) -> (host)
open_heap  tracked (host: Host) -> (host, heap: Heap)
close_heap tracked (host: Host, heap: Heap) -> (host)
```

`Shell(T, at, content, part)` is a `tracked Type` of `memory.lus`, made and
taken only by the cut and the mend of a record, which are built in.
`Splits(T)` is a declared `0 Type` of the prelude that the checker decides
by looking at `T`.

For two ranges of one array, `apart` is `apart_ranges`: two accesses at
`at_offset(at, i, count = m)` and `at_offset(at, j, count = k)`, with `m`
and `k` not zero and parts that sum above 1, give that the ranges do not
meet: from `Lt(j, add(i, m))` follows `Le(add(j, k), i)`. 3.1 reads it as
a guarded fact.

`count` of `at_offset` occurs in its result type, so it is implicit and
written by name (2.3). The move-out read was `take`; the name hid the list
function `take` of the prelude. `apart` is given for two cells of one type. `as_cell` and `as_array` were
`single` and `whole`: "whole" is the word for part 1.

`Full(content)` is a `0 type` of the prelude with one constructor,
`.Full(value): Self(.Init(value))`. It is a goal form: the steps of the
contents of 3.1 decide it. `at_cell` and `at_offset` are erased functions
that name an address inside an array. `Allocator(id)` keeps its five
operations, with `State: tracked Type` and these types. The externs of
threads, invariants, ghost state, prophecies, atomics, bytes and devices
have the signatures of the proposal, with `tracked` for its `1 ghost`, `0`
for its `* ghost` and the changes of D61 to D82; step 1 writes each.

### The two checkers

- **D86. The two checkers are compared where both claim an answer.** A
  rule of the compiler, for `compiler.md`, not of `lang.md`. The core's
  `type_of` infers: it trusts the declared type of a `let` and the
  branches of a `match`, which the elaborator checked when it built them.
  It is the split of Lean, whose kernel infers without checking in its
  `inferOnly` mode, and of Coq's retyping, and it is why the core can ask a
  type at every hole. So a term that no elaborator builds, typed by the
  core's `type_of` alone, is no disagreement. `lus_kernel/tests/agree.rs`
  compares types only on terms that are well formed. A term that is not is
  checked to be refused by the kernel, and, where a source form of it
  exists, by the checker from that form, a fixture of `tests/check/fail`
  or `tests/elab/fail`. The list `KNOWN` goes: any disagreement left fails
  the test. Its eight entries today are five malformed terms (a `let`
  whose value has another type, a `match` that misses a constructor, one
  out of order, one with a branch that cannot fit, a tuple branch that
  names too few) and three binders `1` on `Nat`, which the table of 1.2
  refuses. Their source forms are LUS2001, LUS2014, LUS2003, LUS2008 and
  LUS2018; branches out of order have none, since the elaborator puts
  them in order. Rejected: a `type_of` that checks, which costs at every
  hole for terms no one builds; a list of known disagreements, which is a
  `LATER` list under another name.

### Errors

- Retired: LUS4007, LUS4009, LUS4010, LUS4011, LUS4012, LUS4013, LUS4015,
  LUS4017, LUS9004. Their rows stay, marked retired. LUS4016 stays: a
  write of another layout raises it.
- New:

  | Code | Error |
  |---|---|
  | LUS2037 | a parameter and a field of a type share a name |
  | LUS2038 | `.ref` of what is no place |
  | LUS2039 | a part written with a zero |
  | LUS3005 | `Valid` fails |
  | LUS3006 | the depth of a type is not below a level |
  | LUS4018 | there is no access here |
  | LUS4019 | an access is not whole |
  | LUS4020 | several tokens answer a request |
  | LUS4021 | a call that takes or gives a value used once stands where nothing is counted |
  | LUS4022 | a value that holds tokens is opened outside its module |
  | LUS4023 | tokens differ where paths meet |
  | LUS4024 | more than one instruction while an atomic invariant is open |
  | LUS4025 | a mask or an open invariant is stored |
  | LUS6009 | a declared type in the program that the backend does not know |
  | LUS3007 | `Objective` fails |
  | LUS4026 | an order that the instruction does not admit |
  | LUS4028 | a lambda captures a fact that is not objective |

- Changed text: LUS2018 (`tracked`), LUS2019 (`tracked Type`), LUS2035,
  LUS4005, LUS4006, LUS4008 (two addresses), LUS6005, LUS9006 (the search).

### Where the documents disagree, settled

Step 0 writes each of these.

- `self` in a lambda is the innermost enclosing `function` or `loop`, as
  2.14 says. 2.5 is fixed.
- A pattern takes its form from the class of the constructor's type, as 2.3
  and 2.4 say and as `lus_elab/src/roles.rs` does. 2.6 is fixed.
- The constructors of `Option(T)` are runtime callees; the former `Option`
  is an erased callee. 2.3 is fixed.
- A function type carries marks on its binders, and two function types are
  compared with them. 2.5 is fixed.
- A local record may be invalid in the middle of a change. `rationale.md`
  2.10 is fixed.
- The arithmetic of 3.1 has no limit in the language; the compiler has a
  budget of work, and past it the hole is LUS9003. `rationale.md` 3.1 is
  fixed.
- `1` before a type of a class not known is accepted and checked at each
  instance. 1.2 says so.
- `lang.md` gains the integers `rationale.md` 2.12 describes (D47 to D50).
- The entries on writes in a loop, on how a writer is passed, on a twin and
  a `Place` in section 5 and on a lend of class `1` go with the text they
  spoke of.

## The order of the work

This section replaces the order of the steps below. The steps still say
what each part of the work is; they are no longer done in their numbers.

What was wrong with the first order: every feature was written in every
layer at once (the text, the library, the core, the kernel, the backend,
the model) before one program of the new language ran; each rule was
written four times while it still changed; the compiler carried two
languages to keep old tests green; and everything waited for the part of
the elaborator that finds tokens and writes the moves of memory by itself.

The order now:

1. **The old language goes first.** The library of `lib/` becomes `std/`
   and `examples/`. Lends, `Ptr`, twins, the old passes of lends and of
   contents, their tests and their fixtures are deleted from every crate,
   and the switch `resources_act` is on. A test of the old language is
   deleted, not ported, unless it tests something the new language keeps
   and its port is a few lines. Git is the archive. From here on the gate
   is `check.sh` with no known failure.
2. **The explicit language first.** A token is a value like another and a
   move of memory is a call of a function of `memory.lus`. Where the
   elaborator already finds a token or writes a move, it keeps doing so.
   Where it does not, the program writes the token and the call by hand,
   and no work goes into making the search find it until the slice that
   needs it is closed. The search is a layer that writes the same explicit
   term, turned on one feature at a time, after.
3. **Slices, each one from source to a program that runs.** A slice is done
   when its files pass `lus check` with the kernel, build, and print their
   `.expected` both ways. Each slice takes from each layer only what its
   programs use.
   - Slice 1: `hello.lus` and `binary_search.lus`, with `prelude`,
     `machine`, `memory`, `effects`, `ord`.
   - Slice 2: `vec.lus` and `chain.lus`, with `trade`, and the examples of
     memory: `tagged`, `exposed`, `counter`, `words`, `widths`, `files`,
     `heap`.
   - Slice 3: threads with no shared cell: `threads.lus`, `halves.lus`.
   - Slice 4: invariants and atomics at `.AcquireRelease`: `invariant`,
     `atomic`, `mutex`, `mutex_counter`, `flag`.
   - Slice 5: ghost state and `.Relaxed`: `ghost`, `arc`, `arc_shared`,
     `dlist`.
   - Slice 6: what no program above used: `prophecy`, `.Sequential`,
     `device`, `Unaligned`, the checker's memory with `table.lus` (a
     function the checker runs, and `.ref` of a constant), what LLVM is
     told.
4. **What no program of the open slice uses waits**, in the text and in the
   library, with no code.
5. **The model follows.** It proves the statements of a slice after the
   slice is closed, as the library has them then. Until then it stands as
   it is.
6. **The search, then the close.** With the slices closed, the search is
   widened where the library is most verbose, each feature against the
   explicit term it replaces; then the corpus, `compiler.md`, and this
   folder is deleted.
7. **The kernel by reflection, and the fewest externs**, before the close.
   The kernel trusts the base theory, conversion and as few primitives as
   it can: a judgment that reads a type case by case (`Valid`, `Kept`,
   `Filled`, the cells, sizes, and what more the design finds) becomes an
   ordinary definition over the layout of the type, whose proofs the
   checker builds and the kernel only checks. Every `extern` of `std/`
   becomes a definition or a lemma from fewer externs, unless it is a
   primitive of the machine. Code of the kernel that this replaces is
   deleted, not migrated. The design is `reflection.md`.
8. **Simple, then complete, then fast.** What is removed is code that is
   of no use, or that repeats what the general code already does. What
   works is not removed to be added again later. Nothing new that is
   special to a case, for time or for a limit, is written before every
   feature works. Nothing is written on code that a decided design
   replaces: what replaces it comes first, so the
   kernel by reflection (item 7) and what is left of the old language come
   before the features that stand on them. What of `lang.md` is not built
   is listed in `language-left.md`, by piece of work, with what each
   comes after. Who does a piece, and how many go at once, is not said
   there: it is worked out from the list. A decision of the language is
   made and written before the work that stands on it starts. Speed and
   the time of the check come last.

One lane at a time owns the elaborator. The kernel and the backend work
beside it only on what the open slice needs.

## Plan of action

### How the work is done

- **Add, switch, delete.** The new forms are added beside the old ones in
  every crate. The library and the fixtures switch in one step. The old
  forms are deleted after it. So the workspace builds at every commit.
- **The gate of every step.** `cargo fmt --all --check` and `cargo clippy
  --workspace --all-targets -- -D warnings` pass. `cargo test --workspace`
  fails only the six tests named in "Where it stands", until step 7 deletes
  them.
- **Four lanes.** The checker lane works on `lus_syntax`, `lus_elab`,
  `lus_core` and `lus_decide`. The kernel lane works on `lus_kernel` from
  `lang.md` and from the data definitions of `lus_core`, and reads no pass
  of `lus_core`. The backend lane works on `lus_backend` and `lus_cli`. The
  model lane proves the externs (step 16) and starts with step 1.
- **The new library is tested before it replaces the old one.** It lives in
  `std` and `examples` from step 1. The
  compiler knows a library name by its module path, so a test gives
  `--root std=std` and the new names are set.
  The rules of the old model are keyed on `Ptr` and `Place`, which the new
  library does not define, so they do not fire.
- **What waits for the switch.** Four rules would refuse the old library,
  so they are written in step 2 and turned on in step 6: a `1` or `tracked`
  binder in a `0 function` is LUS2018, and until then a `0 function` moves
  its tokens as today; LUS6009; in D8, the binder of class `1`, the local
  with an address and the call through a function value not known, so that
  until then an action is what has a `tracked` binder or result or calls
  one; `main` of the new type only; `0 function` on a function its result
  erases already is LUS2018, which `array_len` of the old `memory.lus`
  writes; a type of class `0` has no size whatever its constructors (3.3),
  which four tests of the kernel pin the other way for `Nat`. Both checkers turn them on together.
- **Two words mean two things until step 7.** `Ref` is the library name
  where `(`, `:`, `,`, `)` or `=` follows it or a dot precedes it, and the
  old word elsewhere. `Const T` and `const T` are both read. The codes that
  go keep their rows and their constants until the code that raises them is
  deleted.
- **An axiom is used after it is proved.** A step that adds an `extern` of
  memory or of concurrency waits for its lemma in the model. A lemma that
  fails changes the `extern`, in `lang.md` first.
- **A step is not done by its code.** It is done by the tests listed under
  it. A test that waits is written in the step and listed here, never
  ignored in silence.

### How it is run

- **Who does what.** One session runs the plan: it starts the agents, runs
  the gate itself, reads every diff, merges, and keeps "Where it stands"
  and `findings.md` true. `opus` agents write: documents, library, code,
  proofs. `sonnet` agents check what is mechanical: that each D has its
  rule, a count, a `grep`.
- **A task is small.** One subject, one or two items, a commit or a few:
  what an agent ends in well under an hour. A list of six items is six
  tasks, or three, given one after the other on the lane, each from what
  the one before reported. A task that has to be long, a proof that
  changes the machine of the model, is cut at each point where the tree
  builds, and reports there.
- **An agent starts another only where it pays**: a part of its task that
  depends on nothing else in it and that it can state in a few lines, a
  search or a mechanical change handed to `sonnet`, a second lemma that
  shares no file with the first. Never by default, never to review its own
  work, and never more than two at once. It says in its report what it
  handed over.
- **One agent, one part of a step.** What an agent is asked is written when
  it starts, from the tree as it is then and from what the agent before it
  reported. Nothing is written ahead. It always says what to read first,
  the D entries and the sections of `lang.md` the work implements, the
  gate, the findings to take, and what to report: what changed, what
  failed, what was left, what was found. Two things hold for every agent:
  the kernel lane reads no pass of `lus_core`, and the code and the commits
  never mention the plan.
- **Each lane of code has one worktree that stays**, under
  `.claude/worktrees/lane-NAME`, on a branch `lane/NAME` off the round's
  branch, `classes`. One agent after the other works in it, so its build is
  warm. A writer of documents or of the model gets a worktree made for it;
  such a worktree may be cut from `origin/main`, so the agent is told the
  commit it starts from and moves its branch there first. It commits there, in Conventional Commits. The session
  merges a lane when its gate passes on the merged tree. Nothing is pushed.
- **At most four writers at once**: the checker, the kernel, the backend
  and the model. Step 6 has six, one for the library and one for each
  folder of fixtures.
- **The next agent on a subject is its reviewer.** It reads what the one
  before it left before it writes, which it needs to do anyway, and says
  what it found wrong. There is no review as a run of its own. The other
  checks are the gate, the tests of the step, the kernel, which is written
  apart, and the model, which states a lemma for each `extern` and so reads
  every signature. A reader with no other task is used only for what is
  mechanical: the check at the end of step 0, and a count or a `grep` where
  a "done when" asks for one.
- **A finding is not fixed where it is found.** The agent that finds it
  fixes it only when it is small and in what the agent is changing anyway,
  or when what it is about to write would stand on the mistake. Otherwise
  it reports it, and the session lists it in `findings.md` under its file.
  The next agent that works on that file takes its findings with it. A
  finding that no later work would take is fixed at the end of its step,
  with the others of that step, by one agent. The list is empty when the
  round closes.
- **The gate is run by the session**, never taken from a report.
- **Work that does not finish is cut in two**, not asked again. A test
  that cannot pass yet is listed in "Where it stands" with what it waits
  for.
- **The owner reads `lang.md` after step 0 and the library after step 1,
  and nothing waits for it.** What the owner changes is a fix of its own.
  Each report names the choices worth the owner's eye. The session stops
  only where an entry the owner decided has to change.
- **What depends on nothing starts at once.** The model runs from step 0
  on, on two fronts: the machine with memory, and the invariants by level,
  which are the part most at risk. The second sort of 3.1 and the fourth
  class of step 2 start while step 0 ends. The integers of step 10 run
  beside steps 2 to 4 on a lane of their own, after the syntax of step 2.
  After step 7, steps 9, 12, 13 and 14 run two or three at once. The
  twelve parts of step 4 stay in order: they change the same files.
- **An agent that writes code reads the sections of `lang.md` it
  implements**, not the whole document.
- **No agent uses `git stash`.** The stash is one list for every worktree,
  so one lane pops what another pushed. Work is set aside in a commit on
  the lane's own branch.

| Step | In order | At once |
|---|---|---|
| 0 | one writer after the other, each reading first what the one before wrote: sections 0 to 2.9; 2.10 to 3; 4 to 8 with the codes; each with the same sections of `rationale.md`; then the mechanical check | 1 |
| 1 | `prelude`, `machine`, `memory`, `effects`, `ord`; then `vec`, and `chain` with the examples; the files of a later step before that step | 1, then 2 |
| 2 | the core; then the elaborator with the syntax, the kernel, the backend | 1, then 3 |
| 3 | the forms of the core and the second sort of 3.1; then the kernel, the backend | 2, then 2 |
| 4 | the twelve parts, one agent each, on one lane; parts 2, 11 and 12 on a second | 2 |
| 5 | the kernel on the library | 1 |
| 6 | the library; the fixtures by folder | 6 |
| 7 | the elaborator, the kernel, the backend stop using the old forms; then the core deletes them | 3, then 1 |
| 8 to 15, 17 | the core part; then the kernel, the backend, the library | 1, then up to 3 |
| 16 | one lane from step 0 on: the toolchain, then memory, invariants, orders | 1 |
| 18 | the corpus; `compiler.md` | 2 |

About 70 runs of an agent, and one of fixes where a step ends with
findings nobody took. The order above is what is expected. The session
changes it where the work shows a better one, and says so in its report.

Rocq and Iris are not on this machine, and neither is `opam`. The first
run of the model lane installs them, in a switch of `opam` named
`luminus-model`, and runs beside step 0.

### Step 0. The documents

`lang.md` and `rationale.md` in place, from D1 to D85 and the settled
disagreements. The reasons and what was rejected come from `reasons.md` and
from `proposal.md`, and from nowhere else: no rejected idea is made up.
`lus_diag/src/codes.rs` in the same commit as section 8, since its test
reads the table: the twelve new codes get a constant and a row with the
same title. The ten that go keep their rows and their titles until step 7,
since a retired code has no constant and the code that raises them is still
there.

- Rewritten whole: 2.10, 4.6 (now "Tokens"), 4.2, the error table.
- New: 4.8 "Invariants", 4.9 "Ghost state", 4.10 "Atomics", 3.5 "`Valid`",
  3.6 "Depth".
- Changed: 0, 1.1 to 1.3, 2.1 (grammar, words, messages), 2.2 (the cell of
  static memory), 2.3, 2.4, 2.5, 2.6 (the lent scrutinee goes), 2.7, 2.11
  (the integers), 2.12 (the operators), 2.13, 2.14, 2.15, 3.1 (the second
  sort, `Int`, the goal form `Full`), 3.3, 3.4, 4.1, 4.3, 4.4, 4.7, 5, 6, 7.
- Leaves `lang.md`: `Ref e`, `Mut e -> U`, `ref`, `mut` as lends, `Ptr`,
  `Whole`, `split`, `join`, `whole`, `Place`, the region `static`, `ref
  const`, `match ref`, `match mut`, the rule of "alive", the trait
  `Runtime`.
- Done when: `cargo test -p lus_diag` passes; no section of `lang.md` but
  the rows of section 8 that wait mentions a word of the list above; each D
  has its rule and its entry in `rationale.md` with what was rejected.

### Step 1. The library in the new language

`std/{prelude,machine,memory,effects,ord,vec,chain}.lus` and
`examples/{hello,binary_search}.lus`, written by hand from the old
files and the signatures above. Then the files of the later steps, each
before its step: `threads`, `atomic`, `invariant`, `ghost`, `prophecy`,
`trade`, `bytes`, `device`, `dlist`, `mutex`, `arc`.

- `prelude.lus` gains `Full` and loses `Place`. `memory.lus` has `Part` and
  the externs above.
- `vec.lus` takes `vector: Ref(Vec(T = T))`, `held: 0 Vec(T = T)` and an
  access; a write is field by field and the whole is mended at the end;
  `grow` moves its items between two ranges; `lend` gives a `Trade`.
- `chain.lus`: `Holds` is a `tracked type` that holds the access and the
  `Alloc` of each node.
- No compiler reads these files yet. Their readers are the agents that
  come next: `vec` and `chain` are written by agents that read `memory.lus`
  first, the model states a lemma for each `extern`, and step 4 elaborates
  every file. What each finds wrong goes to `findings.md`. Where a file
  cannot be written as `lang.md` says, `lang.md` is what is looked at
  first, and the owner is told.
- Done when: every file is written; the table of every `extern` that runs,
  with its binders in the program in order, is in `externs.md`. The
  backend's rows are made from it.

### Step 2. The fourth class

No memory yet. Additive: the old three keep working.

- `lus_syntax`: the word `tracked`, `Mark::Tracked`, in `token.rs`,
  `ast.rs`, `parser/expr.rs` (`prefix_here`, `a_mark_goes_before`,
  `starts_an_expression`), `print.rs`. After `->`, a parenthesized list is
  a tuple type whose entries may be bare names (D13).
- `lus_core`: `Class` with four values and the join of D2 (`ids.rs`,
  `class.rs`); `SortClass::Tracked`, `Written::Tracked`, `PiClass::Tracked`
  (`term.rs`); the table of D6 and the three positions of D9 (`check/
  count.rs`, `check/usage.rs`); the three kinds of D7 (`check/erased.rs`,
  `CheckInfo.erased` with three states); a new pass and table for D8
  (`check/action.rs`), beside the table of what may not end; a `Let` whose
  value is a call that is no term has no definition in `eval.rs`, `conv.rs`
  and `check/typing.rs`, and a call is a term by the test of D8 on its
  callee and its arguments where it is evaluated; `lus_decide/src/proof.rs`
  takes no congruence under a call that is no term; the test builder
  (`testing.rs`).
- `lus_elab`: marks and sorts (`expr.rs`, `function.rs`, `inductive.rs`,
  `top.rs`), roles (`roles.rs`: a `tracked` binder is left out), D7, D11,
  D12, D13 and D14, LUS4021.
- `lus_kernel`, apart: `class.rs`, `marks.rs`, `typing.rs` (a third
  position), `size.rs`, the action table checked as the table of what may
  not end is, `eval.rs` and `conv.rs` for D8, `lib.rs`.
- `lus_backend`: `lower/erase.rs`: a `tracked` value has no presence and a
  tracked function no body.
- Tests: `lus_core/tests/{class,usage,count,erased}.rs` gain the fourth
  row; new `lus_core/tests/action.rs`; `lus_kernel/tests/marks.rs` and
  `refuse/marks.rs` gain it; new `lus_elab/tests/elab_tracked.rs` over a
  test library that declares one `tracked Type`, one `tracked function`,
  one `tracked type` and one `0 type` held `tracked`.
- Done when: those tests pass. "A token used twice", "a token dropped", "a
  token binder in a `0 function`", "`tracked u64`" and "a call of an action
  in a type" are refused with LUS4001, LUS4001, LUS2018, LUS2018 and
  LUS4021, the first two by the kernel too. `twice(succ, 1)` is `3` in a
  type, and `twice(f, 1)` with `f` a parameter is bound and does not reduce.

### Step 3. Memory in the core, the kernel and the backend

Additive. Tested on core terms built by hand, with no elaborator.

- `lus_core`: `Builtins` gains `ref_type`, `access`, `alloc`, `frozen`,
  `part` and its functions and orders, `full` (`signature.rs`). `Term` gains
  the cell of a local, the address of a field, the cut and the mend of a
  record, and the three readings of a string literal (`term.rs`, `store.rs`,
  `eval.rs`, `conv.rs`, `quote.rs`, `zonk.rs`, `print.rs`).
  `check/typing.rs` types them. `check/nosize.rs` has `Ref` in its table.
  The hole of a `Full` goal is decided by `lus_decide/src/cells.rs`, which
  does not change.
- The second sort of 3.1 (D24): `lus_core/src/arith/{translate, problem,
  certificate}.rs` take a sort for each unknown, strict facts and no
  rounding on a rational; `lus_decide/src/omega.rs` eliminates a rational
  unknown exactly; `model.rs` gives rational counterexamples. The kernel's
  `arith.rs` numbers facts the same way.
- `lus_kernel`, apart: the same forms in `typing.rs`, `eval.rs`,
  `value.rs`, `conv.rs`, `marks.rs`; `Ref` in `size.rs`.
- `lus_backend`: the cell of a local is a slot (`lower/body/memory.rs`,
  `needs_cell` keyed on the new form); the address of a field is
  `FieldAddr`; `lower/leaves.rs` and `lower/facts.rs` key `nonnull` on
  `Ref`; `lower/externs.rs` gains the rows of `externs.md`, taken when
  `Builtins.ref_type` is set; `rir/verify.rs` lets the address of a slot
  reach a `return`, a store and a `tailcall`.
- Tests: new `lus_core/tests/tokens.rs`; `lus_core/tests/{translate,
  arith}.rs` and `lus_decide/tests/omega.rs` gain 5,000 small problems over
  parts against a slow answer, as the integers have; new `lus_kernel/tests/
  refuse/tokens.rs` over the block builder salvaged from `refuse/lends.rs`;
  new `lus_backend/tests/body_tokens.rs`; a `tests/rir` program that returns
  the address of a slot and passes one through a tail call.
- The kernel refuses: a read with an access already written; a write with a
  part below 1; the end of a cell with a part below 1; a frame mark used
  anywhere but the end; a mend with a field at another part; a cut of a
  content that is no constructor; a certificate that rounds a rational.
- Done when: those tests pass on both checkers and the `rir` program builds
  and runs at `-O0` and `-O2`.

### Step 4. The elaborator

Each part has its tests in `lus_elab/tests/elab_tokens_*.rs`, over `lib/`.
Before the first part, `lus_syntax` reads the new words: the step `.ref`,
`const` before a type, a fraction where a `Part` is expected, and `Ref` as
a name by the rule above. The one fixture that writes `Ref (`,
`tests/syntax/ok/lend_and_const_prefixes.lus`, is changed in that commit.

1. **The token set** (`ctx.rs`): a token is a local with no name and a mark
   of where it came from; the set is in `Scope`, `Checkpoint` and
   `HoleSite`. It replaces `twin_of`, `stated`, `lent`.
2. **Deciding where the statement stands** (`holes.rs`, `ctx.rs`): a goal of
   3.1 or 3.2 is decided at a point of the body, with the hypotheses in
   scope there, and answers a proof, a counterexample, or "waits for this
   unknown". A hypothesis that mentions an unknown is set aside. The holes
   of the program are still decided at the end.
3. **The search at a call** (`call.rs`, in the place of `fill_twins`): D27
   to D29; LUS4018, LUS4020, LUS4008.
4. **Paths** (`places.rs`, `path.rs`, `expr.rs`): `.ref`, `.deref`, reads
   and writes as calls of `read`, `move_out`, `write`, `set` and their `_at`
   forms; D19; D17 with the cell bound at the binding and ended before the
   last expression of its block.
5. **Records** (`places.rs`, new `tokens.rs`): D20 and D31. The first cut
   of a content that is a variable takes the variable apart in an erased
   pattern binding. LUS4022.
6. **Parts** (`tokens.rs`): D25; the `Frozen` of D33 by `thaw` before and
   `freeze` after; the string literal.
7. **Ranges and cells of an array** (`tokens.rs`): D21 and D30 with `cut`,
   `mend`, `as_cell`, `as_array`, `spread`, `gather`.
8. **The five facts** (`tokens.rs`): D26, each stated once for each pair of
   addresses.
9. **`match` and `else`** (`block.rs`, `matching.rs`): every token in scope
   at the start leaves each branch in its tuple; D34. `TupleFrame`,
   `branch_tuple` and `agreed` are kept and keyed on tokens. D32 is a
   `match` on the scrutinee that the checker writes around the request.
10. **`loop`** (`loops.rs`): every token in scope at the entry is a hidden
    state given unchanged; D35; `found_at_entry` finds a `tracked` state.
11. **Some-types** (`call.rs`, `expr.rs`, `path.rs`, `matching.rs`,
    `tuple.rs`): D36 to D38, LUS2037.
12. **`const T`, `Host`** (`function.rs`, `expr.rs`, `constant.rs`,
    `lus_backend/src/lower/instance.rs`, `lus_cli/src/lowering.rs`).

- The programs that have to pass: swap two locals through their addresses;
  fill a local array through its address and read it by name; `alloc`,
  write, read, `free`; a record in a heap cell written field by field from
  `.Uninit`; two readers of one address in one call; a function that keeps
  `1/2` of an access while the caller reads with the rest; a literal to
  `puts`; a loop that reads through a captured access; a loop that writes
  with a state; branches that each write a cell, read after; two halves of
  an array given to two calls and mended; `buf[i].ref` given to a function
  that writes one cell; an access found through a fact `Eq(element,
  held.buf[index].ref)`; `longest`, whose result is an address by `match`;
  a function that returns the address of its local; a tracked function that
  takes an erased value apart; a `tracked List` of tokens; `Ref(Vec(T =
  u64))`, `held.items` and a `Vec` of `Vec`.
- The programs that have to fail: use after `free` and double `free`
  (LUS4018); an `Alloc` left at `}` (LUS4001); a write with a half, the same
  address twice at part 1, the access of a local in a result (LUS4019); two
  indices neither equal nor apart (LUS4008, with the two numbers); two
  `Heap` in scope (LUS4020); an action in a `0` binding (LUS4021); a field
  of a `Vec` asked outside `vec.lus` (LUS4022); branches that leave
  different tokens, a loop that changes a captured token (LUS4023); a `Vec`
  mended with a fact that fails (LUS3002, naming the field); a read of
  `.Uninit` (LUS4005).
- Done when: each program above is a test that passes, and `lus check
  --root std=std --root
  examples=examples` reports nothing but
  LUS7001, in under a second in release.

### Step 5. The kernel on the library

- The kernel accepts every definition of `lib/`. A refusal is fixed in the
  lane that is wrong, from `lang.md`.
- `lus_kernel/tests/mutants.rs` drops the four twin mutations and gains:
  an old token used again, a `tracked` binder made `0`, a `tracked` binder
  made `*`, a part swapped, a fact of D26 taken from a token already used.
  `tests/agree.rs` gains cases for `tracked` and for D8.
- Done when: the check of step 4 reports nothing, and every new mutant is
  refused.

### Step 6. The switch

One commit series, in this order.

1. `std` and `examples` replace `std/` and `examples/`.
2. The fixtures: `tests/build` (32, all take `host: Host`), `tests/check`
   (16), `tests/elab` (4), `tests/holes` (8), `tests/syntax` (26),
   `tests/parity` (1). A fixture of a retired error is deleted; the programs
   of step 4 become fixtures of `tests/check` and `tests/build`.
3. The inline sources of `lus_cli/tests/{check,cli}.rs`,
   `lus_backend/tests/{instance,differential}.rs` and `lus_elab/tests`.
4. `LUS_BLESS=1 cargo test` for the snapshots of `tests/corpus`,
   `tests/elab/dump`, `tests/elab/ladder` and `tests/build/*.rir`, each read
   after it is made.
5. The `LATER` lists of `lus_cli/tests` emptied of what waited for lends.
6. The four rules that waited are turned on, in both checkers, with a
   failing fixture for each.

- Done when: `lus check` on `std` and `examples` reports nothing; every
  case of `tests/build` builds and prints its `.expected`, with and without
  attributes.

### Step 7. The deletion

- `lus_syntax`: the tokens `Ref`, `Mut`, `Const`; `Expr::{Ref, Mut,
  RefType, MutType, ConstType}`; `Prefix::{Ref, Mut}`; `lend_type`.
- `lus_elab`: `lends.rs`, `lent_pattern.rs`, `writers.rs`, `cells.rs`
  (`fits` moves to `block.rs`), `twins.rs` (its prelude helpers and the
  local half of `Rebind` move to `tokens.rs`), the old half of `places.rs`;
  `tests/elab_cells.rs`, `elab_lends_types.rs`, `elab_places.rs`,
  `elab_memory.rs`.
- `lus_core`: `Term::{Place, Ref, Mut, Lend, Read, Write, Val}`, `Place`,
  `PlaceValue`, `MemoryHead`, the twin map of `Env`, `PiClass::Runs`,
  `Limit::AtMostOne`, `check/lends.rs`, `check/contents.rs`, the memory part
  of `check/typing.rs`, `Builtins.{ptr, place, static_region, stack}`;
  `tests/{lends, contents, memory}.rs`.
- `lus_kernel`: `lends.rs`, `contents.rs`, `cells.rs` (its array and list
  rules move to `typing.rs`); `tests/{lends, cells, contents}.rs` and
  `tests/refuse/{lends, cells, contents}.rs`.
- `lus_backend`: the `Lent` and `Ptr` arms, the folding of identities in
  `lower/types.rs`, `LeafFact::{Owned, Lent}`, the rows `split`, `join`,
  `whole`.
- `lus_diag/src/codes.rs` and section 8 of `lang.md`: the codes that go,
  retired in one commit. The rule that reads `Ref` two ways goes, and
  `Const T` is no longer read.
- The old plan's names in `compiler/Cargo.toml`,
  `lus_cli/tests/robustness.rs`, `lus_backend/src/llvm/facts.rs`,
  `lus_backend/src/rir/parse.rs`.
- Done when: none of `twin`, `PlaceId`, `LendKind`, `KwRefType`,
  `KwMutType`, `KwConstType` and `builtins.ptr` is found by `grep -rn` under
  `compiler/crates`, and `compiler/check.sh` passes with no failure.

### Step 8. The backend

What was owed before this plan, in the new language.

- A parameter named in the result is given back in place: in registers up
  to two words, through its address above (`lang.md` 5).
- The programs the build refuses, under `tests/build/fail` (LUS6005,
  LUS6008, LUS6009).
- The `pub` definitions of the root module as C symbols, a re-export as an
  alias; a `Ref(T)` in a C prototype is `T *`.
- `const` over a key computed at the instance.
- The emitter of constant data for every value form (D42).
- Done when: `lus_cli/tests/build.rs` has no `LATER` entry and the
  differential test runs with no ignore.

### Step 9. Numbers and addresses

- D43 to D46: five externs in `memory.lus`, five rows in
  `lower/externs.rs`, the row of `==` in the operators (`lus_elab/src/
  operator.rs`). `address` is `ptrtoaddr` or `ptrtoint` by the version of
  LLVM the driver finds. The fact `placed` of D26 is stated from here on.
- Tests: a pointer with a tag in its low bit, read back through
  `with_address`; an address through `expose` and `from_exposed`; `from_
  exposed` with no `Exposed` refused.
- Done when: those build and run both ways.

### Step 10. Integers

- `machine.lus`: the eight types, the externs generic in two keys, the
  conversions, `nat`, `int`, the `Ord` instances. `prelude.lus`: `Int`,
  `pow2`.
- `lus_core/src/arith`: `Int` unknowns with no "at least zero"; `pow2(w)`
  closed. `lus_elab/src/operator.rs`: the operators by the type of their
  operands; `lus_syntax`: `*`, `%`, `&`, `|`, `^`, `<<`, `>>`.
- `lus_backend`: `Ty` for each width, the rows per width, the C ABI of each.
- Done when: `tests/build` has a program for each width and each operator,
  and the `files` program with `fopen` and `fclose`, which needs `i32`,
  builds and runs.

### Step 11. Bytes, unions, casts

- `bytes.lus`: D51 to D55. `Valid` and `size` as judgments in both checkers,
  beside `NoSize`.
- `lus_backend`: `copy_bytes` is `memcpy`; `freeze_bytes` is `load`,
  `freeze`, `store`; a read of an integer over the bytes of an address is a
  plain load.
- Tests: a `u64` read as eight `u8` and back; a record with padding copied
  by `copy_bytes`; a union of a `u64` and two `u32`; `from_bytes` of a `Ref`
  from numbers refused (LUS3005); an `Unaligned(u32)` in a packed record.
- Done when: those pass on both checkers and run both ways.

### Step 12. Static memory, hardware and the checker's memory

- D57, D59 and D60. `lus_elab/src/top.rs` knows `memory.static` and puts
  the tokens in the scope of `main`; `lus_backend` emits a data symbol, and
  volatile loads and stores for `device`.
- The checker's memory, which `lang.md` 2.15 states and the compiler
  refuses today: the strict evaluator runs the externs of `memory.lus` on
  cells of its own, with the layouts of the target, and counts tokens as any
  code does. With it, a function with a `const` result and a constant that
  changes. A table built by `const` code that uses a `Vec` is the test.
- Tests: a counter in a static cell; a table read through its `Frozen` from
  two functions; a write to a `Device` and a read with no fact; a static
  cell written outside `main` with no access (LUS4018); `memory.static` in
  a body refused.
- Done when: those build and run both ways.

### Step 13. What LLVM is told

- D84 as a pass over the core, `lus_core/src/check/alias.rs`, whose table
  the backend reads; `lower/facts.rs` writes `noalias`, `readonly` and
  `dereferenceable` from it.
- Tests: the program that reads through `p`, writes the same cell through
  an address held in a record, and reads `p` again, which has to read the
  new value both ways; the differential generator makes programs that copy
  an address into a record and call through it.
- Done when: no program differs with and without attributes, and the hot
  loop of `binary_search.lus` is measured again.

### Step 14. Threads

- `threads.lus`: D61 to D63. `spawn` and `join` in the backend's table,
  lowered per state and result.
- Tests: the two halves of an array counted by two threads and mended; a
  thread not joined (LUS4001); a write to the array before the `join`
  (LUS4019).
- Done when: those build and run both ways.

### Step 15. Invariants, ghost state, prophecies

All atomics are `.Sequential` in this step.

- `invariant.lus`, `ghost.lus`, `prophecy.lus`, `trade.lus`, `atomic.lus`:
  D64 to D77. `depth` as a judgment in both checkers. D66 and D69 as rules
  of both checkers, keyed on the names of `invariant.lus`.
- `lus_backend`: the atomic instructions in the runtime IR, its verifier,
  its interpreter and the emitter.
- `mutex.lus`, `dlist.lus`, and `lend` of `vec.lus` with its `Trade`.
- Tests: the mutex of the proposal, with two threads that add to one
  counter; two atomic instructions under one open invariant (LUS4024); a
  `Mask` in a field (LUS4025); an invariant that holds one of its own level
  (LUS3006); a prophecy resolved twice (LUS4001); `dlist` with push and pop
  at both ends.
- Done when: those pass on both checkers and run both ways.

### Step 16. The model

In Rocq, over Iris, in `model/`. Its toolchain is installed beside step 0,
its lemmas start with step 1, and it gates each step that adds an `extern`.

- The cell, the access with its part, `Alloc`, `Frozen`, the cuts and the
  five facts: lemmas over a heap with allocations and offsets. Gates step 3.
- The invariants with levels and masks, the algebras, the prophecies and
  `Trade`: lemmas over Iris's own, with the level read as the stratification
  PulseCore proves. Gates step 15.
- The orders: lemmas over iRC11 and Compass, with a relaxed load that never
  passes a later store, which is what D82 makes true of the machine. Gates
  step 17.
- Done when: every `extern` of `memory.lus`, `invariant.lus`, `ghost.lus`,
  `prophecy.lus` and `atomic.lus` that is no instruction of the machine has
  a lemma of the same statement, and `model/README.md` lists the pairs.

### Step 17. Memory orders

- `atomic.lus` with every order: D78 to D82. `Pending`, `At`, `Seen`.
- `lus_backend`: the orders on each atomic instruction; the branch of D82
  as inline assembly on arm64, with the value loaded as its input and memory
  as clobbered. POWER and RISC-V get the same when they are targets.
- `arc.lus` as the proposal has it: `clone` with a `.Relaxed` add, `drop`
  with a `.Release` subtract, a `.Acquire` fence and `cancel`.
- Tests: `arc` shared by four threads; `drop` with no fence refused; a
  `Stake` moved by a `.Relaxed` write refused; Dekker under a `.Sequential`
  invariant; the assembly of a relaxed load on arm64 has the branch right
  after it, at `-O2`.
- Done when: those pass on both checkers and run both ways.

### Step 18. The corpus and the close

- Every ignored test and `LATER` entry gone, or reported with the rule that
  keeps it out. The message of `[a, ..rest]` in a pattern is one of them.
- The differential generator writes every shape in the new syntax; the
  disagreements of the two checkers are read again; parity is measured and
  its files blessed.
- `compiler.md` against the code: sections 3, 4, 6 and 7 are written again,
  and section 4 is the five forms and the token set.
- What is owed is written where the next round finds it, and this folder is
  deleted.

### What could surprise, and what was decided

| Question | Decision |
|---|---|
| The search needs 3.1 and 3.2 while a body is elaborated, and holes are decided at its end. | Step 4.2 decides a goal where the statement stands. A request with an unknown waits for the end of its statement. |
| Rationals in the trusted arithmetic. | A second sort, with a certificate that never rounds it (D24, step 3). Tested against a slow answer, as the integers are. |
| Facts read from tokens held, when hypotheses do not follow what is used. | The checker writes a call of an `extern` that takes the tokens and gives them back with the fact (D26). The kernel counts them as any call. |
| Two calls of `alloc` with equal arguments. | D8: a binding of a call that is no term has no definition, in both checkers. |
| A function value that hides an action. | D8: a call through a value not known is bound, and a known one is tested where it is evaluated. |
| What a place is in the core once `Place` goes. | The five forms and the externs of `memory.lus`. Twins and the content pass go. |
| A write that changes the type of a cell. | The cell of a some-type takes any value of it (D36). `same_layout` goes from both checkers. |
| The address of a local that leaves its frame. | Allowed (D17). LLVM takes it through `musttail` and `ret`. The verifier of the runtime IR is changed in step 3. |
| A null `Ref`. | `with_address` owes a number that is not zero; an `extern` that may give null declares `Option(Ref(T))`. |
| `noalias` from a token. | Never from a signature; from the body (D84, step 13), with every program built both ways. |
| Changes found by elaborating a `match` or a loop twice. | Not for tokens: every token in scope is threaded (steps 4.9 and 4.10). |
| `Vec(T = u64)` against today's call rules. | A former with no positional argument written is a some-type; any other count is LUS2008, as today. |
| A token former in a recursive type. | `Ref`, `Access`, `Alloc` and `Frozen` are positive in `T`, as `Ptr` was. |
| The table of externs is positional. | Its rows are made from `externs.md`, written in step 1. |
| No test builds a program today. | Steps 3 and 4 test on built core and on `lib/`; step 6 turns the 32 build cases on. |
| LLVM has no `ptrtoaddr` and no byte type here. | `address` is `ptrtoint` there (D44). Bytes move by `memcpy`, and an integer over the bytes of an address is a plain load (D52, D56). |
| LLVM may move a store over a relaxed load, and Arm runs a load after a later store. | The branch of D82 is assembly that reads the value and clobbers memory. Tested at `-O2`. |
| An invariant that holds itself, with no later modality. | Levels (D68, D71), proved in the model before step 15. |
| A rule checked where an invariant is closed, in code that never closes it. | D66 is checked at every statement while it is open. |
| An axiom that is false with the others. | No step uses an `extern` before its lemma (step 16). |

## For the owner to decide

Nothing is open.

Decided by the owner, and in the entries above: a local may take the name
of a global, as `lang.md` 2.7 says; a cell of static memory is made by
`memory.static` (D57); no variable of a thread yet (D58); the externs of
memory and of concurrency are proved, in Rocq with Iris, in `model/` (step
16); the checker's memory comes in (step 12), `Runtime` leaves `lang.md`,
and `[a, ..rest]` is a message the compiler owes (step 18); `(got) =
f(..)` binds the field `got` (D10); nothing waits for a reading of the
owner.

Decided by the session where the proposal could not be written as it
stood, each open to the owner: raw memory is cells of `Byte`, a plain `*`
type of one byte, and not of `u8` (D51 to D53); `Alloc` has a part (D22); the shell of a record (D20);
`Opened` records its mask, and `create` and `cancel` take one (D64, D65);
`Trade` is a declared type (D75).

## Reported, not confirmed

From the reports of earlier work. The entries on lends, twins, writers and
`Ptr` were dropped: step 7 deletes what they speak of. Each one below that
still reproduces becomes a test before anything else is built on it.

Refused and should pass:

- `mut x = 1` and `mut r.item = 5` (LUS2002).
- Branches nested in a block that each fill a cell, with an empty message.
  Step 4.9 tests it with tokens.
- A type whose arguments grow at each nesting ends at the walk's limit.
- A fuel inferred across a cycle of forward declarations (LUS5001), and a
  call by the forward name in a function that has a label.
- An array with `update`s of stuck contents is not settled.

Smaller:

- Hole goals print without module paths; pass errors print the wrong
  module; the core printer writes `p.val`.
- A tuple index against a tuple index is not split. A let-bound tuple is
  still defined as `(x, y)` in the kernel.
- `abort` counts as an exit. A loop's own result is not checked in the
  kernel.
- `Value` drops by recursion. `const count_down(n = 100000)` takes 1.8 s.
  No test compares the step counts of the two evaluators.
- `lus check --root case=.` prints "lus: : not found".
- Names from before `Content`: `cell_ty`, `full_cell`, `lus_decide::cells`.
  `FreeArray` and `ERASED_*` in the backend.
- The mutant "used binding at `0`" needs a new shape: mutate what the
  binding writes in the term.

## Out of this round

Nothing that `lang.md` states.

## Under discussion

Not rules yet, and not in `lang.md`.

- **Freezing the heap.** A constant that holds addresses: the blocks moved
  into static data and the tokens consumed there (C++ P1974).
- **`rc.lus` and `pool.lus`.** A count of handles tied to the parts given
  out, and an allocator whose state is the access of its block.
- **Lazy iterators.** An `Iterator(I)` record whose `next` carries the
  termination evidence, and `map`, `filter`, `count` as functions over it.
  A cursor holds a part of the access of what it walks, with an index and
  its bound; the part comes back when the cursor is taken apart.
- **A runtime library.** The trait `Runtime`, which leaves `lang.md` 4.2 in
  step 0 since `Event` and `Step(S, T)` are not decided; the `threads`
  instance; I/O operations that take a buffer's access into the operation
  and give it back with the completion.
- **Types from data.** `Record(tele)` and `Inductive(ctors)` behind the
  tuple type and `type { }`, a `Tele` in the prelude, `field(r, name)` with
  a closed name, no `match` on `Type`.
- **A typed `print`.** `fmt: const List(Char)` and the fields as keys, the
  `Display` instances passed in a record. Needs the one above, and `Char`.
- **An instance by value as an expansion**: whether a definition compiled
  per key is inlined at the call. For `lang.md` 5.
- **The closure of 3.2 and definitions.** Two calls convertible only after
  unfolding are two leaves. Whether to unfold once, and at what cost.
- **`pop` for `Vec`**, and a lint for `*` on a field that holds a resource.
- **A variable of a thread.** `memory.thread_static` gives a `const
  ThreadCell(T)`, and `memory.here(cell)` the address of this thread's own,
  with the `Mask` of the thread as its evidence: a fact could be sent to
  another thread. Each thread starts with the access of its own. It is what
  `errno` of C needs.
- **Leaving out the branch of D82** where a branch, a dependency or an
  `.Acquire` already follows the load.
