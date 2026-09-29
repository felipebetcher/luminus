# Round: classes

Multiplicity moves from binders to types. The round starts with that one
change and grows as more are decided.

## Files

- `plan.md`: the execution plan of the round: roles, scope, every decision
  the proposals left open, the roadmap and the waves. `c0.md` (the
  documents and the library text), `c1.md` (the syntax and the swap),
  `c2.md` (the core and the elaborator), `c3.md` (memory), `c4.md`
  (the backend and the close) and `c5.md` (`places.md` in the compiler)
  define the work packages.

- `marks.md`: the change to marks. Every rule, the grammar, what is removed,
  and what each document and library file has to do. A function type is
  `*`, a code address: a lambda captures erased variables only, runtime
  context goes in as explicit state, and there is no `1 function` and no
  closure struct; a declared type writes its class; a function whose
  result is a bare `T` is written `0 function` to be erased (`nth`).
- `extern.md`: `axiom` goes. A declaration's type says whether it produces
  code (`0 function`) and whether it has a size (the backend's table).
  `Str` is the bytes of a string, held behind `ref` or `Ptr`; a literal
  is a `ref Str`. Depends on `marks.md`.
- `tuples.md`: `tuple` goes. A tuple type is `( binder, ... )`, a field
  mentions an earlier field bare, an argument by name is `name = e`, a
  field by name in a pattern is `name = pattern` (the label on the left,
  by `labels.md`; this file first wrote `pattern = name`), and a bare
  name is `name = name`. Depends on `marks.md`, and its spelling replaces
  every `tuple (...)` in `marks.md` and `extern.md`. `labels.md` replaced
  its count rule.
- `recursion.md`: `self` and `Self` replace the self names, a label stays for
  what is not innermost, an inner loop in tail position jumps to the outer
  one, and `decreases` goes: termination is structural, on a written or
  inferred `fuel`; `unbounded` is a declaration, not a fallback. A `loop`
  has no result type: an invariant is a state, and the start value of a
  state sees the states before it. Depends on `marks.md`, `tuples.md`,
  `calls.md` and `labels.md`.
- `holes.md`: a fact matched by `_` in a pattern stays a hypothesis of the
  decided arithmetic, like an operator's equation. Independent.
- `calls.md`: `name: T = e` is a parameter the call leaves out and is
  then `e`; a default goes on class `0` only, and on a named binder; a
  hole in a runtime position is an error. The "occurs later" rule of 2.3
  goes. It first had `name: T = _` and a count rule for the call, which
  `labels.md` replaced. Depends on `marks.md`.
- `match.md`: no written motive, the expected type is the motive, or an
  unknown made outside the `match` when there is none; every
  branch has `Eq(T, e, c(fields))` as a hypothesis; a stuck index is a
  hypothesis and an impossible branch is `absurd(_)`; `pattern as name`;
  `Type.name` is allowed where `.name` resolves;
  a branch is `pattern { stmt* }`; a constructor is `.name`, or `Type.name`
  where nothing gives the type, and a bare name is never a constructor;
  `match ref path` and `match mut path` lend the scrutinee; `return` leaves the reserved words. Depends on `tuples.md`, `calls.md`,
  `holes.md`, `blocks.md` and `recursion.md`.
- `blocks.md`: `{ stmt* [expr] }`, a block that ends with `;` has no value,
  a `function` without `->` has none. Independent.
- `cells.md`: every binder with a size is a cell whose content is a
  value or `.Uninit`, hidden behind `Cell(T)`, which no program writes;
  reading a `*` copies, reading a `1` empties, `x = e` writes; paths are
  two steps, `x.f` and `x[i]`, and a `Ptr` has one field, `val`, the cell
  it points to, with one level implied under `.f` and `[i]`; a write to a
  path leaves the whole well typed, so a `Vec` is taken apart to be
  written; four ways to hold a `T`, `T`, `Ptr(T, id)`, `ref T`, `mut T ->
  U`; `[T; n]` is `n` values side by side, `[a, b]` and `[e; n]` its
  literals, its length is layout; one normalization step for `cell_at`,
  `update`, `append` and `replicate` over 3.1; `Ptr(T, id)` names the
  allocator by an erased identity, a `Region`, carries the allocation's
  identity hidden and its wholeness as `.Whole` or `.Part(k, o)`, is
  `1`, and is the right to free, so `Block` goes; the contents an extern
  needs and leaves are `Eq` on paths in its type; `alloc`, `alloc_array`,
  `resize`, `free` with `state: mut A.State`, `split` (an instruction),
  `join` and `whole` (nothing), `move_array`; `alloca` as a standalone
  VLA, not an allocator; `libc`, `files`, `static` as identities;
  `Ptr(T, static)` is `*` over a `*` type with unknown content;
  `Option(Ptr(T, id))` one word, so `Chain` goes; every change written
  where it happens. `CellPerm`, `ArrayPerm`, `Fraction`, `Block` and the
  permission functions leave the language. Depends on `marks.md`,
  `labels.md`, `tuples.md`, `match.md`, `blocks.md`, `const.md`,
  `traits.md` and `lends.md`.
- `lends.md`: two words, `ref x` to read and `mut x` to write, at the
  call and at the binding, with the types `ref T` and `mut T -> U`, the
  arrow omitted when the type does not change; a cell lent by `ref` is
  read-only and one lent by `mut` is closed, while some live variable's
  type mentions it; a lend is not counted: a `ref` is copied like a `*`,
  a `mut` is unique, and both die at their last mention, in any order,
  or live in the value that stores them; a lambda captures no lend, a
  lend it needs goes in as state; when a `mut T -> U` dies
  the cell holds a `U`, of the same layout, with the content the result
  states, where the name of a `mut` parameter is its exit content; `ref`
  is allowed on a `*` cell and on a token; no count, no `&mut`, no `mut`
  on a binder; `ref const e` is the frozen reader, class `*`, and a
  string literal is one; prefixes stand in the order mark, `ref`|`mut`,
  `const`, and a redundant one is an error. Written three times: `&` on
  the name, then `&` on the type with a reader count, then this. The
  files before `cells.md` quote the older spellings. Depends on
  `cells.md`, `marks.md`, `labels.md`, `const.md`, `blocks.md` and
  `match.md`.
- `traits.md`: a trait is a record, an instance is a definition of a
  module, a constrained function takes it as a key, `ord: const Ord(T)`
  (`const.md` K6), which is what makes the calls direct; functions of a
  trait are functions; `Allocator(id: Region)` as a trait with a `State`
  type, indexed by an erased identity its fields name, whose receipt is
  the `Ptr(T, id)` itself, fixed in `Vec` as an erased parameter with a
  default. Depends on `calls.md`, `marks.md`, `const.md`, `lends.md`,
  `cells.md` and `match.md`.
- `modules.md`: `import` goes. A root has a name, `std.vec` is a path to a
  file, the file is a value whose fields are its `pub` names, a definition
  binds it (`vec = std.vec;`) and a tuple pattern by name takes
  names from it (`(Ptr, Heap, read) = std.memory;`, `pub` allowed in
  it); a re-export is a definition; a `pub` signature names `pub` things;
  the checker sees every module and a file names what it reaches. Depends
  on `tuples.md`, `calls.md` and `traits.md`.
- `labels.md`: the class of the callee decides what a call writes, and
  nothing marks a binder. A runtime callee (class `1` or `*`) names its
  runtime binders, `name = e` or the bare `name`, never left out, and
  finds its erased ones, or takes them as `name = e`. An erased callee
  (class `0`: a lemma, a spec function, a type former, a `0` constructor
  or tuple, a `0 function`) is positional, with the binders that occur
  later where unification can find them implicit, and `_` for the
  checker. An implicit binder has no pun and may be written `name =
  name`; a module is all named, in any order. Runtime entries first in declaration order,
  erased entries written after; a pattern on a runtime value in the same
  order, on a module in any. The label on the left in every list, `name
  = pattern` in a pattern. One rule for functions, lambdas, constructors,
  tuples, `type`, loops and modules; no external name; a lend on the
  argument at the call, `ref heap`, `mut vector` (`lends.md`).
  Depends on `marks.md`, `tuples.md`, `calls.md`, `lends.md` and
  `match.md`, and replaces the count rule and the `pattern = name` of
  `tuples.md`, `= _` of `calls.md` and the "no positions" wording of
  `modules.md`.
- `const.md`: `const e` is evaluated by the checker and has to reduce to
  a closed value form; a closed computation without `const` is an error,
  in a body and at the top level, except a call that reaches an extern
  with no equation, which runs; a `const` value is an immediate in
  runtime code, read in place through `ref const` when large; `name:
  const T` is a key, erased at the call and of the class of `T` in the
  body, and the definition is compiled per value of it, an instance of a
  trait included; a top-level value is a value form or `const`, never of
  class `1`, and a mention of it is its value, never a call; the externs
  of `machine.lus` reduce on literals, and `add_u64_checked` carries its
  refutation in `.None`. `0` does not change. Depends on `marks.md`,
  `labels.md`, `blocks.md`, `extern.md` and `calls.md`.
- `punctuation.md`: `(e)` is not grouping, `{ e }` is; an operator in a
  block's tail expression is hoisted at the end of the block's
  statements; a block, a `match` or a `loop` is never the head of a call
  or a path; the constructors of a `type` are separated by `,`. Depends
  on `blocks.md` and `tuples.md`, whose "`(e)` is grouping" it removes.
- `host.md`: `World` becomes `Host`, the root capability: `main` takes it
  lent, every effect takes a capability, order is textual, `Heap` is the
  state of `allocator.malloc` opened from the root; a thread gets a `Host`
  of its own and a `1` handle; a runtime is a trait with a `State`, like
  `Allocator`, and a task is a state and a step. Depends on `lends.md`,
  `extern.md`, `traits.md` and `labels.md`; the other files now write
  `Host` where they wrote `World`. A4 changed with `lends.md`: a reader
  goes into a thread body by move and comes back in its result.

- `places.md`: decided after the second stop. A change is `mut path = e`
  and `x = e` only creates, with no shadowing; a write in a branch reaches
  the block. A path names its own cell, so there is a lend of a lend, and
  `.deref` replaces `.val`; field and index steps go through `Ptr` and
  lends; a lend the caller holds is passed bare. The type of a lend names
  its cell, `Ref e` and `Mut e -> U`, with one rule over the cells that live
  values' types cite, path by path, and `Mut e -> U` in any position. A
  value that holds a lend takes a type parameter or a ghost reader. `Const
  T` is the type of what the checker computed: keys, `Ref Const T`, `Const
  Ref T`, constants that change in the checker, the checker's memory, and
  functions with a `Const` result that the checker runs. `[T; n]` becomes
  `Array(T, n)`, a tuple of one field exists, and `Cell(T)` becomes
  `Content(T)`. Written into `lang.md` and `rationale.md`; the library text
  is in `lib/`.
- `lib/std/` and `lib/examples/`: the library in the spelling of
  `places.md`. `std/` and `examples/` keep the old text, which the compiler
  parses, until a parser WP takes the new one and the swap moves `lib/` into
  place, as `c0.md` did.

## Decided and not written yet

- **`places.md` in the compiler and the tree.** `lang.md` and
  `rationale.md` have it; `std/` and `examples/` do not (the new text is in
  `lib/`), and the compiler implements none of it. `plan.md` 3.1 lists the
  rows it overrides.

- Everything in `marks.md`, `extern.md`, `tuples.md`, `recursion.md`,
  `holes.md`, `calls.md`, `match.md`, `blocks.md`, `lends.md`,
  `traits.md`, `modules.md`, `labels.md`, `const.md`, `punctuation.md`,
  `host.md` and `cells.md`. Nothing of it is in `lang.md`,
  `rationale.md`, `CLAUDE.md` or the `.lus` files yet.
- Every file before `cells.md` writes memory as `memory.lus` has it and
  a lend as the first `lends.md` had it. Read `ptr` with its `CellPerm`
  as one `Ptr(T, A)`, `base` with its `ArrayPerm` as one `Ptr([T; n],
  A)`, a `Block` as gone into the `Ptr`, `uninit` as `.Uninit`,
  `init(v)` as `v`, `&name: T` and `name: &T` as `name: ref T`, `&x` as
  `ref x`, and `&state` of an allocator as `mut state` (`traits.md` T5).
  `host.md` and `traits.md` were respelled in place. They read the same
  and change with the library.
- The examples of `recursion.md`, `calls.md` and `tuples.md` use the
  spelling before `match.md`, `blocks.md` and `lends.md` (`=>`, `{ e; }`,
  bare constructors, results that repeat a parameter). Every file but
  `labels.md`, `const.md` and `punctuation.md` writes its examples before
  `labels.md`: `= _`, arguments by position, `.lowercase` constructors;
  and before `punctuation.md`: `(e)` for grouping, `;` after a
  constructor. `traits.md` writes `.ord(`, `.allocator(` and `vec(`: read
  `.Ord(`, `.Allocator(` and `.Vec(`. They read the same and change with
  the library. `World` was renamed in place: every file writes `Host`
  (`host.md`).
- **Constructors are `PascalCase`**: `.Some`, `.None`, `.Refl`, `.Cons`,
  `.Vec`. A convention of the library and of `lang.md`'s examples, not a
  rule of the checker. Every `.lus` file and every example in `lang.md`
  changes; `labels.md` writes its examples this way.
- **Examples are formatted as `rustfmt` formats Rust**: a list that does
  not fit on one line breaks one entry per line, with a trailing comma.
  For `lang.md`, the `.lus` files and the files of this round from
  `labels.md` on.
- The frozen reader is `ref const e` (`lends.md`): a `ref T` of class
  `*` that never dies. It replaces the `Frozen` type this list had, and
  `frozen` of `Fraction`, which goes with `cells.md`.
- **Reserved words**: `ref` and `mut` come in, `&` leaves the grammar
  (`lends.md` L1).
- **Lambdas capture erased variables only** (`marks.md` R1). Runtime
  context goes in as explicit state, a record and a function that takes
  the state and the input, as `fold` and `unwrap_or_else` do (4.5);
  `spawn` takes `state: S` and `body: function (state: S, host: ref
  Host) -> T` (`host.md` A4). Gone with it: the closure struct of
  section 5, LUS6003, LUS6007, `1 function`, and the capture table of
  2.5. A lambda's parameter list stays positional (`labels.md` N7).
- Library, from `traits.md` T5: `memory.lus` with `Region` (from
  `pool.lus`), `Allocator`, `Ptr`, `heap` and `malloc`, the one instance,
  and the identities `libc`, `files`, `static`, `stack` with `free_libc`,
  `fclose` and `alloca`; no `allocator.lus` and no arena in the library:
  an arena is a type of the program whose pieces are lends (`cells.md`
  C6); `Vec`, `Stack` and `Rc` take `id: Region, A: Allocator(id) =
  allocator.malloc`; `push` splits into `grow`, which may fail, and
  `push`, which asks for the proof of room, and `Pushed` goes; every
  allocator operation takes `state: mut A.State`; `ord.lus` with `Ord`
  and `ord.u64`; `nth` is `0 function`.
- Library, from `cells.md`: `memory.lus` down to `Ptr`, `Whole`,
  `[T; n]`, `Heap`, `alloc`, `alloc_array`, `resize`, `free`, `split`,
  `join`, `whole`, `move_array`, `alloca` and `stack`, with their
  contents as `Eq` in their types; `vec.lus` with `buf: Ptr([T;
  nat(cap)], id)` and `buf_ok`, `get` over `ref Vec`, `set` and `push`
  over `mut Vec(...) -> Vec(...)`; `chain.lus` as a `Node(id)` with
  `Option(Ptr(Self(id), id))` and no `Chain`; `rc.lus` and `pool.lus`
  with `Ptr(T, id, out = k)` and `share`/`unshare` as the one written
  count; `Cell`, `cell_at`, `update`, `set_nth`, `take`, `drop` in
  `prelude.lus`; `binary_search.lus` reading `vector.buf[mid]` under
  `ref`, with `Found`, `Holds` and `Sorted` `pub`; `Str` as the bytes,
  `puts(text: ref Str)`; `add_u64_checked` with `no_room` in its
  `.None`; `abort`'s loop calls `exit`, which returns nothing.
- Library and CLI, from `modules.md`: every `import` line becomes
  `m = std.m;` or `(a, b) = std.m;`; the compiler takes `--root name=dir`
  and the root `std` holds `prelude.lus` and `machine.lus`; error messages
  print every definition with its module.

## Rejected in this round

- **Methods.** A file `members.md` gave `Type(head).name = expr;` in the
  type's module, `Self`, `x.name(args)` for a receiver and `Type.name(args)`
  for the rest, type parameters by name in the type's parentheses, one
  namespace per type and disjoint heads. Against the plain form, the calls
  read the same (`vec.size(&numbers)` and `numbers.size()`), the
  definitions differ by the parameters of the type, `T: Type = _, items:
  List(T) = _, A: Allocator = _`, repeated on every function, and the module is
  already the namespace. What methods bought was `Self` and chaining,
  `x.map(f).filter(p).count()`, and what they cost was the most
  complicated chapter of the round. Dropped; the module is the namespace,
  `.ctor` and `Type.ctor` stay (they name constructors, not functions),
  and if the iterators want chaining the answer is a pipeline operator,
  not methods.
- **A borrow as a return.** Five shapes for "this parameter comes back":
  a list after the parameters, entries in the result, a body that gives
  them back without writing them, a call that rebinds its argument, an
  in-out mode. All in `lends.md`, "Why".
- **A lend on a temporary**, as Rust allows: the value would have no
  owner after the call and there is no destructor. `lends.md` L1.
- **`&` on the name of a binder**, `&heap: Heap`, the first `lends.md`:
  a reader stored in a record or sent to a thread had no type to be.
  **A lent value written through an erased existential**, the first L4:
  a change nobody declared. **One `&` to read with consume-and-return as
  the only write**, the second `lends.md`: it has no `extern` form for a
  C function that writes through a pointer. **`&mut`** as a type; **`A ->
  B` and `&A -> B`** as an in-out type with nothing at the call; **`Ref(T)`
  and `Mut(T, U)`** as formers of the library beside `ref x` and `mut x`
  (the types `Ref e` and `Mut e` came later as forms of the language,
  `places.md` P6);
  **`ref` and `mut` as ordinary functions**, which cannot take a place;
  **`mut` on a binder**: every write is already in the text. **A reader
  count on the owner**, its spellings `out = k` and `out(x)`, and
  **`&(n) X`** as an owner spelled by its count. **A `Ptr` that moves with
  readers out**. **A reader that ends at `}`**: Rust 2015, removed by
  NLL. **Fractions** as a tree of halves with `halve` and `rejoin`, and
  with a fixed denominator `2^64`. All in `lends.md`, "Why".
- **A borrow checker**, regions and lifetimes, `&T` as a reference with
  a region. **A `*` operator**, prefix or postfix `.*`: `*` is the mark of
  the copyable class. **A coercion from `Ptr(T)` to `T`** by the expected
  type: no answer for `Ptr(Ptr(T))`. **`Block`** as a separate value, as
  a field and as a `0` fact: a fact outlives the free, and a stale one
  frees an interior pointer; the `Ptr` is the receipt. **`@` and `at`**
  as a former "content at address", and **a `Buf` record** of address
  and permission. **A third cell state `.Out`**: it breaks `move_array`.
  **`Cells(T, n)`** with the array in the former, and **`Array(T, 1) ≡
  T`**: the first needs an elision of `[0]`, the second makes the former
  non-injective. **`Cell(X)`** as the name of the owning pointer, and
  **`Contents`, `Slot`** for the hidden sum (`Content` was rejected here
  too, and taken up in `places.md` P18 once "cell" meant the place only). **`glue`**: no
  precedent; `join` is Pulse's, Steel's, Verus's and VeriFast's. **`()`
  and `empty`** for the empty cell, and **`.Empty`**, which reads as the
  type `Empty`. **`calloc`** as a way to have no `.Uninit`. **One `alloc`
  over `[U; nat(count)]`** in place of `alloc_array`: C's variably
  modified types are the one precedent, with a hidden read and an
  unchecked product. All in `cells.md`, "Why".
- **Allocators by region index alone**, `Heap(region)`: it ties a block to
  an allocator but not to its code, so a pool and `malloc` could not
  differ. `traits.md` T5 has both: `Allocator(id)` is the code tied to
  the index, and `Ptr(T, id)` carries the index. **An arena as an
  instance of `Allocator`**: its pieces as `Ptr`s are `1` values with no
  consumer, and a `close` that ignored them would free under live
  pieces; a `free` with a list of returned pieces is a real allocator
  and pays for what an arena avoids. An arena hands out lends
  (`cells.md` C6). **A copyable `Ptr` into an arena**: two copies write
  one cell and the content the checker tracks goes false. **`libc` and
  `files` as instances**: nothing allocates in them from Luminus; they
  are identities with a `free`. **An identity index on `Runtime`**: the
  instance is a key, so `R.Task` is a type per instance already. **`Ptr(X, self)`** with
  the instance as its own index: a field's type cannot mention the record
  being built, and `self` names no value. **The direct call as a rule on
  the argument** ("a named definition gives the callee an instance"):
  decided at the call site, where `const.md` K6 decides it in the
  signature. **`1` as the default class of a function type**: a stored
  function is a code address (section 5), so `*` is the common case and
  `1 function` the exception; then **runtime captures at all**, a struct
  passed by value that nothing in the text names, and `1 function` with
  them: a lambda captures erased variables only, and runtime context is
  explicit state. **A lend of class `1`**: a reader is
  mentioned freely and dies, which no count row covers; a `ref` is copied
  and a `mut` is unique, and neither is counted. **`join` without
  offsets**: it joined pieces of two allocations and minted `.Whole` from
  two parts. **`Stack` as an `Allocator`**: it would lie about `free` and
  `.None`; `alloca` is one extern. **An extern over plain data refused
  without an equation** ("give it a `Host`"): a false capability on a
  pure C function; a closed call of it runs. **A class-`1` value at the
  top level**, fresh at each mention: a resource from nothing (4.2).
  **`Str` as the address**: it cannot say who frees a C string; `Str` is
  the bytes and a literal is a `ref Str`. **`match _ { }`** for an
  impossible branch: it needed a rule of its own for the scrutinee of a
  branchless `match`; `absurd(_)` is a hole in an argument position.
  **`Type.name` as an error where `.name` resolves**: moving an
  expression into an unannotated binding would turn an error on and off.
  **The inferred measure for loops only**: the fuel is erased, so the
  function runs the same; the opacity to the checker is the same as with
  a written fuel.
- **`import` with `as` and `pub import`**, `import` as an expression, a
  relative `self.file`, a root as a value, a module a local may not
  shadow, a pun only on modules, a visibility level between private and
  `pub`. All in `modules.md`, "Why".
- **`name = pattern` for `as`.** `as` names the whole value a pattern
  takes apart, by the flow of PEP 635; `name = pattern` inside a list is
  the field by name (`labels.md`), so it cannot also name the whole.
  `match.md`, "Why".
- **An external name per parameter**, Swift's `insert(_ item: T, at
  index: Int)`. Fields by name everywhere was rejected in `modules.md`
  and then decided in `labels.md`; what stays rejected is the second
  name: a parameter's name already stands in the dependent types the
  caller reads, a call that reads as English is not the goal (Carbon's
  issue 509), and renaming without breaking callers is the silent change
  the labels exist to break. `labels.md`, "Why".
- **`= _` and the count rule**, this round's first spelling of what a
  call leaves out: six sentences of exceptions, and a call whose order
  differed from the declaration. Then **`_ name` on a binder**, Swift's
  mark for a positional parameter: a mark on most binders of the
  library, a third meaning for `_`, and `_ &heap`. The class of the
  callee says the same with no mark. Also: **every argument named
  everywhere** (`Succ(n = k)`, `Le(a = x, b = y)`: a label distinguishes
  positions, and these have none; Swift's guidelines and Smalltalk's
  unary messages), **free order in a pattern on a runtime value** (the
  layout is there too), position as the default with a
  `named` word (Zig, Kotlin, Carbon), a separator or a bracket group in
  the list (Python, Julia, Dart; a dependent signature cannot put the
  named binders last), `Ctor { }` against `Ctor( )` per declaration
  (Rust), a threshold by count, a label forced by type equality, `@name`
  for the mark, `&` after the colon. All in `labels.md`, "Why".
- **Spellings for what the checker computes**, before `const`: `0` as
  the mark of a constant (`0` has ghosts); `nat(e)` as the mark (integers
  only); folding every closed term with no word (an edit from `255` to
  `input` changes what runs with no error); `!` on a call for "runs"
  (every runtime call would carry it); `'` on a name for "depends on a
  parameter", on every use or at the declaration only (a mark per
  mention, or a mark on the common case); `:=` for a runtime binding
  (marks the birth only, and no parameter); `#` as a fourth class (the
  second axis disguised as the first); a key inferred from the body (a
  body change breaks callers) or from the signature (implicit); `const`
  as a statement word (a second spelling of `x = const e`); constants at
  the top level only (no constant next to its use). All in `const.md`,
  "Why".
- **`(e)` as grouping** and **`;` after a constructor**: a block groups
  already, and a constructor is an entry of a list. `punctuation.md`.
- **`World` as the name of the root capability**: Clean's word, which
  reads as a game to anyone else. **`Io` as its name**, after Zig 0.16:
  it names one branch, and under it memory had to become a sibling of
  the root in `main`, growing `main` with every capability. **A smaller
  type for what a thread may do**: a list of what it may not, which
  nobody has. **`async`/`await` with a compiler transform** (Rust,
  Kotlin, Swift: a hidden frame, `Pin`, cancel by drop, allocation in
  the machinery), **stackful coroutines and green threads** (Go, OCaml
  5, Zig's evented backend: a runtime, moving stacks, a stack switch per
  FFI call). A task is a state and a step; a runtime is a trait. All in
  `host.md`, "Why".

- **From `places.md`.** A lend that lives only during the call; `@` for a
  cell; the cell of a result read off the body; removing `Ref` and `Mut` for
  `ref` and `mut` read by the expected type; a region `frozen` and the type
  `Ref const e`; a transparent lend; `.val`, `.*`, a prefix `deref` and `^`
  for the dereference; `* src` and `text: src`; `[T; n]` as a type; no tuple
  of one. All in `places.md`, "Rejected", and `rationale.md`.

## Under discussion

Not written as files yet.

- **Address and permission apart** (`places.md`, "Pending"): `Addr(p)` at
  runtime and copyable, `Own(p, c)` and `Free(p, id)` ghost and linear, and
  `Ptr` their junction. Open: where the `Own`s live, a ghost map; number and
  address conversions; how the content facts move.
- **Freezing the heap** (`places.md`, "Pending"): `ref const` over a result
  that holds `Ptr`s, the blocks moved into static data and the tokens
  consumed there, C++'s non-transient allocation.
- **Owed by the kernel**: a `match` on a value whose type a branch refined
  is LUS7001 in the kernel and accepted by the checker (`plan.md` 7).

- **Integers.** An `Int(w)` family in `machine.lus`, the externs generic in
  the width and lowered per width as `read` is lowered per `T`; `pow2(w)`
  in 3.1; one `Ord` instance and one `sum` for every width. For the
  library part of 2.12, which `rationale.md` says is not written.
- **Lazy iterators.** A library, after `traits.md` and its instance rule:
  an `Iterator(I)` record whose `next` carries the termination evidence,
  and `map`, `filter`, `count` as functions taking it. A cursor holds a
  reader, `view: ref [T; n]`, which dies when the cursor is taken apart
  (`lends.md`, examples). The scoped form of `spawn` is a library shape
  (`host.md`).
- **A runtime library**, `runtime.lus`, after `host.md`: `Event`,
  `Step(S, T)`, the I/O operations that move a buffer's permission into
  the operation and return it with the completion, the `threads`
  instance, and `open_threads`. Decided in shape, not in text.
- **Reserved words** after all of the above: 15, the 12 of `modules.md`
  M8, `const`, `ref` and `mut`. `axiom` is not one of them: it becomes an
  ordinary name, with no message for the old spelling (`extern.md`).
- **Types from data**, discussed with `const.md` and left for a later
  round because they change the architecture of types: `Record(tele)` and
  `Inductive(ctors)` as the formers behind `(a: T, b: U(a))` and `type {
  ... }`, with a `Tele` in the prelude (Agda's `Tel`: each field's type is
  a function of the earlier values), `flat` from a list of `(name, T)`,
  and `field(r, name)` with a closed name; no `match` on `Type` (Lean and
  Agda match on codes, not on types; Idris allows it and needs an
  injectivity Agda documents as possibly inconsistent). Lists: `[]`,
  `[a, b]` and `[e; n]` are decided in `cells.md`, typed by the expected
  type, `List(T)` or `[T; n]`; `[a, ..rest]` as a pattern is out of this
  round, with an error that says `cons(a, rest)`, because on `[T; n]` it
  is a `split` and not notation; a string literal is a `ref Str`
  (`extern.md` E3), and whether it may also be typed as `List(Char)` by
  the expected type waits for `Char` and `Int(w)`.
- **The checker's memory**: `checker.heap()` giving a `Heap` that has no
  value form and never crosses; a read, a write, `alloc`, `free` reducing
  over the content with symbolic identities; a `const` `Vec` crossing as
  `ref const`, its bytes in `.rodata`, which is the producer of the "static
  data" of 4.6. Until then a `const` that reaches `alloc` is stuck there.
- **`rc.lus` and `pool.lus` in text**, on the shape `cells.md` gives
  them.
- **A typed `print`**, `fmt.lus`: `fmt: const List(Char)` and `fields:
  const Tele` as keys, `args: Record(fields)`, and the `Display`
  instances passed in a record `shows`, since `traits.md` has no instance
  search. Idris's dependent `printf` and Zig's comptime format string.
  Needs everything above.
- **An instance by value as an expansion**: whether a definition compiled
  per key is inlined at the call, as Zig's `inline fn` and Scala's
  `inline` promise. For section 5, not for the language.
