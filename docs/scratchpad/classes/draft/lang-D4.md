## 5. Compilation

After erasing every binder whose type is of class `0` at the instance, and
every erased definition:

- inductives get a fixed layout: the runtime fields in the order they are
  declared, laid out as a C struct, which is what a field path in memory
  relies on (section 2.10). Each field sits at the next offset that its
  alignment divides, and the size is rounded up to the largest alignment,
  as the C compiler of the target does. A single-constructor type has no tag; `Dec` is one
  tag; a tuple is its runtime fields in order; `0` fields and fields of no
  size (section 3.3) have no representation. A `Ptr(T, id)` is one word
  whatever `T` is, the address of its field `val`, so a record may hold the
  address of its own type. A `ref T` and a `mut T` are one word each, the
  address of the cell they lend, or nothing when `T` has no size. A
  `[T; n]` is `n` times the layout of `T`, with the alignment of `T`;
- a type of two constructors, one with no runtime field and one whose one
  runtime leaf is an address (a `Ptr`, a `ref` or a `mut`), is one word:
  the address, and zero for the constructor with none. `Option(Ptr(T,
  id))`, `Option(ref T)` and `Option((p: Ptr(T, id), empty: Eq(p.val,
  .Uninit)))` are one word, and a `match` on one compares with zero. An
  address that was allocated or lent is never zero;
- every `Type` binder is monomorphized, and so is every key (section 2.15)
  and every binder whose type is a function type to `Type`, a family such
  as the `Family` of `cast`: they are erased at the call, and the layout of
  what depends on them is fixed once they are known. A type that mentions
  a variable of the program mentions an erased value the layout cannot
  depend on, so two instances that differ only there are one. A binder
  whose type is of class `0` once the instance is known is erased there,
  and a runtime use of it in the generic body is nothing. From `main`
  outwards: `main` is `function (host: ref Host)`, with no value, and
  anything else is an error (LUS6005). It is the C `main` of the program:
  the lend of a token has no leaf, so it receives nothing, and it returns
  0. Polymorphic recursion is rejected (LUS6004): a definition may not
  call itself, directly or through its cycle, at an instance that is
  larger at every position and strictly larger at one, and a chain of
  instances that grows past a fixed depth is refused the same way, which
  is what makes monomorphization terminate. Keys count in an instance as
  its `Type` arguments do;
- the type of every binder of class `1` or `*` has a layout once the
  `Type` arguments and the keys are known, and it is an error when it
  does not. Four shapes have none: a type that is stuck on an erased
  value, like `Slot(n)` where `Slot` matches on a `n: Nat` to choose
  between two types; a runtime field whose type mentions a `Type` that
  the same constructor or tuple binds, like `value` in
  `Any(T: Type, value: T)`; a `[T; n]` as a local, a field or a tuple
  entry whose `n` is not closed, "`[u64; nat(count)]` has no layout here:
  `count` runs; allocate it"; and a type that holds a value of itself, or
  of a type of its cycle of forward declarations, in a runtime field not
  behind a `Ptr`, like `List(T)` or `Nat` at runtime: a value of it would
  hold itself, so a record holds the address of its own type and never
  the type. The same holds of a type that holds itself at a larger type,
  `Nest(T)` holding `Nest(Pair(T))`: its layout would never end, as a
  definition that calls itself at a larger type never ends to
  monomorphize. A declared type has a layout only when the backend's table
  gives it one (section 2.2): `u64` and `Ptr` are the ones it knows. `Str`
  has none of its own and is held behind a `ref` or a `Ptr`. This is also
  what lets `cast` compile to its argument: `Family(from)` and
  `Family(to)` have the same layout, because a layout cannot depend on an
  erased value;
- `match` is a jump on the tag. A `match` on a key compiles to the branch
  taken, since the key is closed in the instance;
- a call in tail position to the enclosing definition, or to a definition of
  the same cycle of forward declarations, is a jump. The stack only grows
  without bound through recursion, and these are all the recursive calls
  there are, so state machines written as mutually recursive functions run in
  constant stack. The backend picks one calling convention for the cycle
  (`tailcc` in LLVM). A tail call reuses the frame, so it passes no lend
  of a local and no `Ptr(T, stack)` (LUS4013). In a `function` a recursive
  call anywhere else is an ordinary call and uses the stack. In a `loop` it
  is an error;
- a `loop` is compiled in place: the state variables are registers, the top
  of the body is a label, and a `self`, or a call to the loop's label,
  moves the new values into the registers and jumps. There is no call and
  no closure. `fuel` is gone;
- a read is a load, a write is a store, and a path is an offset. A local
  is a register, or a stack slot from its binding when `ref x` or `mut x`
  is taken of it, since a lend is its address. A field path on a record in
  a register is a register or a move. Taking a record apart and putting it
  back produce nothing. A path through `val` is a load or a store at a
  constant offset from the word, and `x[i]` is the offset of `i` cells;
- an owned parameter that the function returns is updated in place: in
  registers when it has at most two words, through its address when it has
  more. Ownership makes that valid, since nobody else can see the value
  between the call and the return. It is what keeps consume-and-return free
  for a record of any size. Cogent threads linear values the same way, copied
  them, and measured about twice the CPU load of C for it. In `p = f(p,
  ...)` with `p` a path, `buf[i]` or `a.b.c`, the address of `p` is passed
  and nothing is copied;
- `f(ref x)` and `f(mut x)` pass the address of `x`, or nothing for a
  token. A `mut T -> U` parameter is passed as an owned parameter that
  comes back is, and nothing is returned or read back: the callee wrote
  the cell. A `*` value of any size is copied by `f(x)` and not by
  `f(ref x)`; for a value of at most two words `x = f(x)` stays in
  registers, and is the faster form;
- a call to a total definition whose result has no size, and whose body
  reaches no `extern`, produces no code. Neither does building or taking
  apart a value of no size. A twin, a fact, `.Init`, `cells`, a `Place`
  and an identity produce nothing;
- `[e; n]` at runtime is a loop of `n` stores of `e`. `[.Uninit; n]` is
  nothing;
- a function value is a code address. A lambda captures erased variables
  only (section 2.5), so it is a closed top-level function and its value is
  the address of that function; there is no struct of captures, and
  nothing is allocated;
- a call through a function value is an indirect call. The optimizer makes it
  direct when it sees the target, as in C. The language does not promise it,
  except through a key: a field of an instance given as a key, `ord.lt` with
  `ord: const Ord(T)`, is the function the instance names, and the call is
  a direct call of it (sections 2.15, 4.7);
- a mention of a top-level definition that is not a function is its value
  form (section 2.15), as operands: an immediate, the address of a string,
  a record of constants, a code address, or the address of a data symbol.
  It is never a call. A declared value with a size, `UART0`, is a data
  symbol, and a constant offset on it is an address constant;
- `ref const e` is the address of its content in read-only static data,
  and a string literal is the address of its bytes. Until constant data has
  an emitter, `ref const e` of anything but a string literal is refused
  (LUS9004);
- a field path on a module is the field: `vec.push` is `push` of
  `vec.lus`, and the backend sees no module. A `pub` definition whose value
  is a field of another module, `pub Vec = std.vec.Vec;`, is an alias of
  that symbol, not a call;
- a read or a write of a `Ptr(T, static)` is `volatile`: hardware may
  change the cell, so its content is never known (section 2.10);
- `alloca` is a variable-length array. The block that contains it saves the
  stack pointer where it starts and restores it at its `}`, so the cells die
  with the block, as a local does. `alloca` inside a loop body is an error
  (LUS4014): the frame would grow at every turn;
- `*` values are copied bit by bit; owned values are moved. No reference
  counting, no garbage collector: if a function does not return an owned
  value, it passed it to someone who destroyed it;
- a `0 function` produces nothing, and the source says so (section 2.2). It
  is never a symbol, declared or defined. A `pub` definition of the root
  module that is not a `0 function` is a symbol. An
  `extern` `function` referenced at runtime is one of two things:
  - an **instruction**, when the backend has it in its table. It is lowered in
    place, after monomorphization, so it may use the size of `T`: the
    operators' externs in `machine.lus`, and `split`, which is an addition.
    `join` and `whole` are moves and emit nothing. `alloca` is the
    variable-length array above. The allocators are in the table too:
    `alloc` is a call to `malloc` with the size of `X`, and a null is
    `.None`; `alloc_array` is a call to `malloc` with the size in bytes,
    the product checked; `resize_array` is `realloc`, and on failure the
    same `Ptr` comes back in the `.Error`; `free`, `free_array` and
    `free_libc` are `free`; `move_array` is `memmove` of `count` cells. An
    allocation of size 0 calls `malloc(0)`, and a null is `.None`. `puts`
    and `exit` are calls to the C functions of those names, with the lend
    of `Host` absent;
  - an external **symbol** with the C calling convention, when it is not:
    anything a program declares. It receives its runtime arguments and
    nothing about the erased ones, so it cannot depend on the size of a
    `T`. Its C prototype has its runtime binders that have a size, in
    order. A `ref T` is `const T *`. A `mut T` is `T *`, and is not in the
    C result. A `Ptr(T, id)` is `T *`, and the identity is nowhere. Tokens,
    lends of tokens and erased binders are absent. So
    `extern fill: function (n: u64, buf: mut [u64; nat(n)], value: u64)
    -> Eq(buf, [value; nat(n)]);` is `void fill(size_t, uint64_t *,
    uint64_t)`. A symbol has one C type: two `extern` declarations of one
    name with different runtime arguments, or one generic `extern` called
    at two `T` with different layouts, are an error (LUS6006). A
    `0 function` and an instruction of the table are not symbols and are
    exempt. What crosses is laid out as above: a tuple is a C struct of
    its runtime fields, a variant is a tag word followed by the largest
    constructor, and a variant of the one-word shape above is one word.

  The table has to be in the backend, because an instruction is something the
  backend knows how to emit. Nothing else about a declaration is outside the
  source;

Erasure is sound because a function over an erased argument is constant in it
(the non-interference theorem of Theocharis and Brady). That theorem covers
rules 1 to 4 of section 1.3. Rule 5 goes further, and it is the singleton
elimination of Coq's extraction: a value of a type with one constructor and
only erased fields can only be that constructor, so the `match` has nothing
to look at and compiles to its branch. With no constructor at all, as in
`match absurd { }`, the code is unreachable. Both arguments need the erased
context to be consistent, and that rests on the externs: their types have to
be true of the machine, all together (section 2.2). That is what makes proofs
free.

## 6. System library

All of it is `extern` declarations plus definitions. The library is in
`std/`, under the root `std`; the programs are in `examples/`.

| File | Contents |
|---|---|
| `prelude.lus` | `Unit`, `Empty`, `Not`, `absurd`, `Eq`, `cast`, `cong`, `Option`, `Result`, `Dec`, `Maybe`, `NoSize`, `Nat`, `Le`, `Lt`, `Acc`, `wf_nat`, `Lex`, `wf_lex`, `List`, `append`, `replicate`, `take`, `drop`, `snoc`, `set_nth`, `nth`, `Place`, `Cell`, `cells`, `cell_at`, `update`, lemmas with proofs. `std.prelude`, always in scope |
| `machine.lus` | `u64` with its `Nat` shadow, `nat_inj`, `lt_u64`, `eq_u64`, `succ_u64`, `sub_u64`, `half_u64`, `add_u64`, `add_u64_checked`. `std.machine`, always in scope |
| `memory.lus` | `Region`, `heap`, `Heap`, `Whole`, `Ptr(T, id)`, `array_len`, the trait `Allocator(id)` and its one instance `malloc` over `alloc`, `alloc_array`, `resize_array`, `free`, `free_array`; `split`, `join`, `whole`, `move_array`; the identities `stack` with `alloca`, `libc` with `free_libc`, and `static` |
| `effects.lus` | `Host`, `Str`, `puts`, `open_heap`, `close_heap`, `exit`, `abort` |
| `ord.lus` | the trait `Ord`, its instance `of_u64`, and `max` |
| `vec.lus` | `Vec`, with its allocator in its type, and `new`, `size`, `get`, `set`, `grow`, `push`, `clear`, `free` |
| `chain.lus` | a linked stack: `Node(id)`, whose next node is an `Option(Ptr(Node(id), id))`, `Holds`, a proposition over the cells, and `Stack` with `empty`, `push`, `pop`, `drain`, `free` |

`hello.lus` in `examples/` is a `main`. `binary_search.lus` is binary search,
generic in `T` with an `Ord` as a key, next to `binary_search.c`, the same
program in C copied unchanged from Rosetta Code. The C file is what the
compiled loop is measured against.

The pattern for machine operations is always the same: a proof of "no
overflow" as an erased argument, and a tuple result carrying the equality
with the mathematical operation. Where the proof is not available, a checked
variant returns a `Result`, whose `.Error` carries the refutation.

The pattern for memory is the one of Verus with the permission folded into
the address. A `Ptr(T, id)` is one word, of class `1`: it is the right to
free, and the checker keeps the content of the cell it points to. The
contents an operation needs and leaves are `Eq` facts on paths in its type.
The `id` names the allocator, so only an `Allocator(id)` frees the `Ptr`.
Cutting an array and mending it compile to an addition and to nothing;
only the allocators, `move_array`, `split` and `alloca` produce code.
Allocation returns an `Option`, because `malloc` can fail.

Each way C hands out memory is an identity, a `Region`. The library
declares `libc`, whose `free` is `free_libc`, `static`, with no `free`, and
`stack`. A program that uses C's files declares the identity with the
functions, and an opaque type behind a `Ptr` of that identity:

```
extern files: Region;
extern File: 1 Type;
extern fopen: function (path: ref Str, mode: ref Str) -> Option(Ptr(File, files));
extern fclose: function (file: Ptr(File, files));
```

`fclose` is the `free` of `files`, and nothing allocates in it from
Luminus, so it is no instance of `Allocator`. An `extern` that returns a
pointer into one of its arguments, `strchr`, is declared returning an
offset, `Option(u64)`: no type says which cell it points into.

## 8. Errors

The writer is a language model, and what it reads back decides whether it
can repair its code. So what each error carries is part of the reference.

Every error has a code that never changes and is never used again. The first
digit is the phase: 0 syntax, 1 names and modules, 2 types, 3 holes, 4 usage,
5 recursion, 6 layout, 7 the kernel. A code that starts with 9 says nothing about the
program: it is a limit of the compiler. The table lists every code. It grows with the compiler,
and the compiler has a test that reads it. A code the language no longer
has keeps its row, marked retired, with what it was.

| Code | Error | What it shows |
|---|---|---|
| LUS0001 | syntax error | The token that was found and the tokens that could come there. |
| LUS0002 | a character that starts no token | The character. |
| LUS0003 | a string is not closed | The opening quote. A string ends on the line it starts on. |
| LUS0004 | an unknown escape in a string | The escape. |
| LUS0005 | a statement that is not allowed here | What the statement is, and whether this is the top level or a block. `pub` in a pattern below the top level is one. |
| LUS0006 | retired | Was "an import after a definition". There is no `import` (section 2.9). |
| LUS0007 | nesting is too deep | The place where the depth passes 256, and what counts as a level. |
| LUS1001 | retired | Was "a binding takes the name of a module". A module is a value, and a binding may hide one (section 2.9). |
| LUS1002 | a path from a root reaches no file | The path, the name that was not found, and the directory that was looked in: "`std` has no `vec`". |
| LUS1003 | modules form a cycle | The modules along the cycle. |
| LUS1004 | unknown name | The name, where it was looked for, and up to three names that are close to it. |
| LUS1005 | a name is not pub | The name, its module, and where it is defined. |
| LUS1006 | a forward declaration has no definition | The name. |
| LUS1007 | a name is defined twice | The name and the first definition. |
| LUS1008 | retired | Was "a module is used as a value". A module is a value (section 2.9). |
| LUS1009 | a definition and its forward declaration disagree on pub | The declaration. |
| LUS1010 | a module where a type is asked | The path: "a module has no type: bind it, or reach a field". |
| LUS1011 | a `pub` signature mentions a private name | The `pub` definition or constructor, and the private definition its type mentions: "`make` is `pub` and its type mentions `Secret`, which is not". |
| LUS1012 | a label is never mentioned | The label, and the `function`, `type` or `loop` it names. `self` or `Self` names the innermost one. |
| LUS1013 | two roots with one name, or one directory under two names | The two `--root` arguments. |
| LUS2001 | type mismatch | Both types in normal form, as they are written, implicit arguments left out, and the first argument where they differ. When the two would print the same, that argument by name on both sides: "expected `Vec(items, T = u64)`, found `Vec(items, T = Str)`". When section 3.4 was tried, the equation it could not prove, with what LUS3001 and LUS3002 show. When a scrutinee was abstracted, the entry of the context that stayed unrefined. |
| LUS2002 | cannot infer | The expected type of the hole, the unknown that stayed open, and each equation that still waits on it. For a binder left out, "cannot infer `name`; write `name = ...`". |
| LUS2003 | unreachable branch | The earlier branch that covers it. When no branch covers it and the indices rule the constructor out, the two indices that cannot be equal. |
| LUS2004 | retired | Was "ambiguous constructor". A constructor is `.name` in the type the place expects, or `Type.name` (section 2.6). |
| LUS2005 | retired | Was "cannot decide whether a constructor fits". An index equation that no rule decides is a hypothesis of the branch (section 2.6). |
| LUS2006 | universe levels form a cycle | The definitions along the cycle, each with the use that put it there. |
| LUS2007 | retired | Was "a path on a permission whose stored value is not taken apart". There are no permissions (section 2.10). |
| LUS2008 | wrong number of arguments | The explicit parameters, by name, and how many arguments came. The same for the parameters of a lambda and the fields of a tuple value. |
| LUS2009 | no binder of that name | The name, and the binders of what is called: "`name` is not a binder of `f`". |
| LUS2010 | a value that is not a function is called | Its type. |
| LUS2011 | a value has no such field | The type, and its fields when it has any, the closest first. A module shows its `pub` names: "`memory` has no `Hepa`". A `Ptr` has one field, `val`, and one level of it is implied: "`pp.val` is a `Ptr`: it has no field `f`; write `pp.val.f`". |
| LUS2012 | a block has no value, and one is expected here | The block, the `;` or the binding it ends with, and the type that is expected. The fix is to drop the `;` of the last expression, or to add an expression. |
| LUS2013 | a match on a value whose type has no constructors to look at | The type, and whether it is declared with `extern`, or what it is when it is not a declared type: a function type, `Type`. |
| LUS2014 | a constructor has no branch | The constructors that fit and have none, each as the branch to write, with its fields named. |
| LUS2015 | a u64 literal does not fit | The literal. |
| LUS2016 | an operator cannot be used here | The reason: a type or an erased argument has no statement to put the operator in front of, or `/` has something other than the literal `2` on its right. |
| LUS2017 | a declaration writes bare `Type` | The declaration: "declare the class", `0 Type`, `1 Type` or `* Type`. |
| LUS2018 | a prefix that does not fit, says nothing, or stands inside a larger type | The prefix, the type it stands on, and its class: `* Heap` does not fit, `1 Heap` and `* u64` say nothing, `Option(0 Heap)` stands inside a larger type. So are `1 function` and `* function`, a mark before `type` that a field of class `1` does not allow, `ref` or `mut` on a lend or on `0 T`, `const` on a value form, on a term of class `0`, on a cell or inside `const`, and `0` on a key. |
| LUS2019 | a class argument does not fit | The argument, its class, and the class the binder asks for: a `T: * Type` given a type that is not `*`, a `T: 1 Type` given one of class `0`. A `Ptr(T, static)` over a `T` that is not `*`. |
| LUS2020 | an entry is not written as the callee asks | The entry and the rule: "missing `name = ...`", "`base` comes before `len`", "`T` is erased; write it after `cap`", "write `name`", "leave it out", "write `.Yes`", "`new` takes its arguments by name: write `cap = 16`", "`le_trans` takes its arguments by position". |
| LUS2021 | a hole in a runtime position | The hole, and the value unification gives: "write `head` here". |
| LUS2022 | a default on a binder the call cannot leave out | The binder and its type: "`u64` runs; a value that runs is written at the call". At a call, a default that does not fit there: the binder and its value. |
| LUS2023 | a tuple type where a value is expected | The list: "a tuple value writes a runtime field as `name = value`". |
| LUS2024 | an unknown constructor | The constructor, and the constructors of the type. |
| LUS2025 | a constructor with nothing to give its type | The constructor: write `Type.name`, or declare the type of the binding. |
| LUS2026 | a catch-all that covers one constructor | The catch-all and the constructor: "`_` covers only `.None`; write `.None`", "`other` covers only `.Cons`; write `.Cons(_, _) as other`". |
| LUS2027 | a block has a value, and none is expected here | The expression, and the function or the branch that expects none. The fix is a `;`, or a `-> T` on the function. A binding of a call that has no value: the call, which "has no value". |
| LUS2028 | a closed computation without `const` | The subterm: "`crc_step(crc = 255)` depends on nothing: write `const crc_step(crc = 255)` for the checker to compute it, or give it an input". |
| LUS2029 | a `const` is stuck | The head that stopped it, and what it is: "stuck at `input`, a parameter", "stuck at `puts`, an extern with no equation", "stuck at `spin`, which may not end". |
| LUS2030 | a key given a term that is not closed | The key and the runtime variable the term mentions: "`n` is a key: give it a constant". For an instance, the instances of that type in scope: "`ord` is a key: give it an instance, `ord = ord.of_u64`". |
| LUS2031 | a declared or top-level value of class `1` | The declaration or the definition, and its type. Each mention would be a fresh resource from nothing; a module that hands out a resource writes a function. |
| LUS3001 | an arithmetic hole fails | The goal in normal form, the hypotheses that were read, by name, or by origin when they have none ("the proof of `i < n` bound by `_` at line N", the equation of a branch), and the counterexample: a number for each atom. |
| LUS3002 | an equality hole fails | The two normal forms, the first place where they differ, and the hypotheses that were read, by name or by origin. When the place is an argument that something depends on (section 3.2), the message says so. |
| LUS3003 | `NoSize` fails | The field that has a size, or the two constructors whose results unify or may unify. |
| LUS3004 | retired | Was "cannot infer the measure". A recursion that no rule proves to end is LUS5005. |
| LUS4001 | usage of `name` does not match its type | The path (`vector.buf`), the class of its type, the count that was found, and the branch or exit where it differs, with its line. |
| LUS4002 | an erased definition is used at runtime | The definition, and the first thing in it that only works erased. For a `0 function` declaration, the parameter or result that has a size, or that it has no address when it is used as a value. |
| LUS4003 | a runtime match on an erased value | The value, its type and its class, and what the type gives to look at: its constructors, or the field that is not of class `0`. |
| LUS4004 | a lambda or a local function captures a runtime variable | The variable and where the lambda mentions it. Runtime context goes in as explicit state (section 4.5). |
| LUS4005 | a read of a cell that is not full | The path, and where it was emptied: "`x` is uninit since line 12, where it was moved". A write to a field of a record cell whose content is `.Uninit` is refused the same way. |
| LUS4006 | a cell that cannot die | The cell and what it holds, at `}` or at `free`: "`x` holds a `Vec`: it cannot be dropped", "cannot be freed". |
| LUS4007 | a write that breaks a later field | The field whose type mentions the one written: "`buf_ok` depends on `buf`: take `vector` apart". |
| LUS4008 | two indices neither equal nor apart | The two paths, the write, and the side that fails with its counterexample: "`buf[i]` may be `buf[j]`, written at line 8: neither `i = j` nor `i ≠ j` is known". |
| LUS4009 | a lend at a call does not match the parameter | The argument and the parameter: a `ref` or a `mut` missing, wrong or extra. Or the two lends of one cell in one call, a `mut` or a move beside another lend. |
| LUS4010 | a reader is written, moved out of, or consumed | The reader and what was done to it: "`p` is a reader: it cannot be written", "cannot be moved out of", "cannot be consumed". |
| LUS4011 | a `mut` leaves with a content it did not promise | The parameter: "`p` leaves with a `T`: it promised a `U`", or "the content of `m`'s cell is not known here: state it in the result". |
| LUS4012 | a cell is used while it is lent | The cell, what was done to it, the lend and its next use: "`buf` is lent to `r`, still used at line N". At `free` or `}`: "`buf` is lent: `r`, left at line N, is still alive". |
| LUS4013 | a stack address or a lend of a local leaves its frame | The `Ptr(T, stack)` or the lend, the local, and where it goes: a field, a result, a loop state, a tail call. |
| LUS4014 | `alloca` inside a loop body | The `alloca` and the loop. |
| LUS4015 | a lend of something that is not a cell of the right kind | The lend and what it stands on: a call, a literal or an operator ("a lend needs an owner"), a value of class `0`, `ref` of a `ref`, `mut` of a `mut`, `mut` of a reader ("`r` is a reader"). |
| LUS4016 | the `U` of a `mut` does not fit the cell | The two types, and where their layouts differ: "`U` does not fit the cell of `T`". |
| LUS5001 | recursion is not structural | The call. The message says to write a `fuel`, or to write a `loop`. |
| LUS5002 | a call to a loop is not in tail position | The call, and what runs after it. Inside a lambda, `self` is the loop: a label on the enclosing `function` reaches it. |
| LUS5003 | something that may not end is in an erased position | The `unbounded` loop it comes from. |
| LUS5004 | a type mentions itself where it is not strictly positive | The field, the occurrence, and the function type or the former that puts it there. |
| LUS5005 | cannot prove that it ends | What was tried: the parameters for structural recursion, then each measure of section 2.14 with the counterexample of the best one. And the two ways out: write a `fuel`, or `unbounded` on a loop. |
| LUS6001 | a `0 function` written to run handles a value with a size | The parameter or result, and why its type has a size. |
| LUS6002 | a runtime binder has no layout | The erased value the type is stuck on, or the length that runs: "`[u64; nat(count)]` has no layout here: `count` runs; allocate it". |
| LUS6003 | retired | Was "a recursive call needs a new lambda type at every turn". A lambda captures no runtime variable (section 2.5). |
| LUS6004 | a definition calls itself at a larger type | The call, and the two instances, with their `Type` arguments and keys: the one being built and the larger one it asks for. |
| LUS6005 | `main` has the wrong type | Its type, and the one it has to have: `function (host: ref Host)`, with no value. |
| LUS6006 | an `extern` symbol has two C types | The two declarations, or the two instances of one generic `extern`, and the C types each gives the symbol. A `0 function` and an instruction of the backend's table are no symbols. |
| LUS6007 | retired | Was "a function value with captures is stored or returned". A function value is a code address (section 5). |
| LUS7001 | the kernel refuses a definition the checker accepted | The definition, the term the kernel stopped at, and why, in one sentence. The program is not wrong: this is a bug in the compiler, and the message says so and asks for the file. |
| LUS9001 | this compiler cannot check this yet | What is not built. The row goes away when the compiler is complete. |
| LUS9002 | a term is too deep for the checker | The definition. The checker stops at a depth of 10,000 and never overflows its stack. |
| LUS9003 | an error inside the compiler | The definition, and what the compiler found wrong in its own data. It is a defect of the compiler. |
| LUS9004 | `ref const` of this content has no emitter yet | The `ref const e`. Only a string literal is emitted. |
| LUS9005 | the evaluation of a `const` was cut short | The `const`, and the limit: 10,000,000 steps. |
| LUS9006 | a content split more than eight times | The goal, and the indices whose equality was not decided. Eight splits are a limit of the compiler; a lemma, or a test that decides the indices, removes the split. |

A failed hole also says what asked for it: the program wrote `_`, an operator
left it (with the operator), a loop owes the decrease of its measure, or the
checker tried a cast of 3.4.

**What a run reports.** Every syntax error of every file. A file with a
syntax error is not checked further, and neither is a module that imports
it. In a module that is checked, each top-level definition gives at most one
error, the first one in it: what follows a first error in a body is mostly
its echo. A definition that failed keeps its declared type, so the ones that
mention it are still checked. With no declared type they are not, and the
run lists them as not checked. A module that imports a file with a syntax
error, a module that was not found, or a module on a cycle, is listed the
same way: `not checked: NAME (imports NAME)` in the text form, and an object
`{"not_checked": NAME, "because": NAME}` after the errors in the JSON form.
A definition is `not checked: MODULE.NAME (mentions NAME)`, with the first
name it mentions that has no type, and the same object. Errors come in the order of the modules, a
module after the ones it imports and ties by path, and inside a module by
position. The same source gives the same bytes. The exit status is not zero
when there is any error. The kernel (LUS7001) runs only on a run with no
other error: it checks the program that would be compiled, and a run with an
error compiles nothing.

**Structured form.** `lus check --format json` writes one JSON object for
each error, one on each line, with the same content as the text. Here it is
for the loop of 2.14 with `mid` written where `mid + 1` is, on one line in
the real output:

```
{"code": "LUS3001",
 "error": "an arithmetic hole fails",
 "file": "examples/binary_search.lus",
 "start": {"line": 75, "column": 26, "offset": 3601},
 "end": {"line": 75, "column": 62, "offset": 3637},
 "message": "the measure does not go down",
 "data": {"asked_by": "measure",
          "goal": "Lt(sub(nat(upper), nat(mid)), sub(nat(upper), nat(lower)))",
          "hypotheses": ["nonempty", "upper_ok"],
          "counterexample": {"nat(lower)": "0", "nat(upper)": "1", "nat(mid)": "0"}},
 "notes": []}
```

Lines and columns start at 1, a column counts bytes, and `offset` counts
bytes from 0. `data` has one field for each thing the table lists for that
code. A number that may pass `2^53` is a string. `notes` are further
positions, each with `file`, `start`, `end` and `message`: the earlier branch,
the path that reaches a module, the `unbounded` loop.
