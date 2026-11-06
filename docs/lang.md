# Luminus

A small dependently typed language with linear resources and zero-cost proofs.
This file is the reference. The `std/` folder holds the standard library and
`examples/` holds whole programs, all `.lus` files; the reference points to
them instead of repeating their code. The reasons behind the rules are in
`rationale.md`, under the same section numbers.

A code block marked `lus` is a whole file. It checks as it stands, but for
each line a comment marks `error:`, which gives the code the checker reports
there. Any other code block is a piece of a file, or no source at all. A
`public` definition in one is shown from `std/` or `examples/` as that file
writes it, and `..` or `...` stands for what is left out.

## 0. Principle

Two layers, and only the first is the language:

- **Core**: what the checker knows. Quantitative type theory (QTT) with four
  classes, `free`, `linear`, `tracked` and `ghost` (section 1.1), inductive types,
  `match`, blocks, definitions. Nothing here has runtime meaning beyond
  "call a function" and "build or take apart an inductive value".
- **Assumed**: everything that touches the machine (memory, effects,
  threads, machine integers) enters as a name with a type and no body,
  `external name: T;`. The type is what the checker assumes about it, and it
  also says what exists when the program runs (section 2.2). Memory is a
  library. An address is a value, a `Pointer(T)`. The right to use it is a
  token, an `Access` or an `Allocation`, which the checker counts and the program
  does not run (sections 2.10 and 4.6). The checker reads from the types of
  the externs that a read asks an access of the cell, a write the whole
  access, and `deallocate` the access, `.Uninitialized`, with the `Allocation`.

The `external` declarations are the trust boundary of a program. Everything
else in the source is checked. Each `external` of memory and of concurrency in
the library is a lemma proved in the model, in `model/`, and `model/README.md`
lists the pairs and says where a lemma states less than its `external`.

The checker is trusted too, and it is more than the rules of section 1. Its
trusted parts are named here: closed `Natural` values computed in binary
and a repeat of a closed count read by its count (section 2.11), the equations of the externs of `machine.lus` on literals
(2.15), the backend's table of instructions (section 5), and five forms of
memory and of proof that are built into it:

- the cell of a local: a binder that gives an address, the whole access of
  its cell and a frame mark, of the built-in type `Frame(at)`, and takes the
  access and the mark back where the cell ends (2.10);
- the address of a field: from the `Pointer` of a record to the `Pointer` of one of
  its fields (2.10);
- cutting the access of a record by field, and mending it, with its shell
  (2.10);
- the two sorts of decided arithmetic, with the checker of their
  certificates (3.1);
- `depth`, `Splits`, `Objective` and `NoMask`, judgments on a type (3.6,
  3.7, 3.8, 4.8).

Everything else about memory is an `external`. What is trusted of bytes is
`layout` of the prelude, the layout of a type as data, which the checker
computes by section 5 and the backend compares with its own, with its law
`layout_apart` of `bytes.lus`, that the parts of a layout lie apart, and `rep`, a value seen
through it (2.10, 3.5, 5); `low_byte` of `bytes.lus`, the lowest byte of a
number, and `from_numbers` and `address_as`, a scalar named by its bytes,
with their laws, and `from_to_bytes` (3.5); `held` and `held_bounded`, that
a value in hand is filled and has every address bounded (2.10, 3.1, 3.5);
the order of bytes; what LLVM says of `load`,
`store`, `memcpy` and `freeze`; and IEEE-754 (2.10).

A search that only proposes, such as the one that finds a certificate, an
equality proof or a token, is not trusted: what it proposes is checked.

**Safety only.** What the checker proves of a program is that nothing it
runs goes wrong: no read out of bounds, no overflow, no token lost or used
twice. It proves no liveness: not that an `unbounded` loop ends (section
2.8), not that a wait comes back, that a task ends or a server answers, that
no two threads or tasks wait on each other, or that a cancel is delivered. A
wait on another agent asks the thread's `Blocking` (section 4.2), so a
signature says where a program may wait forever, and nothing says that it
will not.

## 1. Core theory

### 1.1 Classes

Every type has a class: `free`, `linear`, `tracked` or `ghost`. A class is
two answers.
Is a value of the type **in the program**: does it have bytes or code when
the program runs? Is it **used once**: is it counted, with a count that has
to be 1?

| Class | In the program | Used once | A value of it |
|---|---|---|---|
| `free` | yes | no | Is copied: used any number of times, including zero. |
| `linear` | yes | yes | Is used exactly once. |
| `tracked` | no | yes | Is used exactly once, and is never present at runtime. |
| `ghost` | no | no | Exists only for the checker. |
| `proposition` | no | no | Exists only for the checker, and is the same value as every other of its type. |

A value of a type of class `tracked` is a **token**. What is of class `ghost` is
**erased**. A type of class `proposition` is a **proposition**, and a value of it is a
**proof**: it is erased, held and counted as a value of class `ghost` is, and
two proofs of one proposition are one value (section 1.5).

The class comes from the type (rule 2 of 1.3): `u64` and `Pointer(u64)` are `free`,
a `ArrayList` and a `Thread(R)` are `linear`, `Access`, `Allocation` and `Heap` are
`tracked`, `Natural` and every proof are `ghost`. A variable is **held** at the
class of its type wherever it is bound: a parameter, a constructor field, a
binding, a loop state, a scrutinee, a pattern variable, a lambda parameter.
A mark on a binder holds it at another class (section 1.2). So the types of
a signature say what exists when the program runs:

```
function (T: free Type, vector: Pointer(ArrayList(T = T)), held: ghost ArrayList(T = T),
          read: Access(vector, held, part = _), index: u64)
```

takes two things at runtime, `vector` and `index`, and one token, `read`.

**Counting.** The checker counts the uses of each variable in a body and
compares the count with the class the variable is held at. A use stands in a
position, and a position **runs**, **is tracked** or **is erased**:

- It runs where the value is in the program: an argument for a binder held
  at `free` or `linear`, a field in the program of a value in the program, a
  scrutinee in the program.
- It is tracked where the value is counted and is not in the program: an
  argument for a binder held `tracked`, a field or a scrutinee held so. A
  value held at `linear` that is given to a binder held `tracked` is used there,
  once.
- It is erased where nothing is counted: inside a type, an argument for a
  binder held at `ghost`, the value of a binding written `ghost`, the body of an
  erased function (section 1.2), a lambda where an erased value is expected
  (section 2.5). The body of a lambda for a tracked function type is no such
  position: it is tracked wherever the lambda stands (section 2.5). Every
  binder that a term in an erased position brings, a parameter of a lambda
  there among them, is held at `ghost`: nothing there runs, so a call through
  such a parameter is a call through a function value held at `ghost` (rule 6
  of 1.3).

A count is 0, 1 or `*`, many. It is the checker's, and no program writes
it. A use in an erased position counts 0. A use in a position that runs or is
tracked counts 1. A variable that flows into a binder held at `free` is
counted `*` there (section 2.7). The result of a function is no binder: a use as the
result counts 1 whatever its class, and so does a use as a field of the
tuple written as the result (section 1.2). Counts add across the body and
multiply by the position:

```
 +  | 0  1  *          x  | 0  1  *
 0  | 0  1  *          0  | 0  0  0
 1  | 1  *  *          1  | 0  1  *
 *  | *  *  *          *  | 0  *  *
```

A variable held at `free` satisfies any count. One held at `linear` or `tracked`
must reach exactly 1. One held at `ghost` must stay at 0. Not used, used twice
and branches that disagree are one error (LUS4001): "usage of `vector` does
not match its type, which is used once". A name that holds a record is
counted field by field (section 2.10), so the error may name a path,
`vector.buffer`.

The class is also what a read of a cell does to its content: a read of a `free`
copies, and a read of a `linear` moves the value out and leaves the cell
`.Uninitialized` (section 2.10).

**Known by the checker.** The class says whether a value is in the program
and whether it is counted. When the value is known is another axis. `ghost` is
not compile-time evaluation: an erased value may depend on the input of the
program, as the `items` of a `ArrayList` are whatever the program pushed. `constant
e` is computed by the checker, and a key, `name: const T`, is closed at
every call (section 2.15):

| | Class | Known by the checker | Example |
|---|---|---|---|
| a constant | `free` | yes | `limit: u64 = 4096;`, `constant crc_step(crc = 255)` |
| an erased value | `ghost` | no | the `items` of a `ArrayList` |
| a token | `tracked` | no | a `Heap` |
| a resource | `linear` | no | a `Thread(R)` |
| a key | the class of its type | in the body; erased at the call | `n: constant u64`, `ord: constant Ord(T)` |

### 1.2 Where marks are written

Marks are inferred nowhere. A binding held at `linear` or `tracked` that nothing
uses is the usage error of 1.1, at the binding.

A mark is a reserved word, `free`, `linear`, `ghost` or `tracked`: the
name of the class it states. It is written as a prefix of a type, and only
where the type does not already say what is meant. It stands before any type
expression, a name, a call, a tuple type or a block: `width: ghost { match
wide { .Yes { u64 } .No { u32 } } }`. Before the type of a binder it says how
the binder holds the value:

- `ghost`: the binder only mentions the value. It is a variable the checker
  reasons about, which is neither in the program nor counted: `held: ghost ArrayList(T
  = T)` in a signature, `x: ghost Option(Thread(R)) = e;` on a binding. On a
  `ghost type` whose fields may be used once it says that the binder holds no
  token wherever it stands, in a value held `tracked` too: `rest: ghost
  List(Entry)` in a proposition about a list of tokens (section 2.4). The
  fields are read at the type as it is applied: `List(Entry)` and `List(T)`
  with `T: Type` may hold a token, and `List(u64)` holds none, so `ghost` on it
  says nothing.
- `tracked`: the binder owns the value out of the program. The value is
  counted and has no bytes. It is written on a type of class `linear`, `made:
  tracked Option(Access(at, value))`; on a `ghost type` whose fields may be used
  once, `nodes: tracked List(Entry)`; and on a type whose class is not
  known. The fields of a value held so are held as section 2.4 says. A
  value held at `linear` that is given to such a binder is used by it, once.
- `linear`: the binder uses a copyable value once. It is written on a type of
  class `free`. On a type whose class is not known, `x: linear T` with `T: Type`, it
  is accepted and checked at each instance: there `T` has to be of class `free`
  or `linear`, as an argument for `T: linear Type` has, or the call is LUS2019. On a
  type known to be used once it is an error, whatever its class
  (LUS2018): no instance of such a type is of class `free` (rule 2 of 1.3).

A mark on a type whose class is not known is read at each instance. Inside
the generic body the type counts as `linear` (rule 2 of 1.3), and the binder is
held as its mark says. At an instance where the type is of class `ghost`, the
binder holds a fact, and nothing is counted: `held: tracked match
Writes(order) { .Yes { Q } .No { Unit } }` of `fence` owns a `Q` where the
order releases, and holds a `Unit` where it does not (section 4.10). At an
instance where the type is of class `free`, a binder written `tracked` holds the
value at `ghost`: it only mentions it, and nothing is counted, since a copyable
value has nothing to count. The class of `T: tracked Type` and of `T: linear
Type` is "counts as", and not known. So `tracked` on the first and `linear` on
the second are accepted, and read at the instance: the table below calls a
mark an error only for a class that is known. A binder
whose type is `Unit` there is left out of the call, and a field of a result
whose type is `Unit` there is not given: the checker builds the one value of
`Unit` (section 2.3).

A mark that changes nothing is an error: `tracked Heap`, `free u64`, `ghost Natural`,
`ghost List(u64)`, and `tracked u64`, where the message says to write `ghost u64`. So is a mark the
type cannot have: `free Heap`, `linear Heap`. Both are LUS2018.

In a `tracked type` and in a tracked function, `ghost` on a binder of a type of
class `free` is allowed. The binder is held at `ghost` with the mark and without it
(section 2.4). With the mark it is declared `ghost`, so a call leaves it out and
unification finds it, where without the mark the call names it (section
2.3).

A mark stands at the head of the type of a binder. Inside a larger type it
is an error: `Option(ghost Thread(R))` is written `ghost Option(Thread(R))`. At the
head of a result `ghost` and `tracked` are errors too: `ghost function` and `tracked
function` say that. A field of a result tuple takes a mark as any binder
does.

The fields of the tuple written as the result of a function, the value its
body ends in at an exit, stand where the result stands. The result leaves the function, and what it holds is the
caller's, at the class of the result (section 4.4). So a field in the
program counts 1 there, as the result does, whatever its class:
`function (v: linear u64) -> (out: u64) { (out = v) }` uses `v` once, as
`function (v: linear u64) -> u64 { v }` does. A field of class `ghost` is erased
there, a `tracked` one is counted once, and the fields of the result of a
tracked function are held as below. A loop is a function (section 2.14), and
a tuple it exits with is its result. Any other value built in the body holds
its fields at their classes, a constructor or a tuple inside the result
too: `function (v: linear u64) -> Option(u64) { .Some(value = v) }` copies `v`
into a field held at `free`, and uses it more than once (LUS4001).

A mark before `Type`, `type` or `function` is not a mark of a binder. It
selects a set of types (rule 2 of 1.3), states the class of a `type`
(section 2.4), or states the kind of a function (below). `proposition` is written
before `Type` and `type` only: a proposition is a type, and a binder holds a proof
as the class of its type says, so `proposition` on a binder is LUS2018.

| Mark | On | Result |
|---|---|---|
| `ghost` | a type of class `free`, `linear` or `tracked`, or of a class not known, at the head of a binder's type | the binder only mentions the value, at every instance |
| `ghost` | a `ghost type` whose fields, as it is applied, may be used once | the binder only mentions the value, in a value held `tracked` too |
| `ghost` | any other type of class `ghost`: `Natural`, a proposition, `List(u64)` | error: it says nothing |
| `ghost` | `constant T` | error: a key is erased at the call already (section 2.15) |
| `tracked` | a type of class `linear`; a `ghost type` whose fields may be used once | the binder owns the value out of the program |
| `tracked` | a type of a class not known, `T: tracked Type` included | the same, read at each instance: where the type is of class `ghost` there, the binder holds a fact, and where it is of class `free` it only mentions the value |
| `tracked` | a type of class `free` | error: write `ghost` |
| `tracked` | a type of class `tracked`, any other type of class `ghost` | error: it says nothing |
| `linear` | a type of class `free` | a copyable value used once |
| `linear` | a type of a class not known, `T: linear Type` included, and not known to be used once | accepted, and checked at each instance |
| `linear` | a type of class `linear`, or known to be used once | error: it says nothing |
| `linear` | a type of class `tracked` or `ghost` | error: the type is not in the program |
| `free` | any type | error: a type is `free` by itself or cannot be |
| `ghost`, `linear`, `tracked`, `free` | `Type` | a set of types (rule 2 of 1.3) |
| `ghost`, `linear`, `tracked`, `free` | `type` | a stated class (section 2.4) |
| `proposition` | `Type` | the propositions (rule 4 of 1.3) |
| `proposition` | `type` | a proposition, of class `proposition` (section 1.1) |
| `proposition` | anything else | error: a binder holds a proof as its type says |
| `ghost`, `tracked` | `function` | an erased function, a tracked function |
| `linear`, `free` | `function` | error: a function that runs writes no mark, and no function is used once |

**Three kinds of function.** A binder is **declared** of the class its type
and its mark give: `at: Pointer(T)` is declared `free`, and `held: ghost ArrayList(T = T)` is
declared `ghost`. A function is erased, is tracked, or runs:

- It **is erased** when it is written `ghost function`, when its result is a
  type, or when its result is of class `ghost` and no binder is declared of a
  type known to be used once (rule 2 of 1.3): a type of class `linear` or
  `tracked` whatever its variables stand for, or a type with a field that
  is one, as `(a: T, access: Access(at, value))` is. A function whose result
  is a type is a type former (section 2.5): no code makes a type, so it is
  erased whatever its binders are, as a `type` is whatever its value
  parameters are (section 2.3). `Read = function (state: Holder) -> Type`
  with `Holder` used once only mentions `state`. A binder of a class not known, `a: T`
  with `T: Type`, does not make it run: `symmetry` of the prelude, `function (T:
  Type = _, a: T = _, b: T = _, eq: Equal(a, b)) -> Equal(b, a)`, is erased. An erased
  function counts nothing: every binder is held at `ghost`, whatever its type.
  `function (a: u64, b: u64, same: Equal(natural(a), natural(b))) -> Equal(a, b)`, the
  type of `equal_naturals_give_equal_unsigned` at `u64`, writes no mark on `a` and `b`. A binder of a type
  known to be used once in a `ghost function` writes its `ghost` (LUS2018). `ghost
  function` on a function that its result erases already is an error too
  (LUS2018).
- It **is tracked** when it is written `tracked function`. A tracked
  function emits no code and counts its tokens. Its binders, and the fields
  of its result, are held as the fields of a value held `tracked` are
  (section 2.4), with no mark: one declared `free` is held at `ghost`, and one
  declared `linear` or `tracked` is held `tracked`. Every binder of its body is
  held the same way: a binding, a variable of a pattern, a state of a loop.
  Nothing in its body runs (rule 6 of 1.3). It admits any `match` (rule 5
  of 1.3), and it ends (section 2.8).
- Otherwise it **runs**. So does a function whose result is a fact and that
  has a binder declared of a type known to be used once, and a function
  whose result is of a class not known, a bare `T` with `T: Type`, which
  counts as `linear`: `ghost function` is how such a function is erased, as `nth`
  is.

A definition that may not end runs, whatever its result, and so does a
binding whose value may not end, whatever its class (section 2.8).

An erased function is mentioned in erased positions only. A mention in a
position that runs or is tracked is reported at the mention (LUS4002).

### 1.3 Rules

1. **Types only see the erased fragment.** Every occurrence inside a type
   counts 0. A value used once may appear in a type without being used; that
   occurrence is its "erased shadow": `ArrayList(with_last(items, item))` mentions the
   `item` that was moved into the vector. In such a position a mark on a
   variable's type is not looked at: `ghost u64` and `u64` are not told apart,
   `Equal(item, x)` with `item: ghost u64` and `x: u64` is well typed, and a hole
   there infers `u64`. Building a value in an erased position counts its
   arguments 0: `.Some(value = thread)` at `ghost Option(Thread(R))` does not
   use `thread`. A mark is looked at where a value has to exist, an argument
   in the program, a field in the program, a layout: `item < x` with `item:
   ghost u64` is an error at `item`.

   A local is its value in an erased position, and a local with an address
   is the content of its cell there (section 2.10).
2. **Every type has a class.** The class is a property of a type, not of a
   binder.

   - A declared type or former writes its class in the place of `Type`
     (section 2.2).
   - A `type` has the class its fields give, unless a mark before `type`
     states it (section 2.4), and a tuple type the same (section 2.13). It
     is used once when a field is. It is in the program when a field is, or
     when it is used once and needs a tag: more than one constructor whose
     result types unify (section 3.3).
   - A function type is `free` when the function runs, and `ghost` when it is
     erased or tracked (section 2.5).
   - `Type` is `ghost`. A definition that returns a type gives the class of what
     it returns.
   - A type variable has the class its sort says: `T: free Type` is `free` and `T:
     ghost Type` is `ghost`. `T: linear Type` counts as `linear`, `T: tracked Type` counts as
     `tracked`, and `T: Type` is not known and counts as `linear`.
   - An application whose head is a variable has the class of the sort that
     ends the variable's type: `less(a, b)` is `ghost` with `less: function (a:
     T, b: T) -> ghost Type`, and counts as `linear` with `-> Type`. So has an
     application whose head is a projection that does not reduce, by the
     sort that ends the type of the field: `algebra.Valid(value)` is `ghost`
     with `Valid: function (a: M) -> ghost Type` (section 4.9).
   - A projection that does not reduce, to a field whose type is a marked
     sort, has the class that sort says, as a type variable has:
     `A.Instance` with `Instance: ghost Type` is `ghost`, and `A.Owned(instance, buffer,
     1)`, an application of one, counts as `tracked` with `Owned: function
     (…) -> tracked Type` (section 4.7).
   - A call of a definition that does not reduce has the class of the sort
     that its definition declares, as an application of a variable has. A
     sort `ghost Type` or `free Type` gives that class: `Fits(operation, a, b)` with `->
     ghost Type` is `ghost` (section 2.11). A sort `linear Type` or `tracked Type` gives
     "counts as", as it does on a variable: `TurnOf(at, id, rule, value,
     w)` with `-> tracked Type` counts as `tracked` (section 4.10). A call
     of a definition declared `-> Type` counts as `linear`. This rule comes
     before the next one: a call that unfolds to a `match` that does not
     reduce has the class of the sort its definition declares, and not the
     class that the branches of the `match` share.
   - A `match` that does not reduce has the class that its branches share:
     `match Writes(order) { .No { Releases(released, thread) } .Yes { Unit } }`
     is `ghost`. Where its branches differ it counts as `linear`. A branch that is
     the same `match` again, as in a definition that calls itself, is read
     at the class the other branches share.
   - Any other projection that does not reduce counts as `linear`. What is not
     known counts as `linear`.
   - The class of a type is **known** when these rules give it whatever its
     type variables stand for: `Pointer(T)` is `free` and `Access(at, value)` is
     `tracked` at every `T`. Where a rule says "counts as", the class is not
     known: it is the class a generic body is checked at, and an instance
     may have another. So `T`, `Option(T)` and `Family(from)` are of a class
     not known, with `T: Type`, `T: linear Type` or `T: tracked Type` and
     `Family` a parameter.
   - A type is **known to be used once** when these rules give that it is
     used once whatever its type variables stand for: its class is known to
     be `linear` or `tracked`, or a field of it is of such a type. Its own class
     may be not known: `(a: T, access: Access(at, value))` with `T: Type`
     is `linear` where `T` is in the program and `tracked` where it is not, and
     it holds a token at every `T`. Such a type counts as `linear`. No instance
     of it is of class `free`, so the mark `linear` on it says nothing (section
     1.2).
   - A type that counts as `tracked`, `P` with `P: tracked Type` or a field
     `O.Right` whose sort is `tracked Type`, is read as one known to be used
     once wherever a binder or a result makes an action or a kind of
     function (rule 6, section 1.2): what it holds is counted as a token at
     every instance. So `pass: function (right: Right) -> (right)` takes a
     value used once, and a call through it is an action.
   - The classes of `Pointer(T)` and `Array(T, n)` are in section 2.10, and
     those of the tokens of the library in sections 4.2 and 4.6.

   The class of an applied type is computed after substitution:
   `Option(u64)` is `free`, `Option(Thread(R))` is `linear`, `Option(NaturalLess(a, b))` is
   `ghost`. `Option(Access(at, value))` is `linear`: it is used once, and its two
   constructors need a tag. Held `tracked` it has none (section 2.4). There
   are no class variables. A generic body is checked at the class its sorts
   give, and an instance is not counted again; what an instance erases is in
   section 5.

   A mark on `Type` selects types. `free Type` is the types of class `free`. `linear
   Type` is the types of class `linear` or `free`: the types in the program.
   `tracked Type` is the types of class `tracked` or `ghost`: the types that are
   not. `ghost Type` is the types of class `ghost`, and `Type` is every type.
   `proposition Type` is the propositions (rule 4). A proposition is held and counted as a type
   of class `ghost` is, so it is a member of `ghost Type` and of `tracked Type` too,
   and a variable `P: proposition Type` is of class `ghost`. An
   argument for a binder of a marked sort must have a class the sort holds,
   and that is checked at each call (LUS2019): `array_list.get` leaves the element
   it reads in its cell, so it takes `T: free Type`, and at `T = Thread(R)` it
   fails at the call. `memory.allocate` makes a cell of a `T`, so it takes `T:
   linear Type`, and a cell of a type that is not in the program is refused where
   it is asked. `P: tracked Type` says that a `P` has no bytes: the content
   of an invariant is one (section 4.8).

   Where a sort is expected, a `match` is checked branch by branch: each
   branch is checked against that sort. So is the body of a former that
   declares its sort, `-> tracked Type { match rule(value) { ... } }`, and a
   `match` written as the argument for a binder of a marked sort. A branch
   whose class the sort does not hold is LUS2019.
3. **Types are erased.** `Type` has class `ghost`, so every binder of type
   `Type` is erased. No type descriptors at runtime, no `match` on a `Type`.
   Generic code is compiled by monomorphization (section 5). A function may
   return a `Type`; it is then only usable in type positions.
4. **Proofs are values of propositions.** A proposition is a type of class `proposition`: a
   `proposition type`, a call of a former that declares `-> proposition Type`, `Equal`, a
   function type whose result is a proposition, and a tuple of propositions. A proof is
   a value of a proposition, always erased. A proof is a **fact**, and so is a
   value of class `ghost` of a type that states something without being a
   proposition, as an `Accessible` does: the checker computes with it (section 2.14).
   A `match` on a proof of a proposition of more than one constructor gives a
   proof, or refutes with no branch: which constructor proved a proposition is
   no data. A proposition of at most one constructor, whose fields are propositions
   that do not name it, is taken apart wherever any value is expected:
   `Empty` refutes. A proposition of one constructor with a field that is no
   proposition is taken apart only where a proof is expected. A field of a proof
   is read only where its type is a proposition, in a type too: two proofs are
   one value, and their fields would be one. Data taken out of a proof is
   LUS2045.

   What is a proposition and what is `ghost` follows one test: a statement
   about values, `LessOrEqual`, `Sorted`, `Reach`, `Aligned`, is a
   proposition; a thing a proof or a measure computes with, `Path`,
   `Accessible`, a ghost list, is `ghost`. A function that computes data from
   which rule proved a proposition is refused, and takes a `ghost` type
   instead, as `Path` stands beside `Reach`. In `std/` the propositions are
   `Equal`, `Empty`, `Not`, `Or`, the orders of each number and so `Less` and
   `LessOrEqual` at every instance, and the facts of `atomic.lus` such as
   `ViewLessOrEqual`. `Accessible`, `Decision`, `Comparison`, `MemoryOrder`
   and ghost data such as `List` and `Natural` are no propositions.

   `NaturalLessOrEqual` is a function by recursion on its two numbers, with
   no index: `NaturalLessOrEqual(.Zero, n)` is `Unit`,
   `NaturalLessOrEqual(.Successor(m), .Zero)` is `Empty`, and
   `NaturalLessOrEqual(.Successor(m), .Successor(n))` is
   `NaturalLessOrEqual(m, n)`. `NaturalLess(m, n)` is
   `NaturalLessOrEqual(.Successor(m), n)`. So a `match` on a proof of it is
   never restricted, and what took a lemma on the constructors, that two
   successors are in order where their predecessors are, is conversion. 3.1
   reads its call before it unfolds (section 3.1). A call of a lemma about it
   names its numbers, since a proof of `Unit` says nothing of them.

   **What a proposition holds.** A proposition is objective by its sort
   (section 3.8), so what it holds has to be. Each field of every
   constructor of a `proposition type` is one of these:

   - a proposition;
   - a value that the indices of the constructor's result fix: the field
     stands in them as a variable, or under constructors only, as `k`
     stands in `Self(from, .Successor(k))` of `Reach` (section 2.4);
   - a value of an objective type (section 3.8), judged under the
     parameters and the fields before it.

   A field whose type is a type parameter that the indices do not fix,
   `value: T`, is objective where the former has a parameter `objective:
   Objective(T) = _`, a fact in scope at the declaration. Its default `_`
   makes a call leave it out and the checker decide it at the `T` of the
   use (section 2.3). So an existential `Exists(T, objective, P)` with a
   witness of `T` asks `Objective(T)` where it is written, and `Sorted` over any `T`, whose items its indices fix, asks
   nothing. Any other field is an error at the declaration (LUS2047), which
   says what to write: a `ghost type`, whose values are not objective by
   their sort; the fact stated about the view value, with its `In(v)` held
   beside it and not in the proposition; or, for a type parameter, the
   parameter `objective: Objective(T) = _`. So `Squash(Access(at, value))` is
   refused: taken apart twice, it would give the token twice.

   No fact of a thread is a proposition: `In`, `Acquires` and `Releases`
   are `ghost`, and `Seen`, `Turn` and `Access` are `tracked` (section
   4.10). Reduction never changes a type of `proposition Type` into one of
   another sort, and no former makes a proposition of what is not
   objective. An `external` declared `-> proposition Type` promises that its
   propositions are objective, at the trust boundary.
5. **Matching with nothing to look at.** In an erased position, and in a
   tracked function, any `match` is allowed. In a function that runs, a
   `match` on a value that is not in the program, erased or held `tracked`,
   is allowed only when at most one constructor fits its type by the rules
   of section 2.6 (LUS4003 otherwise). None fitting is the refutation: the
   `match` has no branch, looks at nothing and compiles to nothing, as `nth`
   refutes `NaturalLess(n, zero)`. One fitting binds its fields, none of which is in
   the program, and is no instruction: it compiles to the branch body. On an
   erased value it is no use of the value it looks at; on a value held
   `tracked` it is the one use of it. A type with one constructor whose
   fields are all `ghost` (a subsingleton) is the common case, as `Accessible` is. A
   type with several constructors is
   taken apart where its indices leave one: the program first learns which
   one from a test that runs. In `pop` of `chain.lus` the head of the chain
   is matched, and under `.Some` the index of `Holds` leaves `.Prepend` alone.
   A value held `tracked` has no tag: `Option(Access(at, value))`
   held so is taken apart, in a function that runs, only where one
   constructor is left. A value in the program whose type has no tag is
   taken apart the same way, only where at most one constructor fits: a
   type of no size, and a type of several constructors whose indices leave
   one at each instance (section 3.3), whose bytes tell no constructor
   (section 5). A type of several constructors of which every one but one
   is never built, as `Result((host: Host(_)), Exited)`, has nothing to tell
   apart: its value is that one, and the `match` is its branch (section 5).
   Any other `match` on a value in the program is a jump on its tag and a
   use of it, whatever its constructors (section 2.6). A `match` on an
   address reads the tag in the cell: its scrutinee, the value the cell
   holds, is erased, and is taken apart whatever its constructors (section
   2.6).
6. **An action is not a term.** A function type **takes or gives a value
   used once** when the function runs or is tracked and a binder or the
   result is declared of a type known to be used once (rule 2). A binder
   declared `tracked`, `x: tracked T`, is one whatever `T` is, `T: Type`
   included: the mark says that it is used once. A
   definition is an **action** when its type is such a type, or when its
   body mentions an action where it runs or binds a local with an address
   (section 2.10). A call where it runs through a function value of such a
   type, a parameter or a field of a key, is a mention of an action, as a
   call of an action by its name is: with `take` of a type that takes a
   value used once, `via = function (ops: constant Ops(id), n: u64) -> … {
   ops.take(n) }` is an action, as the same body with a global name in
   place of `ops.take` is. A call through a function value held at `ghost` is
   no such mention: nothing there runs. A mention is enough, a call is not needed:
   `twice(f = boxed, n = a)` hands `boxed` to `twice`, which calls it, as
   `apply(spin)` hands on what may not end (section 2.8). A mention runs
   unless it stands in an erased position (section 1.1): a type, an
   argument for a binder held at `ghost`, the value of a binding written `ghost`.
   The name of a definition given as a field of a constructor or a tuple is
   held there and runs nothing, as in an instance of a trait (below). A
   call under `constant` is not in the body: the checker runs it, and the body
   holds its value form (section 2.15). The body of a function the checker
   runs is not read either: such a function is an action by its type only,
   and a call of it stands for the value form it gives, whatever its
   arguments hold. In a type it is a term, and
   computes there as any term does: the machine of an async function at its
   keys, `Future(identifier(T = T), (x))`, is one (section 2.5), and so is
   `Future(join_next(F = F), arguments)`, whose key is a machine whose step is an
   action. A
   binder or a result of a type that is not known to be used once makes no
   action: `absurd` and `cast` of the prelude, which give a bare `T` and a
   `Family(to)`, stand in a type. The checker works this out, as it works
   out what may not end (section 2.8); nothing is written on the
   definition. In a cycle of forward declarations a member whose body makes
   it an action is one for the members before that body too. A declared
   function is an action by its type alone.

   A call is a **term** only when its callee is no tracked function, the
   type of its callee neither takes nor gives a value used once, its callee
   is no action, and, but for a function the checker runs, every argument for
   a binder in the program that holds a code address is closed (section
   2.15) and holds no action. The first test is by the type of the callee,
   whatever its head: a definition, a declared function, a parameter, or a
   field of a key, `A.allocate(T = Node)` with `A: constant Allocator`
   (section 4.7). The last is about binders in the program: an argument
   for an erased binder is only mentioned. A closed argument is read as it
   computes: `pick(1)`, with `pick = function (a: u64) -> Option(Step) {
   .Some(noisy) }`, holds the action `noisy`, though `pick` is no action and
   its call is a term. Any other call stands in code
   only: in a position that runs or is tracked, never in a type, in a
   binding written `ghost` or in an erased function (LUS4021). The class of what it gives does not matter: `pinned =
   memory.freeze(at = table);` is a call in code, and what it gives is a
   fact (section 4.6). It never reduces, and what it gives are new values
   that only its result type speaks of. So two calls of `memory.allocate` with
   the same arguments are two calls, and their results are two addresses.

   Nothing in the body of a tracked function runs. A call there of an action
   that runs is LUS4021 too. It calls tracked functions, and erased ones. A
   call there of a function that runs and is no action is a term, as it is
   in a type: nothing of it is in the program.

   A constructor application is no call. So an instance of a trait is a
   value form (section 2.15), and no action: `malloc` of `memory.lus` is
   the constructor `.Allocator` applied to the names of the functions and
   the types that fill it. It unfolds, and a projection of it reduces:
   `Equal(memory.malloc.Owned, memory.HeapAllocation)` stands in a type. The
   projection is that one field, and the others are not read:
   `stream.of_file.Open(file)` is `system.Open(file)`, and stands in a
   type, though `of_file` holds `read_bytes`. A former applied to the name of an
   action, `Kept(odd)`, stands in a type too: the binders of a former are
   erased, so the function is only mentioned.

   A call through a function value that is not known is no term: it is bound
   in front of its statement (section 2.7), and its result is a new value.

   **A binder its function's type calls through.** A binder held at `linear`
   or `free` of a definition at the top level, of a declared function or of a
   function type, whose type takes and gives nothing used once, is a function
   value whose calls are terms where the type of its function calls through
   it: the type of a binder after it, or the result, holds a call whose
   callee is that binder. A call of a field of it is none: a field of class
   `ghost`, as `F.Output` of a machine, runs nothing whatever the other
   fields hold, and is a term already. A call through it stands in that
   type and in the body of the definition, and a binding of one is that call:

   ```
   apply = function (k: function (x: u64) -> u64, x: u64) -> (value: u64, same: value == k(x)) {
       value = k(x);
       (value)                    // `same` is `.Reflexivity`: `value` is `k(x)`
   };
   ```

   The binder stands in that type, so each call of the function gives it what
   may stand in a type: a definition or a lambda that runs no action and
   ends, a function value held at `ghost`, a key (section 2.15), or a binder
   its own function's type calls through; never an action, a function value
   that is not known, nor one that may not end (LUS4021, LUS5003). So `apply(k =
   identity, x)` gives `same: value == identity(x)`, which computes to `value
   == x`. A lambda has no type of its own, so a binder of one is no such
   binder, and neither is one the body alone calls through. A call of another
   function given the binder, `h(k)` in the type, is no call through it. So a
   type that relates two calls through `k` names a call through it: with
   `first = k(x); second = k(x);` the type `(first: u64, second: u64, same:
   first == second)` is refused, since `k` may be an action whose two calls
   are two values, and `(first: u64, second: u64, kept: first == k(x), same:
   first == second)` is accepted.

   A function value held at `ghost` is closed, so a call through it is a term,
   unless its type takes or gives a value used once: `Equal(f(a), f(b))` in
   the type of `congruence` of the prelude, with `f: ghost function (x: A) -> B`, is
   one. So is a field of class `ghost` read off a value whose other fields hold
   actions, `F.Output(arguments)` of a machine `F`: the other fields run nothing
   there. A call of a tracked function is no term, whatever its type: with
   `P, Q: tracked Type`, `step: tracked function (held: P) -> (got: Q)` has
   no binder known to be used once by the letter, and a call of it counts
   its tokens, and is no term wherever `step` is held. A function that calls
   through a function value that runs still reduces when it is given a
   known function. With `twice = function
   (f: function (x: u64) -> u64, n: u64) -> u64 { f(f(n)) }` and `succ` a
   definition that is no action, `twice(successor, 1)` is `3` in a type, and
   `twice(g, 1)` with `g` a parameter is bound and does not reduce.

   A declared function that runs and neither takes nor gives a value used
   once is no action: it is a function of its arguments, and equal arguments
   give equal results. So what is not one takes a token: an effect takes the
   `Host` (section 4.2).

   A token is not in the program. One given where a value has to exist, as
   the argument of a binder declared `linear` or `free` of a function that runs, is
   the usage error of 1.1 (LUS4001).

### 1.4 Universes

`Type` has levels, inferred by the checker and never written. Each `Type`
in the source stands for a level the checker does not know yet, and
checking collects constraints between levels. `a < b` comes from a `Type`
at level `a` used as a value of a `Type` at level `b`: a `Type` that
mentions `Type` lives one level up. `a <= b` comes from
a type at level `a` used where one at level `b` is expected: a type at one
level is also a type at every level above. The level of a `type` is at
least the level of every field of its constructors; its parameters do not
count. The constraints of a whole program form one graph, and the program
is accepted when no cycle of the graph goes through a `<` (LUS2006). A type
the checker writes is a type of the program, and its constraints are in the
graph: the type of a binding that the source left to inference, and the
type of the cell of a local with an address.

There is a **lowest level**, below every level. No `Type` stands for it: a
level is put there only where this section says. The content `P` of
`Invariant` of `invariant.lus` is at most the lowest level, at every mention
of `Invariant` (section 4.8), so its level is the lowest one. A `<` into a
level that is at most the lowest one is a cycle through a `<` (LUS2006): its
smaller side would be below the lowest level.

A top-level definition is polymorphic in its levels, and no level is
written. Its own levels are the levels made in its statement that its type
and its body name, or that a copy made in its statement names, and that no
decided hole names. It has a scheme when it has a body and own levels, was
not declared ahead, is no cell of static memory and no name of the library
the checker knows, and its statement made no `type` and no other definition
but copies. The scheme is what its check said of its own levels: each
constraint between two of them, or between one of them and another level,
along a path through levels that the check made and that no term names,
strict when one step of it is. A copy of a definition is the definition with
each own level renamed to a new one, each mention of itself made a mention
of the copy, each copy its statement made copied at the renamed levels, and
its scheme put on the new levels. A copy is its definition but for the level
of each sort and for the copies it names, and it is checked as a definition.
A statement is checked with each definition it mentions at the levels that
definition was checked at. When the statement closes a cycle through a `<`,
it is checked again with each mention of a definition that has a scheme made
a new copy of it, and a cycle then is LUS2006. Levels are erased with the
types: a copy runs as the definition it copies.

Conversion reads a definition and its copies as one head at several sets of
levels: each own level stands at itself in the definition, and at the level
a copy renames it to in that copy. Two calls of them are one where their
arguments are one and each own level stands at equal levels in the two, and
those equalities join the graph when the comparison holds. Only where that
fails do the two calls unfold, so a recursion at a variable is never
unfolded to tell a copy from its definition.

A top-level `type`, its constructors and an `external` are polymorphic in
their levels too, and nothing of them is copied: a mention names no level,
so each mention stands at levels of its own. The own levels of an
`external` are the levels made in its statement that its type names. Those
of a `type` are the levels made in its statement that its parameters, its
indices and its sort name, and those that the fields and the results of its
constructors name. A level that a field or a result names outside a proof
is **kept**: it is one level at every mention, since the values of the type
are read at it. A proof is a decided hole, an `ap`, or the proof a `cast` is
along: no rule reads one (section 1.5), so a level only a proof names keeps
no level. Every other own level is **free**. The scheme of a `type` or of an
`external` is what the check of its statement said of its free levels, read
as the scheme of a definition is, a kept level among the other levels. Each
mention of the `external`, of the name of the `type`, of its former or of
one of its constructors stands at a new level for each free level, under
the scheme, and at each kept level as it is. A mention inside the statement
stands at its own levels: `Self`, and a `type` in a block, as a local. So
two mentions of a `type` at the same arguments are one type at any levels:
their constructors and their fields are the same. `List(u64)` and
`List(Type)` share no level, and `Holder = type { Holder(T: Type) }` holds
types of one level at every mention, so no `Holder` holds `Holder`. A
`type` declared ahead, and a statement that made another former or another
definition but copies, keep one level for each own level. An `external`
is one value at every level its mentions stand at, and what its type says
holds at each. A name of the library that the checker knows is never
copied. Where its body names its own levels, outside a proof, only in the
types of the binders of the function it is, each mention of it stands at
levels of its own under its scheme, as a mention of an `external` does:
once the function is applied, no rule reads the type of one of its binders.
Any other such name keeps one level for each own level.

A mark on `Type` does not change its level. Two sorts are compared by level
alone, and whether `X` belongs to `c Type` is decided by the class of `X`
(rule 2 of 1.3), not by conversion: `Option(u64)` has type `Type`, and it is
a member of `free Type`. A `match` that does not reduce belongs to `c Type` when
each of its branches does.

`proposition Type` has levels as `Type` has, inferred the same way. A function type
whose result is a proposition is a proposition at the greatest level of its parameter
types and of its result, so a proposition that quantifies over `proposition Type` lives
one level above it. No sort is impredicative. The equality a `cast` is
along, and the `ap` that proves it, add no constraint between levels: they
are at every level, as the equality of CIC^obs is (section 1.5).

### 1.5 Conversion and equality

Two terms are **convertible** when computation brings them to one form, up
to the rules of this section. Computation unfolds a definition, takes a
`match` on a constructor, calls a lambda, reads a field of a tuple or of a
constructor written out, and reduces the externs of section 2.15 on
literals. A binder's type, `.Reflexivity`, unification and a hole compare by
conversion.

**Eta.** A function value `f` is convertible with `function (x) { f(x) }`.
A value `e` of a tuple type is convertible with the tuple of its fields,
`(a = e.a, b = e.b)`, and a value of a `type` of one constructor and no
index with that constructor applied to its fields, `.C(a = e.a, b = e.b)`,
where the tuple or the constructor has a field. A quotient is no such
`type` (below). A type of one constructor
with no field and no index, or a tuple type of no field, has one value, that
constructor or that tuple: a value of it is that value wherever conversion
reads its type, the type it is declared at or the type of the variable it
is. So `u: Unit` is convertible with `Unit.Unit`.

**Propositions.** Two proofs of one proposition are convertible. Conversion takes two
applications apart argument by argument, and skips two arguments whose
binder is declared of a proposition, two fields whose type is a proposition and two
items of a list of propositions: it reads the declared type, of a former, a
constructor, a global or a variable of the scope, and never asks which terms
are proofs. A comparison knows the type of each variable of the scope it is
made in, and of none other.

**Lemmas.** A function whose result type is a proposition is a **lemma**. A call
of a lemma is never unfolded: its value is a proof, and no rule reads a
proof. What uses a lemma depends on its type alone.

**Tokens.** Two values of a type that is all there is of them are
convertible: a type of an `external` former of `tracked Type` none of whose
binders has the sort `tracked Type`, such as `Access`, `Allocation`, `Shell` or
`Stake`. A type of one constructor with no field, and a tuple of such types,
are so by eta. Conversion skips them as it skips propositions, by the type an
argument, a field or an item is declared at. Two tokens of one such type
state one address, one content and one part. Each is still used once
(section 1.1).

**Equality.** `Equal(a, b)`, with `a` and `b` of a type `T`, is a proposition that
the checker computes from `T` once the head of `T` is known:

| `T` | `Equal(a, b)` |
|---|---|
| a function type `function (x: A) -> B` | `function (x: A) -> Equal(a(x), b(x))` |
| `proposition Type`, or any sort where `a` and `b` are propositions | `(to: function (p: a) -> b, back: function (q: b) -> a)` |
| a proposition | `Unit` |
| an integer type `MachineInteger(sign, width)` | `Equal(natural(a), natural(b))` where `sign` is unsigned, and `Equal(integer(a), integer(b))` where it is signed or not known |
| a tuple type | the tuple of the equalities of the fields, each under the earlier ones |
| a `type`, `a` and `b` written with one constructor | the tuple of the equalities of its fields, each under the earlier ones |
| a `type` of one constructor and no index, `a` or `b` not written with it | the same tuple, the side not written with the constructor read through its projections (**Eta**) |
| a `type`, `a` and `b` written with two constructors | `Empty` |
| `Quotient(r, T = U, objective = o)`, `a` and `b` written `.Class(u)` and `.Class(v)` | `Equivalent(r, u, v, T = U, objective = o)`, with the `objective` of the quotient |
| `Type`: two function types of one kind | the equality of the parameter types, and under it the equality of the result types; `Empty` where they have different counts of parameters |
| `Type`: two tuple types | the equality of each field type, under the earlier fields cast from one to the other; `Empty` where they have different lengths |
| `Type`: two function types of two kinds | `Empty` |
| `Type`: two different formers, or a former and a function type, neither a proposition | `Empty` |
| `Type`: two applications of one former | a proposition whose projections give, for each constructor, the equality of the types of its fields, and nothing more |

The rows are tried in this order, so a proposition gives `Unit` whatever its
form. A field of a side is its component where the side is written with the
tuple or the constructor, and its projection otherwise. A field whose type
mentions earlier fields is compared as CIC^obs compares a dependent pair:
the field of `a` is cast to that type at the fields of `b`, along `ap` of
the type over the tuple of the earlier fields (below), and is equal there to
the field of `b`. The earlier equalities of the tuple prove the earlier
fields equal for that `ap`. With `Sized = type { Sized(n: Natural, xs:
Array(u64, n)) }`, `Equal(Sized.Sized(xs, n = n), Sized.Sized(xs = ys, n = m))`
is the tuple of `Equal(n, m)` and of the equality of `xs` cast along it with
`ys`, so `(e, f)` proves it from `e: Equal(n, m)` and `f: Equal(cast(value = xs,
Family = function (k: Natural) -> Type { Array(u64, k) }, eq = e), ys)`. Where
`a` or `b` is stuck, `Equal(a, b)` is stuck with it, but at a type of one
constructor, where the stuck side is read by eta. Two function types are of
one kind where conversion makes them one (section 2.5): a written `ghost
function` and one whose class, computed, is `ghost`. Where a computed class
is not known yet, their equality stays as it is written, since an instance
may make them one kind. The reading of an integer type by `natural` or `integer`
is injective at a fixed width, so two words are equal where their numbers
are. A float, an address and an array are compared as the types they stand
for (sections 2.10 and 2.11). An equality of two words meets an equality of
two numbers as the numbers do: where conversion compares `Equal(a, b)` at an
integer type with an `Equal` at `Natural` or at `Integer`, the first is computed by
its row, so the `.Yes` of `y == x` in a body proves `Equal(natural(y), natural(x))`
in a signature, and the converse. Any other two equalities are compared by
their arguments. `.Reflexivity` proves `Equal(a, a)` at every `T`. Two proofs of one
equality are one value, as two proofs of any proposition are, and the K rule of
section 2.6 rests on it. Function extensionality and propositional
extensionality are proofs and no `external`:

```
same: Equal(f, g) = function (x) { add_zero(x) };    // f(x) = x + 0 and g(x) = x
```

**Quotients.** `Quotient = type (T: Type = _, Related: function (a: T, b:
T) -> proposition Type, objective: Objective(T) = _)` of the prelude is the
values of `T`, where two related values are one value. `Related` is any
function to a proposition, and `T` is found from its type: `Bag =
Quotient(Permutation)`. A value is made by `.Class(value)`, and the program
holds the value with no tag, as a type of one constructor and one field is
held (section 5). Two classes are equal where their values are
`Equivalent(Related, u, v)`, the least equivalence that holds `Related`,
`Equivalent = proposition type (T: Type = _, Related, objective:
Objective(T) = _, a: T, b: T)` of the prelude, with the constructors
`.Step(related)`, `.Same`, `.Back(forth)` and `.Through(first, then)`: an
equality is an equivalence, so the relation need not be one. `.Through`
holds the value between its two steps, a value of `T` that no index fixes,
so `Equivalent` asks `Objective(T)` (rule 4 of 1.3), and `Quotient` asks it
too, so that the equality of two classes computes to `Equivalent(Related,
u, v)` with the `objective` of the quotient. Both are found at each use, at
the `T` of the use. `.Class` is no record: eta does
not read a quotient as `.Class` of its field, no path reads the field
(section 2.10), index unification does not take two classes apart (section
2.6), and two equal classes say nothing more of their values (section 3.2).
Only a `match` reads the value, and its result is one for two related values
(section 2.6).

**Cast.** `cast(A, B, e, x)`, with `e: Equal(A, B)` at `Type` and `x: A`, is a
value of `B`. It is a primitive, and computes on the two types and the
value. Between two function types it is a lambda that casts its argument
back and its result forward. Between two tuple types it is the tuple of its
fields, each cast along the equality of its types. Between two applications
of one `type`, on a value written with a constructor, it is that constructor
with each field cast. On a quotient it is the class of the cast value.
Between two propositions it is the value, as any proof is. A `cast` compiles to
its value: nothing runs (section 5).

A `match` on a proof `e` of `Equal(a, b)` whose motive is a type and no proposition,
and whose one branch refines a variable `b` to `a`, is a cast where the
branch, the motive and the types of the other variables of the scope do not
name `b`: `cast(F(a), F(b), ap(F, a, b, e), branch)`, with `F` the motive
as a function of `b`. It is the same the other way, with `symmetry(e)`, where `a`
is the variable refined. The `cast` of the prelude keeps its signature,
`cast(Family, value, equal)`, and is such a `match`, so it is the primitive:
it computes along a lemma that never unfolds.

**Ap.** `ap(F, a, b, e)`, with `F` a function of one binder `x: T` whose
result is a sort `S`, `a` and `b` of `T`, and `e: Equal(a, b)`, is a proof of
`Equal(F(a), F(b))` at `S`. It is a primitive with no level of its own: its
type is read off `F`, and the `Equal` at `S` it proves, as the one a `cast` is
along, adds no constraint between levels (section 1.4). Only the checker
writes it, as the proof of each cast it writes. Where `F` would capture a
value that section 2.5 keeps out of a lambda, it is written over the pair of
those values and its binder, between the pairs of the values with `a` and
with `b`, along the pair of `.Reflexivity` and `e`.

**Cast-Reflexivity.** Where `A` and `B` are convertible, `cast(A, B, e, x)` is
convertible with `x`, whatever `e` is. The rule applies once the two types
are found convertible, never before. At a `cast`, conversion tries the rule
on either side, then computes either side as above, and then the congruence
of two casts, and takes the first that holds. A cast computes with what waits
on it: a projection or a `match` on a constructor under a cast that does not
compute reads it as the indexed types below say. So with `same: Equal(a, b)`
and `Plain = type (asked: Natural) { Plain(count: u64) }`,
`cast(value = .Plain(count), Family = function (x: Natural) -> Type {
Plain(x) }, equal = same).count` converts with `count`.

**Indexed types.** A constructor whose result type fixes an index, as
`Self(m, m)` does, holds the equality between the index it fixes and the
index of the value. Where the program builds the constructor that equality
is `.Reflexivity`, and nothing of it is written, in the source or in the core: the
index of a constructor is the one its result type fixes at its fields. A
constructor whose index is another value is a constructor under a `cast`,
where an index is equal to another and not convertible with it, as two
functions equal at every point are, and the cast holds the equality. A
`match` unifies the indices as section 2.6 says, and its branch is the value
cast along those equalities. So a `match` takes the branch of a constructor
where the indices of the value convert with the ones the constructor fixes:
on the constructor itself, and on a cast of it whatever indices the cast
gives it. A value of the type at those indices is built by that constructor
alone, and the branch reads its fields cast along the cast's equality. A
path on a type of one such constructor reads its field the same way
(section 2.10). Such a type has no eta: its constructor applied to the
projections of `v` is at the indices it fixes at them, which are equal to the
indices of `v` and in general not convertible with them.

A `match` on a proof reads no constructor: a proof says nothing by its
value. Where the proposition has one constructor, the `match` takes its branch
where the indices of the type of the scrutinee convert with the ones that
constructor fixes at the fields of the proof, whatever the proof is: a call
of a lemma, a variable, a function. That is Cast-Reflexivity at the indices. So
`cast(Family, value, equal)` is `value` wherever its two sides are convertible,
whatever `equal` is.

**Arithmetic.** Two numbers of `Natural`, or two of `Integer`, are
convertible where they are one linear form. A number reads as a constant
and a sum of atoms, each with a coefficient: a literal and `.Zero` are
constants, `.Successor(m)` is `m + 1`, `.NonNegative(m)` is `m` and
`.Negative(p)` is `-(p + 1)`; `+` adds, the `-` of `Integer` and
`signed_difference` subtract, `integer_negation` negates, and a `*` of
which one side reads as a closed number scales the other. The `-` of
`Natural`, `natural_difference(a, b, p)`, is `a - b` exactly: it holds the
proof `p` of `b <= a` (section 2.12), so it is never truncated, and the
bound is what makes the reading hold. Anything else is an atom, and two
atoms are one where they convert. Two forms are one where their constants
are equal and every atom has one coefficient on both sides. The rule is
tried where the two are found different as they stand and one of them
reads a `+`, a `-` or a `*`; it reads no hypothesis of the scope. So
`Array(T, a + b)` and `Array(T, b + a)` are one type, and `len + { cap -
len }` converts to `cap`. An equality that needs a hypothesis,
`Array(T, n)` against `Array(T, m)` with `Equal(n, m)` in scope, is a
`cast` (section 3.4).

**Rules of computation.** A definition whose type is a function to
`Computes(lhs, rhs)` of the prelude, `lhs == rhs` stated as a rule, is a
lemma and a rule: where two values are found different as they stand and one
of them matches `lhs`, it is read as `rhs` at the values the match binds, and
the two are compared again. `lhs` is a call of a definition whose arguments
are patterns: a parameter of the lemma, a constructor or a call of a
definition applied to patterns, or a literal; every parameter of the lemma
stands in it, and one that stands twice matches where its two values
convert. The lemma is the proof, so each reading is a true equation. A rule
holds after its lemma, once the lemma is checked, and is refused (LUS2051)
unless it keeps conversion a decision:

- it ends: `rhs` is below `lhs` in the recursive path order with multiset
  status whose precedence puts a definition above every one defined before
  it, and constructors and literals below every definition;
- it overlaps no other rule: its left side does not match a term that the
  left side of another rule matches, and holds no call of the head of
  another rule, nor another rule one of its head;
- its pairs with the definitions join: where `lhs` computes to a `match` that
  waits on a parameter, at each constructor of that parameter's type `lhs`
  computes to a value that converts with `rhs`, with the rule read at the
  smaller instances it computes to. Where `lhs` computes with no parameter
  split, what it computes to converts with `rhs`.

```
length_of_append = function (T: Type, xs: List(T), ys: List(T))
    -> Computes(length(append(xs, ys)), length(xs) + length(ys)) {
    length_of_append_is_sum_of_lengths(xs, ys)
};
// after it, length(append(xs, ys)) == length(ys) + length(xs) is .Reflexivity
```

**A bound.** The checker compares within a bound of the compiler. A
comparison that reaches it is refused with an error that says so, never
accepted.

## 2. Syntax

### 2.1 Grammar

```
file    ::= stmt*
stmt    ::= [attrs] [public] name = expr ;               a definition (top level only)
          | [attrs] [public] name : expr = expr ;        a definition with a type (top level only)
          | [public] name : expr ;                       a forward declaration (top level only)
          | [public] external name : expr [= string] ;     a declaration (top level only), with its C symbol
          | ( field, ... ) = expr ;                   names from a module (top level with public; a block without)
          | pattern = expr ;                          a binding (blocks only)
          | mutable name step* = expr ;                   a write (blocks only)
          | name : expr = expr ;                      a binding with a type (blocks only)
          | pattern = expr else { branch* } ;         a binding with exits (blocks only)
          | expr ;                                    a statement (blocks only)
attrs   ::= # [ attr, ... ]                           how a definition is compiled (section 2.2)
attr    ::= name [ ( expr, ... ) ]
block   ::= { stmt* [ expr ] }                        the last expression has no ;
expr    ::= prefix* operand | expr operation expr
prefix  ::= mark | constant                              in this order, each at most once
mark    ::= free | linear | ghost | tracked | proposition
operand ::= primary postfix*                          no postfix after a primary that ends in }
postfix ::= ( arg, ... ) | step | . pointer | . await
step    ::= . name | . dereference | [ expr ]
primary ::= Type | self | Self | name | number | string | _ | . Ctor
          | ( binder, ... )                           a tuple type
          | ( arg, ... )                              a tuple value
          | [ expr, ... ] | [ expr ; expr ]           a list or an array value
          | block
          | [mark] type [name] [ ( binder, ... ) ] { ctor, ... }
          | [mark] function [name] ( binder, ... ) [ -> result ] [ block ]
          | async function ( binder, ... ) -> expr block    a definition only
          | function ( field, ... ) block             a lambda
          | match expr { branch* }
          | loop [name] ( state, ... ) [unbounded] block
result  ::= expr | ( given, ... )                     a tuple type, whatever its first entry
given   ::= binder | name                             a bare name gives a parameter back
binder  ::= name : expr [ = expr ]
arg     ::= expr | name = expr
field   ::= [public] pattern | [public] name = pattern
ctor    ::= [public] Ctor [ ( binder, ... ) ] [ : expr ]
state   ::= name [ : expr ] [ = expr ]
branch  ::= pattern block
pattern ::= . Ctor [ ( field, ... ) ] | ( field, ... ) | name | _
          | pattern as name
operation      ::= * | / | % | + | - | < | <= | > | >= | == | !=
```

Punctuation: `;` ends a statement and a definition. The last expression of a
block has no `;`, and it is the value of the block (section 2.7). A
definition keeps its `;`, whatever its expression ends in. `,` separates the
entries of a list: binders, arguments, fields, constructors, states, the
items of a list literal; one trailing `,` is allowed before the closing
bracket. `:` introduces a type, and `=` introduces a value or a pattern.

The grammar leaves these to rules:

- **`#`** is a token of its own, and `#[` opens a list of attributes. It
  stands before a definition at the top level, and nowhere else. The list
  names at least one attribute: `#[]` states nothing, and is LUS1015.
- **A mark** is a reserved word, and is a mark wherever it stands: before
  any operand, a name, a call, a tuple type, a block or a `match`. So `ghost
  match order { ... }` is a mark on a type that is a `match`, and `ghost {
  T }` one on a block. What a mark may stand on is the checker's to say
  (section 1.2). `0` and `1` are numbers wherever they stand, and `*` is the
  product.
- **Prefixes** stand in the order mark, `constant`, each at most once. A prefix
  binds tighter than an operator and looser than a postfix: `ghost Option(T)`
  marks the applied type, and `constant f(x) + y` is `{ constant f(x) } + y`. What
  a prefix means on what it stands on is in sections 1.2 and 2.15.
- **`constant`** before a type is the type of its computed values, and before
  any other expression it computes it (section 2.15).
- **`(`.** The first entry decides what a parenthesized list is, by its
  tokens alone. `name :` starts a tuple type, and every entry is then a
  binder. Anything else starts a tuple value or a pattern, whose entries are
  arguments or fields. A `:` entry beside an entry without `:` is a syntax
  error. A list of one entry is a tuple type of one field when the entry has
  `:`. In a value one entry is `name = expr`, or the bare `(name)`, which is
  the field `name` given the variable of that name where a tuple with that
  field is expected (section 2.13). Any other bare entry, `(e)`, is an
  error: `{ e }` groups. In a pattern one entry is `(name)` or `(name =
  pattern)`, and binds the field of that name (section 2.13). Only a bare
  name is a pattern of one bare entry: nothing groups in a pattern, so
  `(.Some(x))` and `(_)` are errors. `()` does not exist.
- **A result.** After `->` a parenthesized list is a tuple type, whatever
  its first entry. An entry is a binder, or the bare name of a parameter,
  which is a field of that name with the parameter's type (section 2.5). One
  bare entry is allowed there: `-> (host)`. A bare entry that names no
  parameter is LUS2036. The list is the whole result: no postfix and no
  operator continues it, and what follows it is the body or the end of the
  type.
- **`name =`** at the start of an entry is a label. `==` is another token,
  and a statement never stands inside parentheses.
- **`.`** where an operand or a pattern is expected starts a constructor.
  After an operand it is a field step, or one of the steps `.dereference` and
  `.pointer` (section 2.10). `.pointer` is not a step of a write or of a pattern.
- **No postfix follows a primary that ends in `}`**: a block, a `match`, a
  `loop`, a `type`, a `function` with a body, a lambda. Its `}` ends the
  operand. So after a branch's `}` the next `.` starts a pattern, and a
  function that is computed is bound before it is called: `h = compose(f,
  g); h(x)`.
- **`[`** where an operand is expected starts a list `[a, b]` or an array
  `[e; n]`, both values (section 2.11). After an operand it is an index. A
  pattern never starts with `[`.
- **`function`.** After `function [name] (`, an entry `name :` starts a
  binder list, and the function may have a result after `->` and a body;
  without `->` it has no value (section 2.5). `)` then `{` is a lambda with
  no parameter when there is no label, and a function with no value when
  there is one. `)` then anything but `->` or `{` is the type `function ()`.
  Any other first entry starts a lambda, whose body follows. A lambda has no
  label, and a function type has none. `ghost` or `tracked` before `function`
  states its kind (section 1.2).
- **`...`.** One entry of the binder list may be `...`, after at least one
  binder, in the function type that is the whole type of an `external`, and
  nowhere else: not in a function with a body, a type that is no extern's,
  a function type inside another, or one marked `ghost` or `tracked`. It
  declares a C function that takes more arguments than it names (section
  5). Anywhere else, twice, or first, it is a syntax error (LUS0001).
- **A block** is read statement by statement until its `}`; what is left
  with no `;` is its last expression. `{ x = f(y) }` is an error: a binding
  ends with `;`.
- **A binding against a write.** `pattern = expr ;` is a binding, read by
  the first `=` at the depth of the block, and it only creates names. A
  statement that starts with `mutable` is a write: a path, `=` and a value
  (section 2.7). `mutable` stands nowhere else. A path is not a pattern, alone
  or nested inside a tuple or a constructor pattern: a write to two paths
  from one call is a binding and two writes. At the top level a tuple
  pattern is a pattern on a module (section 2.9), and no other pattern
  binding stands there. A top-level statement that starts with a name is a
  definition or a declaration, and a write is for blocks only (LUS0005).
- **`match`** takes an expression. A branch is a pattern and a block; `=>`
  or `,` between branches is an error.
- **Operators** bind in three levels, from the tightest: `*` `/` `%`; `+`
  `-`; `<` `<=` `>` `>=` `==` `!=`, the six comparisons. The first two are
  left associative. A comparison does not chain: `a < b <= c` is a syntax
  error. A postfix and a prefix bind tighter than every operator, so a mark
  on a comparison is written on a block, `ghost { 0 < count }`. What an
  operator is and owes is section 2.12.
- **A part.** Where a `Part` is expected, `1` and `m/n` with two numbers are
  literals. `m/n` there is one literal and no operator, so it stands in a
  type (section 2.10).
- **`_`** in place of an expression is a hole (section 2.3), and in a
  pattern it ignores a field (section 2.6). In the type of a parameter it
  is a binder with no name, and in the tuple type of a result a field with
  no name (section 2.3).
- **Constructors** are separated by `,`, with a trailing `,` when the list
  breaks lines and none when it fits on one line.
- **`as`** names the pattern on its left, inside one field. It stands in any
  pattern, that of a plain binding included. One `as` per pattern, and none
  on the scrutinee.
- **`public`** stands before a whole entry of a field list, label included, and
  only at the top level.

**Messages.** Where a rule gives no message, a syntax error is the ordinary
one, "found `t`, expected ...". These have their own:

| Written | Message |
|---|---|
| `(e)` | a list of one entry is not a value: write `{ e }` |
| `name : e` in an argument list, a tuple value included | an argument by name is `name = e` |
| `[a, ..rest]` as a pattern | write `.Prepend(a, rest)` |
| `x.f = e;`, the path alone or nested in a pattern | a path is not a pattern: a write is `mutable x.f = e` |
| `mutable x.pointer = e;` | `.pointer` is no step of a write: a write goes to a place |
| `as` after the scrutinee | put `as` on the branch |
| `->` after the states of a `loop` | a loop has no result type: the binding does |
| `;` after a constructor | constructors are separated by `,` |
| `public (a, b) = e;` | `public` goes before each name |

Things that do not exist: `?`, `return`, `if`, `while`, `for`, `break`,
`continue`, a mark of mutability on a binder, shadowing, `:=`, operator
overloading, operators of bits (`&`, `|`, `^`, `<<`, `>>`: section 2.12),
`!`, `&&` and `||` (a test is a `match`, and tests chain by bindings with
exits: section 2.12), implicit destructors, implicit copies, unwinding, type
classes with instance search.

**Tokens.** A source file is UTF-8, and outside comments and string literals
it is ASCII. White space only separates tokens.

- The punctuation is `(` `)` `{` `}` `[` `]` `,` `:` `;` `.` `=` `==` `->`
  `=>` `*` `/` `%` `+` `-` `<` `<=` `>` `>=` `!=`. The longest token wins.
  `=>` is read as one token and no rule takes it, so it is always a syntax
  error. `&`, `^`, `|` and `!` alone start no token, `<<` is two `<`, and
  `>>` two `>`.
- A comment runs from `//` to the end of the line. There is no block
  comment.
- A name is a letter or `_`, followed by letters, digits and `_`. Names are
  case-sensitive, `array_list` and `ArrayList` are two names, and case says nothing else:
  a name is not a type by its first letter. `_` by itself is the hole.
- The reserved words are `Type`, `type`, `function`, `match`, `as`, `else`,
  `loop`, `unbounded`, `public`, `external`, `self`, `Self`, `constant`, `free`,
  `linear`, `ghost`, `tracked`, `proposition`, `pointer`, `mutable`, `dereference`, `async` and `await`. None of them can be a name, a
  field included. `pointer`, `dereference` and `await` stand after a dot only, `async`
  before `function` only, `proposition` before `Type` and `type` only, and `mutable` at the head of a write only. `tuple`, `return`, `decreases`, `import` and `axiom` are names, and
  `Pointer` is a name of the library.
- A number is decimal digits: no separator, no other base. `-` right before
  the digits, with no white space between them, where an operand starts, is
  part of the number, a negative literal (section 2.11). After an operand
  `-` is the difference: `x -1` is `x - 1`. `-` then white space then
  digits, where an operand starts, is a syntax error.
- A string is between `"` and `"` on one line. The escapes are `\n`, `\t`,
  `\\`, `\"`, `\0` and `\xHH` for one byte in hexadecimal.

### 2.2 Definitions

`name = expr;` binds a name. It is not recursive: inside a `function` or a
`loop`, `self` names it, and inside a `type`, `Self` does; a label after the
word reaches an outer one (sections 2.4, 2.5, 2.14). A label, `self` and
`Self` are in scope in the body only: the constructors of a `type`, the
body of a `function`, the body of a `loop`. The parameters, the result
type and the start values of the states are outside it. A label that
nothing nested mentions is an error (LUS1012).

For mutual recursion, write a forward declaration `g: T;` and define `g`
later in the same file; inside its own cycle the forward-declared name is
read as the self name. A forward declaration with no definition in the
file is an error (LUS1006), and it is local to its file, so recursion
never crosses one. A definition that follows a forward declaration says
`public` exactly when the declaration does (LUS1009).

A top-level name is in scope from the statement after its definition to the
end of the file, and with a forward declaration from the statement after the
declaration. Top-level names are unrestricted: any definition may mention
them any number of times. `public`, `external` and a forward declaration are for
the top level only; a pattern binding and an expression statement are for
blocks only, but for a pattern on a module (section 2.9).

**Attributes.** `#[name, ...]` before a definition at the top level says how
it is compiled, or how the values of the type it defines are laid out, and
nothing else. The checker reads nothing of an attribute of compilation: a
program with those taken out is the same program, checked the same way. An
attribute of layout fixes the layout of the type (section 5), and the
checker reads that layout as it reads any other, so it may change which
reads of memory are accepted, and nothing else: no type, no value and no
proof. An attribute is a name, and may take arguments in parentheses. The
attributes are:

- `inline`: every call of the function is inlined;
- `noinline`: no call of it is;
- `cold`: it is called rarely, so its code is laid out away from the rest
  and calls of it are taken to be unlikely;
- `tagged(W)`, of layout, `W` one of `u8`, `u16`, `u32` and `u64`: the type
  has the tag shape, with a tag of `W`, where the niche shape would apply
  (section 5).

`inline`, `noinline` and `cold` each stand before a definition whose value
is a `function` with a body that runs: not `tracked` or `ghost`, and not
`async`. A mark that leaves the function running, `linear` or `free`, does not
change that. None of them takes arguments, and `inline` and `noinline` do
not stand together. `tagged` stands before the definition of a `type` that
needs a tag (section 3.3) and is not declared `ghost` or `tracked`, and takes
one argument, a `W` that holds the number of the last constructor. A name
that is no attribute is LUS1014; an attribute before anything else, with
arguments it does not take or without the one it takes, with a `W` that is
no width or is too small, twice, beside its opposite, or an empty list, is
LUS1015. The attributes of a function apply to the code of each instance of
the definition (section 2.15), and not to the lambdas written inside it,
which are functions of their own: a lambda is compiled as the optimizer
decides. `tagged` applies to every instance of the type. Section 5 says
what the backend writes for them.

**Declarations.** `external name: T;` declares a name with a type and no body.
The type is what the checker assumes, so every `external` is the trust
boundary. `external name: T = "symbol";` names the C symbol of a declared
function or value; without it the symbol is the name. The string holds a
name of C, letters, digits and `_`, not first a digit (else LUS0001), and
it is no expression: nothing in the program reads it. So two declarations
may name one symbol under two names, as the shapes of a call of a C
function that takes more arguments than it names (section 5), and a
private name of the library may stand for a public symbol of C. The type
also says what exists when the program runs:

- a function that runs is a call or an instruction: `puts(text = "hello")`;
- a tracked function produces no code: `memory.leak(at = table)`;
- an erased function produces nothing, and stands in erased positions only:
  `natural`;
- a type of class `free` or `linear` has the layout the backend's table gives it:
  `u64` has eight bytes;
- a type of class `tracked` or `ghost` has no bytes: `Host`, `Frozen`.

**Declared functions.** A declared function is of one of the three kinds of
section 1.2.

One that runs exists at runtime. It is an instruction when the backend's
table has it, as the externs of `machine.lus` that the operators stand for
are, and otherwise an external symbol with the C calling convention. Section
5 states its C prototype, and that one symbol has one C type (LUS6006). When
it neither takes nor gives a value used once, it is a function of its
arguments (rule 6 of 1.3).

A declared `tracked function` is not in the program that runs. It produces
nothing, is never a symbol, and is never an instruction. A call of it is
nothing at runtime: its arguments are counted, tokens move, and no
instruction is emitted. `leak` takes an `Allocation` this way (section 4.2). It is how the library states what it
assumes of tokens.

A declared erased function is a lemma or a specification function: `natural`,
`integer_range_high`. It is mentioned in erased positions only, as any erased
function is (section 1.2).

An erased or a tracked function has no address. Used as a value in a
position that runs, it is an error (LUS4002). In an erased position it is
allowed.

**Declared types.** A declared type or former writes its class in the place
of `Type` (rule 2 of 1.3): `external Byte: free Type`, `external Blocking: tracked
Type`, `extern Exposed: function (T: Type = _, at: Pointer(T)) -> ghost Type`, `extern Pointer: function (T: Type) -> free Type`.
Bare `Type` in a declaration is the error "declare the class" (LUS2017). The
class says what the type is:

| Declared | What it is | Examples |
|---|---|---|
| `free Type` | a layout of the backend's table, copied | `MachineInteger(sign, width)`, `Pointer(T)`, `Byte` |
| `linear Type` | a layout of the backend's table, used once at most | `Array(T, n)`, which has the class of `T` (section 2.10): `Array(u64, 8)` is `free` |
| `tracked Type` | a token: no bytes, used once | `Host`, `Access`, `Allocation` |
| `ghost Type` | no bytes, and not counted | `Frozen`, `Exposed` |

A declared `free Type` or `linear Type` has to be in the backend's table, or it is
an error at the declaration (LUS6009). A `tracked Type` and a `ghost Type` never
are. A `match` on a value of a declared type is an error (LUS2013): it is
not an inductive type with no constructors.

A type whose bytes the program handles is defined, not declared. Its layout
is the C struct of the target (section 5), so a C struct that crosses by
value is a `type` with the same fields in the same order, with a private
constructor when it is a resource:

```lus
(Event, Host) = std.effects;

public Pipe = linear type { Pipe(read: u64, write: u64) };
public external pipe_new: function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done)), made: Pipe);
```

An opaque C type is a `ghost Type`, held behind a `Pointer`: the program handles
none of its bytes. The right to close it is a token of its own (section 6).
Declaring a function that returns an opaque type by value is a false
prototype, and the prototype is part of what an `external` asserts.

`Text` is the bytes of a string, ending in a zero byte: `external Text: free Type`.
The backend's table has it with no size of its own, so a `Text` is never a
local or a field, and it is held behind a `Pointer`. `Pointer(Text)` is `char *` in a
C prototype (section 5).

**Declared values.** A declared value in the program is an address:
`external UART0: Pointer(u64);` is the address the linker gives that name, of
class `free`, and section 4.2 says what gives the right to use it. Its type is
a `Pointer(T)` and no other type of class `free`: `external ticks: u64;` is an error
(LUS2031), since each mention would be a load from the symbol that nothing
writes. What a symbol holds is declared by its address, `external ticks:
Pointer(u64);`, and read as `ticks.deref`. A declared value of class `linear` or
`tracked`, `external token: Heap;`, is an error (LUS2031): it would be a value
used once from nothing. A declared value of class `ghost` is an erased constant:
`external first: ThreadId;` of `invariant.lus` is the first thread. A
declaration takes no mark: a number that only the checker reads is a `Natural`,
`external limit: Natural;`, as no erased function gives a value with a size
(section 3.3).

**What a declaration may not assume.** The assumed types have to be true
together, because the checker believes them. One shape is always false, and
is refused: a declared value of type `Empty` (LUS2031). A declared function
whose result is `Empty` says that its binders never hold together, as `Not`
does. It is how two tokens that exclude each other are stated:

```lus
(Name) = std.logical;

external Red: function (name: Name) -> tracked Type;
external Green: function (name: Name) -> tracked Type;
external never_both: tracked function (name: Name, red: Red(name), green: Green(name)) -> Empty;
```

`match never_both() { }` ends a path where both are in scope (section 2.6).
Such a declaration is false when its binders can hold together. A function
that runs and never returns is not declared to `Empty` either: its binders
hold, and a `match` on its call would end a path that says nothing of it.
`exit` gives an `Exited` (section 4.2), which no `match` takes apart, so
the stop is given back and shows in every signature up to `main`.

**The top level.** There is no variable of the program at the top level, so
every definition there is the checker's. A definition of a value of class
`free` is a value form, `limit: u64 = 4096;`, or writes `constant`, `limit: u64 =
const { 4000 + 96 };` (section 2.15). No integer type is the default, so the
type is written (section 2.11). A closed computation without `constant` is an
error there as in a body, and so is a `constant` that is stuck. Nothing of a
value there runs, so a call that is no term (rule 6 of 1.3), at any depth of
the value, has no code to stand in: it is an error, as in a type (LUS4021).
`close(h = open(x = 1))` is one, and so is a block whose statement binds
`open(x = 1)`. A call of a function whose result is `constant` is none: the
checker runs it (section 2.15). A call that is a term and reaches a
declared function with no equation, or a definition that may not end, runs
where a body writes it (section 2.15). At the top level nothing runs, so
the checker computes the value and is stuck there (LUS2029): `public top: u64
= plain(x = 1);` with `plain` a declared function that takes no token is
the error, at any depth of the value. A definition of
class `linear` or `tracked` at the top level is an error, as a declared one is
(LUS2031), with a token inside or with none: a constant of class `linear` is a
key or a local of type `constant T` (section 2.15). The class is the class of
the type as it is applied: `table: Array(u64, 8) = [0; 8];` is of class
`free` and is a constant, and an `Array(Fd, 2)` with `Fd` a `linear type` is the
error. A module that hands out a
resource writes a function, which gives one value with one owner. A mention
of a top-level definition that is not a function is its value form: an
immediate, never a call (section 5).

**A cell of static memory.** A cell of static memory is made by
`memory.static`, a function the checker runs (section 2.15), in a definition
at the top level and nowhere else:

```lus
memory = std.memory;

public counter = memory.static(value = 0, T = u64);
```

The name is the address of the cell, a `constant Pointer(u64)` that the linker
resolves. Nothing but the call gives the type of the cell, so the call writes
`T`: a literal is typed by the type that is expected (section 2.11). It is a value like every top-level name: no top-level name is ever
written. The cell is read as `counter.dereference` and written as `mutable
counter.deref = e;`, with the access that section 4.2 gives.

### 2.3 Application and implicit parameters

**The callee.** A callee is what a list of entries is applied to: a function
value, a constructor, a `type` or a function whose result is a type, a tuple
type (for a tuple value or a tuple pattern), and a `loop` at its entry and
at every `self`. What a call writes is decided by the kind of the callee:

- An **erased callee** is an erased function (section 1.2), a type former, a
  constructor of a type of class `ghost`, or a tuple of a tuple type of class
  `ghost`.
- A **counted callee** is a function that runs, a tracked function, a
  constructor of a type that is not of class `ghost`, a tuple of such a tuple
  type, or a `loop`.

The class of a type is read at its declaration (rule 2 of 1.3, with `T:
Type` counting as `linear`), whatever the type is applied to. So the constructors
of `Option(T)` are counted callees wherever they are used, at `Option(u64)`
and at `Option(NaturalLess(a, b))` alike, and the former `Option` is an erased
callee. `List` is a `ghost type`, so its constructors are erased callees. A
function whose result is a bare type variable is written `ghost function` to be
an erased callee (section 2.5). A `loop` is a counted callee wherever it
stands (section 2.14). A module is neither: every field of it is named, in
any order (section 2.9). Nothing marks a binder, and a binder has one name.

**What a call leaves out.** A binder of a function, of a `type`, of a
constructor or of a tuple type is **implicit** if and only if its
declaration writes a default: `= _`, which the checker finds at each call
that leaves the binder out, or `= e`, which the call then gets. Every other
binder is **written**: each call writes it. Nothing else decides it: not the
class of the binder, not where it occurs. So a function that runs writes
`= _` on its types, tokens, proofs and keys that a call leaves out, and its
declaration says what each call writes with no class to know.

**How a written binder is written** is read off the kind of the callee. At a
counted callee it is **named**, `name = e`, whatever its class, a `tracked`
function's too. At an erased callee it is **positional**: written by its
value, in the order of the declaration. An implicit binder that a call
writes goes by name, `name = e`, after the others.

```
public get = function (
    T: free Type = _,
    A: ghost Allocator = _,
    instance: A.Instance = _,
    vector: Pointer(ArrayList(T = T, A = A, instance = instance)),
    held: ghost ArrayList(T = T, A = A, instance = instance) = _,
    read: Access(vector, held, part = _) = _,
    index: u64,
    in_bounds: index < length(held.items) = _,
    solid: Solid(T) = _,
) -> (got: T, same: got == nth(held.items, index, in_bounds) = _, read = _) { ... };

(got = found, same = found_eq) = array_list.get(vector, index = mid);   // vector and index are written; the others are `= _`
(made) = memory.allocate(T = u64);                                  // nothing gives T; the Heap and its instance are found
memory.deallocate(at = cell);                                          // the Heap, the access and the Allocation are found
memory.leak(at = table);                                         // a tracked function names `at`
.Some(value = x)
.Yes                                                             // proof is `= _`, found by 3.1
.Yes(proof = in_range)
```

**A counted callee.** A written binder is `name = e`, or the bare `name` when
the value is the variable of that name. `name = name` written out is the
error "write `name`". A written binder is never left out: "missing `name =
...`" (LUS2020), and for one that does not run, LUS2054, whose fix writes
`= _` at its declaration, the one way to say that a call leaves it out. An
implicit binder is left out, or written `name = e`: a token where the search
has to be told which one is meant, `access = mine`; a value the checker
would not find, `T = u64`. For a token `e` may be a constructor, `nodes =
.Prepend`, which builds the token where the search would not (section 4.6):
`.Prepend` of `Holds` in `chain.lus` is written bare, since each of its
fields is `= _` and found. A bare name never fills an implicit binder, so
`k = k` gives it the variable of its own name.

- A tuple value of one written entry is `name = e`, or the bare `(name)`
  when the value is the variable of that name: `(got = vector.buffer[index])`
  gives the one field `got` of `(got: T, same: Equal(got, ...) = _, read =
  _)`, the others left out, and `(element)` gives the field `element`. A
  tuple pattern of one entry is `(name)` or `(name = pattern)`: `(got) =
  vec.get(vector, index = mid);` binds the field `got`, the others left out
  (section 2.13).
- A constructor whose entries are all left out is written bare, `.Yes`, as
  `.None` is; `.Yes()` is the error "write `.Yes`". A function keeps its
  parentheses: `open_heap()`.

**An erased callee.** Every written binder is positional; every implicit
one is left out, or written `name = e` after the positional entries.

- `_` in the place of a positional binder asks the checker, for this one
  call.
- A `type`, a function whose result is a type, a constructor of a type of
  class `ghost`, a tuple of a tuple type of class `ghost`, and a value of an
  erased function type written as the type of a field or a binder,
  `trichotomy: ghost function (a: T, b: T)`, are erased callees under the
  same rule. A field of such a constructor that its result or a later field
  fixes is written `= _`, as `k` of `Step` is (section 2.4).
- Conversion ignores the names of binders, their defaults and which of them
  are implicit: two function types that differ only in those are one type. A
  call reads the roles of the type it goes through. An instance that gives
  `decide_order_of_natural`, declared `(a: Natural = _, b: Natural = _)`, to
  the field `trichotomy: ghost function (a: T, b: T)` fits it, and
  `order.trichotomy(x, y)` follows the field while a direct call of
  `decide_order_of_natural` follows its declaration.

```
public natural_less_or_equal_is_transitive = function (a: Natural = _, b: Natural = _, c: Natural = _, ab: a <= b, bc: b <= c) -> a <= c { ... };
public nth = ghost function (T: Type = _, items: List(T), index: Natural, in_bounds: index < length(items)) -> T { ... };

natural_less_or_equal_is_transitive(successor_keeps_less_or_equal(h), k)            // a, b and c are `= _`: found from the proofs
natural_less_or_equal_is_transitive(successor_keeps_less_or_equal(h), k, c = m)     // when nothing determines c
nth(items, index, in_bounds)            // T is `= _`; items, index and in_bounds are positional
nth(items, index, _)                    // the checker decides in_bounds, this once
every_natural_is_accessible()                                // n is `= _`: from the expected type
power_of_two(64)                                // w has no default: positional
.Step(rest)                                      // k is `= _`, found from the type of rest
.Step(rest, k = k)
.Prepend(x, rest)                          // List is a `ghost type`; T is `= _`
ArrayList(items)                              // T is `= _`, A and instance the defaults
ArrayList(items, A = mine)                    // A by name, instance the default: mine's home
ArrayList(items, T = u64)
at_offset(at, from, count = k)          // count is `= _`: by name, or from the expected type
Access(at, value)                       // T is `= _`, part the default
Access(at, value, part = 1/2)           // part by name: it has a default
Allocation(at, by = libc)                    // by by name: it has a default
Equal(a, b)                                // T is `= _`
Option(u64), List(T), NaturalLess(a, b)          // no default: every binder positional
```

**`_` at a call.** `_` in the place of a written binder that does not run
asks the checker for it, at this call only, as `= _` would at every call:
`nth(items, index, _)` at an erased callee, `name = _` at a counted one. In
the place of a token it asks the search. In the place of a binder that runs it is
LUS2021: what runs is written. `name = _` for an implicit binder of a
counted callee asks what leaving it out asks, and is the error below; in a
signature, at an erased callee, it is a binder with no name (below).

**One spelling.** Four errors keep one way to write a call and its
declaration. Each carries its fix, an edit, where one exists (section 8):

1. An entry for a `= _` binder that the checker finds there, from the
   other entries, the expected type, a decision or the table: "leave it
   out" (LUS2052). The checker tells it by checking the call again with the
   entry left out: what it finds is compared with what is written, and
   every other binder has to stand for the same local as before. The
   checker asks it only of a call it can tell it of from the call alone: a
   call that leaves no token to the search, which answers where the
   statement ends; that has no lambda among its entries, which is checked
   when its type is known; and whose result is no type, since in a type a
   `match` refines the terms the type writes, and the term the checker finds
   is another term of the same value. The fix takes the entry out.
2. An entry that gives a default its own value at that call: "leave it out"
   (LUS2052), with the same fix.
3. `= _` on a binder of a function that nothing finds (LUS2053): no later
   binder and no result mentions it, so unification has nowhere to invert,
   a `match` that the arguments of a call may make reduce and the record of
   a projection included; and it is no proof, token or key
   that the checker decides or searches: its type is data, a sort or a
   former that takes no value, and it is no key of the table. Every call
   would write it, so it is written. The fix takes `= _` off. A type
   former, a function whose result is a type, a constructor and a tuple
   type are applied in the types the checker unifies, and their application
   gives each binder back, so the error is that of a function whose result
   is no type alone.
4. A default on a binder that runs, `= _` included (LUS2022). The fix takes
   the default off.

The result counts among what fixes a binder: a lemma used against a goal
takes its arguments from the goal, as `natural_less_or_equal_is_transitive`
does above. Where no call has a goal, as at `trichotomy`, the declaration
writes the binder positional: `trichotomy: ghost function (a: T, b: T)`.

**Order.** The entries of written binders, named at a counted callee and
positional at an erased one, come first, in the order of the declaration:
"`count` comes before `buffer`". The entries of implicit binders come after
them, in the order of the declaration: "`T` is erased; write it after
`capacity`". Entries by name out of that order mean what they say: the error
is LUS2020, the call is checked, and the fix writes them in order. A
pattern on a runtime value takes its fields by name, those that run first
and the others after them, each in the order of the declaration, whatever
their defaults (section 2.6). A pattern on a module is in any order
(section 2.9). An entry not written as the callee asks is LUS2020.

The entries are checked in the order of the declaration, but an implicit
entry that is written is checked before the others, so that what it fixes
is known to them. A token the program names for a binder declared `= _` is checked in its place, as a found binder that is left out
is answered where the call ends: an address the call writes before it is
its address, and a token at an address proved the same is cast along that
proof (section 3.4), as a token the search finds is (section 4.6).

**A call the checker writes.** The checker writes calls of its own: the
call that an operator stands for (section 2.12), the value the search builds
(section 4.6), and what joins the parts of an async function (section 2.5).
Such a call gives what it gives and leaves out the rest, and a written
binder that does not run is found there as a `= _` one is: a token by the
search, any other by what finds it. None of the errors of one spelling is
the checker's own.

**What is left out.** A slot the entries do not fill, an implicit binder
the call leaves out or a written one given `_`, is found, in this order. A
token, a binder declared `tracked`, is answered by the search of section 4.6,
and by nothing else. Any other binder is found by unification
with the other arguments, with the tokens the search found and with the
expected type; then, when its type is a goal form, by the sections of 3;
when its type is a trait of the table at a number, from the table of
instances (section 4.7); when its type is a fact that the search reads, by
the search (section 4.6); and when it is a proposition of the call, by a
hypothesis in scope (below). One that is still open and has a default
takes it (below). What is still open is the error "cannot infer `name`;
write `name = ...`" (LUS2002). A binder that runs is never found.

**A proposition left out.** A binder left out is a **proposition of its
call** when three things hold. Each is read off the signature:

- It is no key, and its type is of class `ghost`.
- Its type is stated of values. It is a `type` or a declared former with a
  parameter or an index that is no type, as `Chained(nodes, before, after,
  items)`, `ViewLe(a, b)` and `Equal(a, b)`; or a `type` with no constructor,
  as `Empty`; or a function type to one of these, as a `Not`. A type that
  takes no value, `Natural`, `List(T)` or `MemoryOrder`, is data: which value is given
  says something, and it is never searched. A call that computes to a type
  is read as that type, and one that is stuck is no proposition.
- Nothing else in the signature mentions the binder: not the type or the
  default of another binder and not the result type, under any function.
  For a constructor the result is its indices, and a field of a tuple is
  read against the fields after it.

So the call has one type whichever proof it gets. Such a binder that the
call leaves out, and that unification left open, is answered this way:

- A type that is a goal form of section 3 and holds no unknown is decided
  there. It is not searched: the decisions read the hypotheses themselves,
  and the error is theirs.
- Any other type that holds no unknown is answered where the call ends, by a
  **hypothesis in scope** whose type converts with it: an erased variable, a
  field of a record or of a tuple in scope, at any depth, or a fact that a
  statement left with no name (section 2.7). Any proof says the same, so the
  innermost is taken. Finding one uses nothing.
- A type that still holds an unknown waits for the end of its statement.
  There it is asked after the tokens (section 4.6): a hypothesis fixes only
  what no argument, no token and no expected type fixed. A token whose type
  is stuck on an unknown is asked after the propositions, since no token
  answers it before that unknown is fixed: `held: tracked match b { .Yes { Q }
  .No { Unit } }` is `Unit` once `h: Says(b)` is answered by `s:
  Says(.No)`. The hypotheses that
  unify with the type answer when they all state one proposition, and that
  one fixes the unknown. Where they state several, nothing is chosen:
  "cannot infer `fits`: `k`, `h` are each a `Fits(_, _)`; write `fits =
  ...`" (LUS2002).
- A binder that no hypothesis answers stays open: it takes its default, or
  is "cannot infer".

The checker writes the hypothesis as the argument, as the program would
have: `fits = h`. `_` in the place of a positional binder of an erased
callee asks the same.

```
public external at_mono: tracked function (P: tracked Type, a: View, b: View,
                                      less_or_equal: ViewLessOrEqual(a, b), kept: At(P, a))
    -> (kept: At(P, b));

// carries: ViewLessOrEqual(old, now), the only ViewLessOrEqual(old, _) in scope
atomic.at_mono(kept = seen);                     // `seen` fixes `a`; `carries` answers `less_or_equal` and fixes `b`
(kept = moved) = atomic.at_mono(less_or_equal = carried);   // two `At` in scope: `less_or_equal` says which view, and so which token
```

**Defaults.** A binder written `name: T = e` has a default: a call that
leaves it out gets `e`. A default goes only on a binder that a call may
leave out: one that does not run, a key (section 2.15), or any binder of an
erased callee, a `type` included. On a binder that runs it is an error:
"`u64` runs; a value that runs is written at the call" (LUS2022), `= _`
included. A token takes `= _` and no other default: the search finds it, or
the call names it. The default `_`, `name: T = _`, says that the checker
decides the binder at each call that leaves it out, as `_` in its place
would: by unification, by a decision of section 3, from the table, by the
search, or by a hypothesis in scope. It is how a former asks a fact of a
call that no entry fixes, as `objective: Objective(T) = _` asks the
objectivity of `T` (rule 4 of 1.3). A bare entry of a result takes one as
any field does: `-> (got: T, read = _)`. `e` is elaborated
at the declaration under the binders before it, and only those. Its type is
inferred there, and not checked against the binder's type, which may mention
binders that only a call fixes. At each call that leaves it out, once the
other entries are known, `e` is put in and checked against the binder's type
at that call; one that does not fit is an error at the call, which names the
binder and its value (LUS2022).

`ArrayList` declares `A: Allocator = memory.malloc, instance: A.Instance =
A.home(.Unit)` (section 4.7): the default of `inst` mentions `A`, and is put
in at the `A` the call has. So `ArrayList(items)` takes `malloc` and its one
instance, `heap_instance`, a `ArrayList` of another allocator writes it by
name, `ArrayList(items, A = mine)`, at its home, and a `ArrayList` on another
instance of it writes that too, `ArrayList(items, A = mine, instance =
place)`. The same holds for constructor fields,
tuple fields, lambda binders and loop states.

An implicit binder may have a default. Unification comes first: the default
is what the call gets where nothing in its statement fixes the binder, and it
is put in where "cannot infer" would be the error. `fence` declares `P:
tracked Type = Unit` and `Q: tracked Type = Unit` (section 4.10): at
`.Acquire` the `Pending` that is found fixes `P`, no type of the call
mentions `Q`, and `Q` is `Unit`. `bound: Natural = 0` of `trade.make` is one too
(section 4.9).

The default of an erased callee goes in once its entries and the expected
type are in. The default of a counted callee goes in where its statement
ends, once the tokens and the hypotheses that answer the propositions of the
call fixed what they fix. What still waits on it is then asked again: the
`state: A.State(instance)` that `array_list.new` asks is found once `A` is `malloc`
and `instance` its home. A binder whose type is a former of a key, as
`A.State(instance)` is with `A: constant Allocator`, is a token or a value by the
key the call fixes: a token is found so, and a value is written by the call
(section 4.7). A later
statement never changes what a call took. With `mk = function (n: Natural = 0)
-> Is(n)`, `w = mk();` gives `w` the type `Is(0)`, and a later `w` where an
`Is(5)` is expected is a mismatch.

A call from inside the definition's own body, through `self`, a label or a
name of its cycle of forward declarations, that leaves out a binder with a
default does not get `e`: the checker finds it as it finds an implicit
binder, or the message says to write it, `fuel = fuel.below(p)`.

**Keys.** A key, `name: constant T`, is written at a call as any binder is:
by name where it has no default, and left out where it has `= _` or `= e`.
What is found or written has to be closed (section 2.15).

**`_` in a signature.** In the type of a parameter, `_` in the place of an
argument of class `ghost` is a binder with no name, new at each occurrence:
`read: Access(vector, held, part = _)` takes an access of any part, and two
`_` are two binders. A name in a type always refers to something declared,
so a binder that is mentioned twice is declared with a name. In the tuple
type of a result, `_` in the place of an argument of class `ghost` is a field of
that tuple with no name: `-> (piece: Access(element, _))` gives an access
whose content the result does not name. A result that is no tuple has no
field to add, so it writes no `_`: `-> Frozen(at, _)` is an error, and the
result names its content or is a tuple. In a body `_` is a hole (below).

**A written trace where one is found.** A function value whose type writes
the trace of its `Host`, as `puts` writes `Host(.Prepend(.Put(bytes), done))`,
stands where a function type is asked that differs from it only in giving
`Host(append(_, done))` (section 4.2). The checker writes the lambda that
calls it there, and finds its `_` from what the call gave, as at an exit.
The reverse is a type mismatch (LUS2001): the trace of a function whose
body finds it is no part of its type, so it does not stand where its events
are asked. The message says to write the trace in its signature.

```lus
(Event, Host, Text, puts) = std.effects;
(Pointer, Part, Access) = std.memory;

Say = function (done: List(Event), host: Host(done), text: Pointer(Text), bytes: ghost Text, part: Part,
                read: Access(text, bytes, part = part))
    -> (host: Host(append(_, done)), read);

Exact = function (done: List(Event), host: Host(done), text: Pointer(Text), bytes: ghost Text, part: Part,
                  read: Access(text, bytes, part = part))
    -> (host: Host(.Prepend(.Put(bytes), done)), read);

shout = function (done: List(Event), host: Host(done), text: Pointer(Text), bytes: ghost Text, part: Part,
                  read: Access(text, bytes, part = part))
    -> (host: Host(append(_, done)), read) {
    puts(text);
};

twice = function (done: List(Event), host: Host(done), say: Say) -> (host: Host(append(_, done))) {
    say(text = "hello");
    say(text = "again");
};

exactly = function (done: List(Event), host: Host(done), say: Exact) -> (host: Host(append(_, done))) {
    say(text = "hello");
};

main = function (host: Host(.Nil)) -> (host: Host(_)) {
    twice(say = puts);       // the checker writes the lambda around `puts`
    twice(say = shout);
    exactly(say = puts);
    exactly(say = shout);    // error: its events are found, not written (LUS2001)
};
```

**Some value of a type.** A `type` written with its value parameters left
out is the type of some value of it, a **some-type**: `ArrayList(T = u64)`
is a `ArrayList` of `u64`, whatever its `items`. A
bare former where a type is expected is the same: `Stack` is a `Stack` of
any `items`. Only a `type` leaves parameters out: a declared former keeps
its arguments, `Pointer(Array(u64, 4))`. Only value parameters are left out.
Every value parameter of a type former is erased there, whatever the class
of its type: a former is an erased callee, and a type only mentions a value
(rule 1 of 1.3). So each may be left out: with `Arc = type (T: free Type = _,
value: T) { ... }`, `Arc(T = T)` is an `Arc` of some `value`. A parameter
that is a type is written, by position where it is positional and by name
where it is implicit, so a former with a parameter that is a type has no
some-type by its bare name: the bare name is the former. `Guarded(P = Q)`
of `mutex.lus` is a `Guarded` over `Q`, of some tickets and in some
`state`. A former with every positional parameter written leaves none out.
A parameter with a default takes it, and an implicit parameter that those
fix is found as in any call, and is not left out: in `ArrayList(T = u64)`,
`A` is `memory.malloc` and `instance` is its home, `heap_instance`. A
`ArrayList` of any `items` on an instance `place` of another allocator is
`ArrayList(T = u64, A = mine, instance = place)`.

A some-type is a tuple type (section 2.13): the parameters left out, each an
erased field, in the order of the declaration, then the value, in a field
named `self`. `ArrayList(T = u64)` is `ArrayList(items, T = u64)` in the field `self`,
with its `items` before it. `self` is a reserved word, so no field of the
source has that name: a tuple type is a some-type exactly when its last
field is named `self`. A tuple type that the source writes with erased
fields, `(k: ghost u64, v: Point)`, is no some-type. It is a record, and an
access to a cell of it is cut field by field (section 2.10). When no
parameter is left out a some-type is the type itself: with `Pool = type (A:
Allocator = memory.malloc) { ... }`, `Pool` is `Pool(memory.malloc)`.

- A value of the full type where the some-type is expected is packed: the
  parameters left out are read off its type.
- A path, a pattern or a constructor on a some-type goes through to the
  value: with `held: ghost ArrayList(T = T)`, `held.count` is the `count` of the `ArrayList`,
  `.ArrayList(count, capacity, buffer) = held;` takes it apart, and `.ArrayList(count = 0, capacity,
  buf)` where a `ArrayList(T = T)` is expected builds the `ArrayList` and packs it.
- The cut of an access to a cell of a some-type goes through to the fields
  of its value: the parameters left out are erased and are no cell (section
  2.10). Where the access states the content, a field whose type names them
  is cut at the parameters it states.
- A parameter left out is reached by its name: `held.items`. So a `type`
  whose parameter and field share a name is an error at its declaration,
  and an index is a parameter there (LUS2037, section 2.4).

A `Pointer` is written over a some-type, `Pointer(ArrayList(T = u64))`: the parameters
left out are erased and are no part of what the address points to (section
2.10). Where an access to the cell, or the shell of its cut, states that it
holds `.Initialized(value)`, the address is also a `Pointer` of the full type at the
parameters `value` packs, and is given where that type is asked: the address
of the value at those parameters (section 2.10).

**Lambdas.** A lambda's parameter list is positional (section 2.5). It lists
the binders a call writes, the written ones of its type, named at a counted
callee and positional at an erased one, and binds an implicit one by name
when it needs it: `function (smaller, y = pair) { ... }`. An implicit
binder it does not bind is in scope with no name. A lambda that leaves out
a written binder that does not run is LUS2054, with the fix that writes `=
_` at the binder's declaration in the function type. A lambda for a tracked
function type follows the same rule, and is `function () { ... }` when
every binder of the type is implicit: the `step` of `trade.make` in `lend` of
`array_list.lus` is `function () { }`, with `kept` and `give` in scope with no
name (section 4.9). One that needs a token by name binds it: `function (kept
= rest) { ... }`.

Two lambdas are the same function when their binders are the same, type for
type, implicit for implicit, key for key, and their bodies are the same
under the same variables. A mark is part of a type, so it is compared with
the type. Names, defaults and whether an entry is named or positional are
not compared. A lambda and a value that is not one are compared applied to
the same fresh variables.

Two `match`es of one term that do not reduce are the same when they wait on
the same value and what their motive and branches read of their scope is
the same. A variable they read whole is compared whole; one they read only
through fields is compared at those fields; one they do not name is not
compared. With `set_wait_flag_is_held(state: Pieces)` a `match` on `state.book`,
`set_wait_flag_is_held(rest)` and `set_wait_flag_is_held(.Pieces(variable_join(.Free, rest.book), n))`
are the same while `rest.book` is unknown: the branches read `state.book`
only, and it is `rest.book` in both.

**Constructors.** A constructor is written `.name` and takes its type from
where it stands: the expected type in an expression, the matched type in a
pattern. The type is the former exactly, with no look-through: `.None`
where `Option(ArrayList(items))` is expected is `Option.None`, and where a tuple
type is expected it is an error (LUS2024). A some-type is the one tuple type
a constructor goes through (above). The parameters of its `type` are never
written; they come from the expected type: `.Nil`, never `.Nil(u64)`.
`.Some(y)` against `Option(?T)` solves `?T` from `y`.

`Type.name` is the full name of a constructor. It is written where nothing
gives the type: a binding with no type, an argument whose parameter type is
a bare `T`. It needs `Type` in scope, and it is allowed where `.name` would
resolve too. A bare name is never a constructor: in an expression it is a
local, a definition or a module. A misspelled constructor, `.Nill`, is an
error that lists the constructors of the type (LUS2024). `.Some` with no
type around it is an error that says to write `Option.Some` or to declare
the type of the binding (LUS2025). A constructor is not a function value:
where a function is wanted, the program writes the lambda
`function (x) { .Some(value = x) }`.

**What is checked last.** An argument that takes its type from where it
stands, a constructor `.name`, a number, a lambda, a tuple, a `match` or a
`loop`, is checked after the other arguments when its type is still
unknown. Implicit arguments written by name are checked before the other
arguments, so in `cast(value = content, Family = function (x) { ArrayList(x) },
eq = same)` the family is known when the type of `content` is compared with
`Family(from)`. A lambda for a tracked function type whose type still holds
an unknown after the other arguments is checked after the tokens of its call
are found (section 4.6): its tokens are its binders, and a token that the
call finds may be what fixes their types. In `atomic.at_step(Q = Guards(...),
step = function () { ... })` the `kept` that is found fixes `P`, and the body
of `step` then finds its tokens in `held: P`.

**Unification.** Unification is higher-order pattern unification: an
unknown applied to distinct bound variables is solved, and any other
equation waits until the rest fixes it. An unknown that stands for a value
in the program is solved only by what holds where it stands: an equation
made inside a `match` branch that the unknown was made outside of rests on
what the branch taught, and waits.

Erased unknowns get one more step: two applications of the same defined
function that do not reduce are unified argument by argument, so
`append(left, right)` against `append(take(n, items), rest)` gives both
lists. The step may choose one solution among several; the solution is
checked like any term. It is taken last and in one way, so that two
checkers agree. When nothing else can move, the checker takes the first
waiting equation, in the order of the source, whose two sides are stuck
calls of the same defined function, that mentions an unknown, and whose
unknowns are all erased. It replaces it by one equation for each pair of
arguments, left to right, and goes on. It never goes back on a step: when
the new equations fail, the error is the mismatch of the equation it
started from.

Unification goes under `contents` of the prelude, which is injective.
`contents(x)` against `contents(y)` gives `x` as `y`. `contents(x)` against
a list whose cells are all `.Initialized` gives `x` as the list of their values. So
the `items` of a signature is found from an access whose content is
`contents(items)`, or the list of full cells of a local array.

An equation that still waits when the definition ends is not a mismatch:
the error is "cannot infer" for the oldest unknown left, with the equations
that wait on it.

**Holes.** `_` in place of an expression is a hole: the checker finds the
value as it finds a slot left out, by unification first, then by the
sections of 3, and in the place of a proposition of a call by a hypothesis
in scope (above), and a hole that nothing fills is "cannot infer". It stands in
an erased position only: a proof, an index, a type, a positional slot of an
erased callee. In a position that runs or is tracked it is an error, and the
message shows the value unification would give: "write `head` here"
(LUS2021). A token is never a hole: the search finds it, or the call names
it. `_` as the entry of a call is the one exception: in the place of a
token it asks the search, as `= _` would (above). A hole whose type is a function into a goal form of section 3 is
decided under its parameters, which become atoms: `function (n) { _ }` may
be written `_`. A hole whose type is `Unit` is `.Unit`. `_` in a pattern
ignores a field (section 2.6).

**Messages.** A message prints a type as it is written, implicit arguments
left out: `ArrayList(items)`. When the two sides of a mismatch would print the
same, the checker finds the first argument that differs and prints that one
by name on both sides, and nothing else (LUS2001).

### 2.4 Inductive types

`type (params) { constructors }` is an expression whose value is a type, or a
function returning a type when it has parameters. Inside it `Self` names
the type being defined. A constructor declares its fields and, optionally,
its exact result type; when omitted, the result is the type applied to its
own parameters.

```
public Natural = type {
    public Zero,
    public Successor(predecessor: Self),
};

public Reach = proposition type (from: Natural, to: Natural) {
    public Stay: Self(from, from),
    public Step(k: Natural = _, rest: Self(from, k)): Self(from, .Successor(k)),
};
```

`type Name (params) { constructors }` also binds `Name`, a label, for a `type`
nested in this one that has to reach it past its own `Self` (section 2.2).

**A `type` in a block.** A `type` may be the value of a binding in a block,
in a body as anywhere. Its former is named after the binding. It may
mention the names in scope there, as a type mentions any value (rule 1 of
1.3): each name it mentions, and each name the type of one of them mentions,
is a parameter of the former, before the declared ones and in the order of
the scope, the same in every constructor. The binding is the former applied
to those names as they are in scope, and `Self` inside is the former applied
to them too. So

```lus
f = function (T: Type) -> Type { Holder = type { Hold(value: T) }; Holder };
```

makes a former over `T`, and `Holder` is that former at the `T` of `f`. A
call never writes those parameters: `.Hold(value = x)` takes them from the
type its place asks for, as it takes any parameter (section 2.3). Nothing of
this runs: a former is erased.

A hole in such a `type` is decided at the end of the `type`, with the
hypotheses in scope there (section 3.1, "When"). Each local that its solution
reads is a parameter too, after the names the text mentions, in the order of
the scope, with each name its type mentions. In

```lus
f = function (k: u64, small: natural(k) < 10) -> Type {
    Holder = type { Hold(cells: Array(u64, machine_integer_sum(a = k, b = 1).sum)) };
    Holder
};
```

the proof that `machine_integer_sum` leaves out is decided from `small`, so the former
is over `k` and `small`. Inside the `type` a fact of a local that is a
parameter is read through the parameter. A hole that fails there is the error
of that hole.

Each parameter is a *parameter* (the same variable in every constructor's
result) or an *index* (varies). The parameters are a prefix: once one is an
index, the ones after it are too. The classification is read off the text
of the results, never off what the checker inferred. Inside the
constructors only the parameters are names. The name of an index stands
for nothing there: a constructor binds its own erased field for it, as
`Step` binds `k`, so a constructor of a type that has an index writes its
result type.

A type with one constructor is a record; a type with several is a variant; a
type with none (`Empty`) has no values. There is no other construct.
Constructor names belong to their type (section 2.3), so two types may use
the same one.

**The class of a `type`.** It is read off the fields of its constructors, as
the two answers of section 1.1:

- It is used once when a field is: a field of class `linear` or `tracked`.
- It is in the program when a field is, a field of class `free` or `linear`, or when
  it is used once and needs a tag: it has more than one constructor whose
  result types unify (section 3.3).

So a `type` with no field of class `free`, `linear` or `tracked` is `ghost`, and one
with a field of class `free` and none used once is `free`. A `ArrayList`, three words
and the tokens of its buffer, is `linear`. One constructor over tokens and facts
only is `tracked`. `Option(Access(at, value))` is `linear`: its two constructors
need a tag to be told apart. A recursive type starts at `ghost` and is raised by
its fields, so `Natural` above is `ghost`. A field whose type is an application that
does not reduce counts as rule 2 of 1.3 says, so a proposition over a
relation that is a parameter writes the relation `-> ghost Type`, or is declared
`ghost type`.

A mark before `type` states the class instead:

- `ghost type` is always accepted: `List = ghost type (T: Type) { Nil, Prepend(head: T,
  tail: Self(T)) }` is specification data, whatever `T` is. The mark sets
  the class a binder has when nothing is written on it, and such a binder
  holds every field at `ghost`. A binder that writes `tracked` holds the fields
  as the table below says, so a list of tokens is `nodes: tracked
  List(Entry)`. Inside a value held `tracked` the mark is not looked at: a
  field whose type is a `ghost type` is read by its own fields, at any depth
  (below). A field that writes `ghost` is held at `ghost` there as everywhere. So a
  proposition whose fields mention a list of tokens writes `ghost` on them:
  `Link(entry: ghost Entry(id), rest: ghost List(Entry(id)), ...)` of `Chained` in
  `linked_list.lus`. With the mark, no field of the proposition may be used once,
  and it stays a fact in a tuple of tokens and in a tracked function. Without
  it the proposition is read as a list of tokens is, and a value of it is
  counted wherever a value held `tracked` holds it.
- `tracked type` is a token that a module makes. It has no bytes and no tag,
  and with its constructor private only its module makes one and takes one
  apart. `Holds` in `chain.lus` is one: it holds the access and the `Allocation`
  of every node. A field of class `free` of it is held at `ghost` (below), and may
  write `ghost`: it is then implicit in the constructor, where without the mark
  it is named (section 1.2).
- `linear type` is always accepted: `Fd = linear type { Fd(raw: u64) }` is a resource
  made of copyable data, and with its constructor private only its module
  takes it apart.
- `free type` is an error (LUS2018) when a field is used once, and is accepted
  otherwise: `Decision = free type (P: ghost Type) { Yes(proof: P), No(refutation:
  Not(P)) }` is a tag that runs, though its fields give the class `ghost`.

**Taking a value apart.** A field of class `c`, in a value held at `m`, is
held at this class:

| held at `m` | `c` is `free` | `c` is `linear` | `c` is `tracked` | `c` is `ghost` |
|---|---|---|---|---|
| `linear` or `free` | `free` | `linear` | `tracked` | `ghost` |
| `tracked` | `ghost` | `tracked` | `tracked` | `ghost` |
| `ghost` | `ghost` | `ghost` | `ghost` | `ghost` |

So a `free` field of a value used once is copyable, a token inside a value in
the program is a token, and every field of an erased value is erased. In a
value held `tracked` nothing is in the program: a field of class `free` is only
mentioned, and a field of class `linear` is held `tracked` in its turn, with no
tag. With

```
Entry = type { Entry(at: Pointer(Node), value: ghost Node, access: Access(at, value), allocation: Allocation(at)) };
```

an entry of `nodes: tracked List(Entry)` holds its `access` and its `allocate`,
and only mentions its `at`. In a value held `tracked`, the class `c` of a
field whose type is a `ghost type` is the class that the fields of that type
give with the mark left out, and so at any depth. The `tail` of that list is
a `List(Entry)`: it is held `tracked`, a list of tokens in its turn. A field
of type `Natural` or `List(u64)` is held at `ghost`. Building a value follows the
same table: each argument of a constructor is counted at the class its field
is held at where the value is built.

**Constructor fields.** A constructor is a callee, and its entries follow
the class of its type (section 2.3): `.Some(value = x)` and `.Yes` for a
type that is not of class `ghost`, `.Step(rest)` and `.Prepend(x, rest)` for a `proposition
type` and a `ghost type`. A pattern follows the same class (section 2.6).

**A default on a parameter.** A `type` is an erased callee, so any of its
parameters may have a default (section 2.3): with `A: Allocator =
memory.malloc` in the parameters of `ArrayList`, `ArrayList(items)` is `ArrayList(items, A =
memory.malloc)` (section 4.7).

**Parameters left out.** A former written with no positional argument is the
type of some value of it (section 2.3). A parameter left out is reached
through such a value by its name, `held.items`, as a field is. So a
parameter and a field of one `type` never share a name, and neither do an
index and a field (LUS2037).

**Positivity.** `Self` may appear in a field only in a strictly positive
position: as the type of the field, or as the result of a function type,
never as a parameter of one (LUS5004). `Accessible` in the prelude is the one
library type with a field of the second kind. The check is made after type
formers are unfolded, so `Not(Self)` is caught. The same goes for every type of a
cycle of forward declarations.

`Self` inside an argument of another type former follows that former. For a
`type`, the checker reads from its body whether the parameter is only used
in strictly positive positions, so `List(Self)` is accepted. A declared
former has no body. It is taken to be strictly positive in its parameters
of type `Type`, and that is part of what the declaration assumes:
`Option(Pointer(Self))` is accepted, which is what a linked structure needs.
`Self` inside any other argument is rejected: with a declared
`Family: function (F: function (n: Natural) -> linear Type) -> linear Type`,
`Family(function (n) { Self })` is.

The library says which of its declared formers read an argument of type
`Type` as no value of that type, and those are not positive in it. `Self`
there is rejected, as to the left of an arrow:

- the `Give` of a `Trade`, the left side of a wand: whoever holds the trade
  gives a `Give` to get the `Get` (section 4.9), so `Trade(Self, Unit)` is
  rejected and `Trade(Unit, Self)` is accepted;
- the argument of `Splits`, `Objective`, `Capturable` and `NoMask`,
  judgments that read a property of the type (sections 2.5, 3.7, 3.8, 4.8).

Every other argument of type `Type` of a declared former of the library is
positive: that of `Pointer`, `Array`, `Unaligned`, `Access`, `Shell`, `Frozen`,
`Allocation`, `Exposed`, `At`, `Own`, `Prophecy` and `Thread`, the content of
`Invariant`, and the `Get` of a `Trade`. Each holds values of the type, or
holds them under a stamp or behind a name. A declared former of a program
is positive in each of its arguments of type `Type`, which is part of what
its declaration assumes.

In such an argument the parameters of a constructor are not read, at any
depth. They are the parameters of the type its value has there, which the
arguments before it and the fields around it fix, and those are read where
they stand. So `Access(at, .Uninitialized)` with `at: Pointer(Option(Self))` is
accepted: `.Uninitialized` is a `Content(Option(Self))`, and `Option(Self)` is the
argument `T` of `Access`, which is a `Type`. The fields of a constructor
are read, so `Self` held as a value in such an argument is rejected. A
token or a fact follows the same rules as any declared former: in
`Invariant(n, (k: ghost function (x: Self) -> u64), .Atomic, 1)` the content is
of type `tracked Type`, and `Self` stands to the left of an arrow in it.

**Under a `match` that does not reduce.** A `match` stuck on its scrutinee
stands for one of its branches, and the fields and parameters before it say
which. `Self` may stand in its branches when all of these hold:

- No type of the definition or of its cycle occurs in the scrutinee, nor in
  the type of a local it reads, nor in the type or the body of a global it
  reads. No constructor of such a type stands in it, and it is no `match` on
  an address. So which branch it is never depends on what is being defined.
- None occurs in the type of the `match`, nor in the hypotheses of its
  branches.
- Each branch, and the catch-all, is strictly positive by the rules of this
  section, a `match` in it by this one. A call of a definition at the top
  level met inside its own body is read as below. A `match` that one of
  its own branches reaches again, through a local function that calls
  itself, is refused.

```lus
(Pointer) = std.memory;

Kind = free type { Number, Nested };
Node: Type;
MailOf = function (k: Kind) -> Type { match k { .Number { u64 } .Nested { Node } } };
Node = type { Node(kind: Kind, box: Pointer(MailOf(kind))) };
```

`MailOf(kind)` opens to a `match` on the field `kind`, and `Node` stands in a
branch where a field may stand, so `Node` is accepted. A branch
`function (x: Node) -> u64` is refused, and so is a `match` on a field of type
`Node`: a value being defined would choose the branch. Any other term that
does not reduce and holds an occurrence is refused, since nothing says where
the occurrence stands: a variable applied, `F(Self(F))` with `F` a parameter,
and an opaque definition applied.

**Through a definition that calls itself.** A call of a definition at the
top level is opened, and its body read by these rules. A call of it met
inside that body, `Tuple(m, T)` in the body of `Tuple`, is not opened
again: it is read by the parameters the definition uses positively, as a
call of a `type` is. An argument for a parameter it uses positively is
checked by the rules of this section; every other argument holds nothing
being defined, read as the scrutinee of a stuck `match` is (above). The
definition uses a parameter positively where its body, read with each
parameter a variable of the type of its binder, holds that variable only
where these rules let `Self` stand, each call of itself in it read by the
parameters it uses positively. Which those are is found as for a `type`:
every parameter to start with, and each that fails taken away, until none
fails. Where the body names a type being defined, as `Below` below does,
that body is read once more with each parameter a variable, so that every
branch a call may take is read and not only the ones the opening took.

```lus
Tuple = function (n: Natural, T: Type) -> Type {
    match n { .Zero { Unit } .Successor(m) { (head: T, tail: self(m, T)) } }
};
Rose = type { Rose(count: Natural, children: Tuple(count, Self)) };

Node: Type;
Below = function (n: Natural) -> Type { match n { .Zero { Node } .Successor(m) { self(m) } } };
Node = type { Node(n: Natural, below: Below(n)) };
```

`Tuple` reads `n` as a scrutinee and uses `T` positively, so `Rose` is
accepted, and so is `Node`: `Below(n)` is `Node` at every `n`. With
`negation(n, T, U)`, a `match` on `n` whose branches are `function (x: U) ->
Natural` and `negation(m, T, T)`, `U` stands to the left of an arrow and `T`
is passed where `U` stands, so `negation` uses neither positively, and
`Bad(f: negation(k, Self(k), Natural))` is refused: `negation(1, Bad(1),
Natural)` is `function (x: Bad(1)) -> Natural`.

### 2.5 Functions

- `function (binders) -> T { body }` is a function with a declared type.
  Inside its body `self` names it, and that is how it recurses.
- `function name(binders) -> T { body }` also binds `name`, a label, for a
  function or a loop nested in this one that has to reach it past its own
  `self` (section 2.2).
- `function (binders) { body }` with no `->` is a function with no value.
- `function (patterns) { body }` is a lambda, whose parameter types come
  from the expected type.
- `function (binders) -> T` with no body is a function type.
- `ghost function` and `tracked function` are the same forms with their kind
  stated (section 1.2).

A `{` after the result type starts the body of the nearest `function`. In
`function (x: A) -> function (y: B) -> C { ... }` the body is the inner
function's, and the outer one is a type. To give the outer one a body, its
result type goes in a block, `function (x: A) -> { function (y: B) -> C } {
... }`, or is a named type.

Named definitions are the same expression bound to a name:

```
public natural_sum = function (a: Natural, b: Natural) -> Natural {
    match a {
        .Zero { b }
        .Successor(a1) { .Successor(self(a1, b)) }
    }
};

public NaturalLess = function (m: Natural, n: Natural) -> Type {
    .Successor(m) <= n
};
```

A function whose result is a type is a type former: it is unfolded when
types are compared, it is an erased callee (section 2.3), and it is only
usable in type positions.

**The class of a function type.** A function is erased, is tracked, or runs
(section 1.2). A function type is `free` when the function runs: a function
value that runs is a code address, always. It is `ghost` when the function is
erased or tracked: such a value is a lemma, a family or a move of tokens,
and nothing of it is in the program. A function type with no `->` runs. A
mark before `function` states the kind. `ghost function` is erased whatever the
result, and is how a function whose result is a bare type variable is
erased, as `nth` is (section 2.3). `tracked function` is tracked. `free
function` and `linear function` are errors (LUS2018).

A function type carries the marks of its binders: `function (x: ghost u64) ->
u64` and `function (x: u64) -> u64` are two types. Two function types are
the same binder for binder, mark for mark, and of one kind, under renaming,
as two lambdas are (section 2.3).

**Tracked functions.** A tracked function takes tokens and gives tokens, and
emits no code:

```
public external leak: tracked function (T: Type, at: Pointer(T), by: Region, part: Part, allocation: Allocation(at, by = by, part = part));
```

A call of it uses the tokens it takes and brings the ones it gives into
scope, and is nothing at runtime. Nothing of the program goes in or comes
out: its binders and the fields of its result are held as section 1.2 says,
a `free` one only mentioned. It admits any `match` (rule 5 of 1.3), and it ends
(section 2.8). It is called from a function that runs or from a tracked
function, and it calls no action that runs (rule 6 of 1.3).

**The result.** Parameters are taken, and the result is what is given back.
After `->` a parenthesized list is a tuple type, whatever its first entry
(section 2.13). A bare parameter name in it is a field of that name with the
parameter's type:

```lus
(Pointer, Access) = std.memory;

show = function (at: Pointer(u64), value: ghost u64, read: Access(at, value, part = _))
    -> (copy: u64, same: Equal(copy, value), read) {
    (copy = at.dereference)
};
```

`read` is taken and given back as it was. Nothing else gives a token back: a
token that a function takes and does not name in its result is used in the
body, or it is the usage error of 1.1. A token that comes back changed is a
field with its new type:

```lus
(Pointer, Access) = std.memory;

swap = function (a: Pointer(u64), b: Pointer(u64), x: ghost u64, y: ghost u64,
                 left: Access(a, x), right: Access(b, y))
    -> (left: Access(a, y), right: Access(b, x)) {
    t = a.dereference;
    mutable a.dereference = b.dereference;
    mutable b.dereference = t;
};
```

The body gives the named fields of the result, and the others are found
where it ends (section 2.3): `show` writes `copy`, and `same` and `read` are
found. When the result is a tuple type of class `tracked`, no field of it is
named and there is nothing to write: the body has no value, as the body of
`swap`, and the result is found at each of its exits. A call of such a
function is a statement (section 2.7).

**A function with no value.** `function (binders) { body }` without `-> T`
gives nothing back. Its body has no value, and a call of it is a statement:
`memory.deallocate_libc(at = text);`. Binding the result of such a call is an
error (LUS2027). Such a function runs: its type is not of class `ghost`. A token
it takes does not come back.

**Lambdas.** A lambda takes its type from context, and with it whether it
has a value. Its parameter list is positional: each entry is a name or an
irrefutable pattern (section 2.7), `function ((total, count), item) { ...
}`, and the lambda names its binders as it likes. A call through a function
value writes the names of the type the value has where it is called: in
`fold = function (f: function (accessible: S, item: T) -> S, ...)`, the body writes
`f(accessible, item = x)`, and the caller passes `f = function (total, value) { ...
}`. A call through a function value that is not known is no term, unless
the value is held at `ghost` and its type neither takes nor gives a value used
once (rule 6 of 1.3).

A lambda that runs captures erased variables only. A mention inside it of a
variable of the enclosing scope held at `free`, `linear` or `tracked` is an error
(LUS4004). What a lambda needs of the program goes in as explicit state
(section 4.5). So a lambda is a code address, as a named function is, and
nothing of the program stands behind a function value. A key is not a
variable of the program (section 2.15), so a lambda may mention one: the
definition is compiled once per value of its keys, and the lambda with it.

A lambda where an erased value is expected is erased: an argument for a
binder held at `ghost` whose type is an erased function type or a function type
that runs, and a lambda that is a type or a family. It only mentions the
variables of the enclosing scope, of any class, and LUS4004 is not for it.
With `block: Pointer(Block(T))` a parameter of a function that runs, `P =
function (name) { Inside(block, id, handles, name, value) }` is accepted there: `block` is
mentioned, as it is in any type.

A lambda for a tracked function type lists the binders that a call of that
type would write (section 2.3). Nothing of the program is in a tracked
function, so every variable of the enclosing scope that it mentions is
erased there: a `free` variable from outside is only mentioned, as a `free`
binder of a tracked function is, and no token from outside is used. Its
tokens are its binders, and its result is found where its body ends. Its
body counts them wherever the lambda stands. A function type that is
tracked is of class `ghost`, so the lambda is an argument for a binder held at
`ghost`, as `step` of `trade.make` is (section 4.9), and its body is tracked
all the same: each token it binds reaches exactly 1 (section 1.1).

**What no lambda captures.** A lambda captures no variable whose type
`Objective` refutes or does not decide (section 3.8), whatever its class,
but a lambda to a proposition or an erased lambda whose result is
objective (**Capture by the result**, below): an
`In`, an `Acquires`, a `Releases`, or a type that holds one in a field,
`(n: u64, seen: In(v))` as much as `In(v)`. What a lambda captures is a
path, as a use is (section 2.10): one that names `pair.n` captures that
field, a `u64`, and not all of `pair`. The type is read by the judgment
of 3.8, with one difference: what a lambda captures is held at `ghost` there,
and a part whose type is a declared type of class `tracked`, a token, held
at `ghost` is no resource and gives no fact, so it counts as objective. A lambda
that runs and captures a token is refused already (LUS4004), and a lambda
for a tracked function type uses no token from outside. So `held: ghost ArrayList(T = T)` is captured where
`Capturable(T)` is in scope, though the `Access` it holds is not objective,
and `(access: Access(at, value), seen: In(v))` is not: its `In` is a fact.
A type built of fields is read through them whatever its class, and a type
variable of sort `tracked Type` is read as below. Where that judgment does not decide a part, a type variable of any
sort, `T: linear Type` and `T: free Type` included, an application of a variable or
a call that does not reduce, the capture needs the fact `Capturable(P)` of
that part in scope, as a variable or as a field of one: the judgment of this
paragraph, named (section 3.8). A fact `Objective(P)` says more, and answers
too. With `T: free Type`, `item: T` may be `(n: u64, seen: In(v))` at a call,
so a lambda that mentions `item` needs `Capturable(T)`. A call with a known `T` decides that
fact as a hole, so only a generic definition that captures a value of a type
variable writes it, and its callers write nothing. A mention of such a variable of the
enclosing scope inside a lambda, in its body, in the type of a binder or in
what the checker solved there, is an error, in a lambda that runs, in one
for a tracked function type and in an erased one, in a function that runs
and in an erased function alike: a lemma may give a function value. The
variables that a binding, a branch or a lambda binds inside count as the
binders of the function do. The lambda takes the fact
as a binder, and its caller gives it. Where `Objective` is not decided for
the type of the variable, a type variable of any sort, an application of a
variable or a call that does not reduce (section 3.8), the capture needs the
fact `Capturable(P)` in scope. So what
stands behind a function value is true at every view, and a function value
is objective: it goes to another thread in a field, in the state of `spawn`
or in a content, as it is.

**Capture by the result.** A lambda whose type, given by its place or its
own, is a function to a proposition, or a `ghost function` to an
objective result, decided under its binders with the facts in scope, may
mention any variable of its scope, a fact of the thread included. `Not(P)`
is `function (proof: P) -> Empty`, a function to a proposition, so a
refutation captures freely whatever class its type is computed at. A fact of a thread holds at every view above the one it was had
at (section 4.10), and a value of an objective type is the same at every
view. So such a function, made at one view, holds at every view: used at
a view `w`, its argument holds at the join of `w` and the view it was made
at, as every type holds at the views above its own, its captures hold
there too, and what it gives there holds at every view, `w` among them. The refutation `function (back) {
order.irreflexive(a, order.transitive(a, b, a, less, back)) }`, whose
result is `Empty`, captures `less: order.Less(a, b)` and anything else
of the scope. A lambda that runs, a tracked one, a local function, and an
erased lambda whose result is not objective or not decided capture by the
rules above: a lambda that gives `In(v)` and captures an `In(v)` is
LUS4028.

A hole that the checker decides inside a lambda mentions what its goal
mentions and what the hypotheses it holds mention (section 3.1), and nothing
else of the scope: of a local whose fields alone they name, those fields. So
a fact of the thread that is in scope around a lambda
is no capture where the body does not name it and no hole of the body holds
it.

```
// in scope: seen: In(v), and a token At(At(Inner, v), w)
atomic.at_step(Q = Inner, step = function (held = stamped) {
    atomic.at_elimination(saw = seen, kept = stamped);    // error: `seen` is an `In`, a fact of the thread that holds it (LUS4028)
});
```

`step` of `at_step` runs under the view of its stamp, `w`, which need not be
above `v` (section 4.10). With `seen` captured it would give `At(Inner, w)`:
a token under a view that says nothing of the writes of `v`.

A lambda binds no `self`. Inside a lambda `self` is the innermost enclosing
`function` or `loop`: in `.Accessible(function (lower) { self(n1, _) })`, in
`every_natural_below_is_accessible` of the prelude, it is the enclosing function. A lambda's body is
never in tail position (section 2.14), so where the innermost one is a
`loop`, `self` inside the lambda is an error (LUS5002), and the message says
to label the enclosing `function` to reach it. A function that must recurse
on itself is written with a declared type.

**Recursion.** A function that calls itself, through `self`, a label or a
forward declaration, has to end: structurally on a parameter or a written
`fuel`, or by a measure the checker finds (sections 2.8 and 2.14). A tracked
function ends, whatever it calls (section 2.8).

**Async functions.** `name = async function (binders) -> T { body }` is a
definition of the top level, and nothing else is: `async` stands before the
`function` of such a definition only (LUS0005). Its value is a `Machine` of
`driver.lus` (section 4.11), a key: the checker makes the states of the body,
what it waits on in each, its slots, and its step. `T` may name the
parameters: it is read at the arguments the task started with. The result
waits in a cell of the frame until it is read, so `T` holds a value of the
program: a token alone is LUS2019, and goes back beside a value, `-> (value:
T, token: P)`.

- **Keys and arguments.** A binder of sort `Type` and a `constant` binder are
  parameters of the machine, and the other binders are its `Arguments`. The keys
  come first: a key after a binder that is not one is LUS2018, since the
  keys pick the machine and the type of a key names no argument. An async
  function with keys is a function from its keys to a machine, `function
  (keys) -> const Machine`, which the checker runs (rule 6 of 1.3), as `ArrayList`
  is a function from `T` to a type; the checker makes one machine for each
  instance, as it compiles a generic function once for each (section 5). A
  call writes the arguments, then the keys, by name, as any call writes an
  erased entry after the ones that run (section 2.3): `identifier(x = 5, T =
  u64)`. A key is found where an argument fixes it, and a bare literal fixes
  no integer type. A machine is a key like any other, so `retry(..., F =
  fetch)` takes the async function it runs. The machine at its keys,
`identifier(T = u64)`, is a value form (section 2.15).
- **A call.** `name(arguments)` runs nothing. It evaluates the arguments, finds
  the tokens as any call does, and gives a `Future(name, arguments)`, which holds
  the arguments and nothing else. `Future` is a `linear type`, so a future left
  on the floor is LUS4001: `.await` it or spawn it. Taken apart, `.Future(arguments
  = a) = fut;` ends it and gives the arguments back. Two futures built in a
  row run nothing until each is awaited or spawned.
- **`e.await`.** `e` is a request or a future. On a request, `e` of type
  `Request` of `driver.lus`, it is the reply, of type `Reply(e)`: the body
  stops there until the driver answers. A request a call builds is read
  through the equation the call gives with it, `(want, same: Equal(want,
  ...))`, so the reply names what was asked (section 2.6). On a future, `e`
  is any expression of a type `Future(F, arguments)` whose `F` is known at the
  instance: a call written there, `child(arguments).await`, a parameter, a local.
  It is the child's result, and the future ends there: the child runs in the
  slot of `F` in this task's frame, and this task waits on what the child
  waits on.
- **Where it stands.** An `await` stands in the body of an async function,
  where its value is bound at once, with nothing evaluated before it in the
  same expression:
  1. the value of a binding or of a statement, `x = e.await;` and `e.await;`;
  2. the end of a block, a body that is only `e.await` included;
  3. the scrutinee of a `match`, `match e.await { ... }`;
  4. the base of a chain of projections, `e.await.field` and `e.await.a.b`;
  5. a branch of a `match`, or the body of a `loop`, that stands in one of
     these.

  The operand of an `await` holds no other `await`. A binding of a field
  of the reply, `x = e.await.a`, is held as the reply is.

  Elsewhere it is LUS2043, and the error says which: outside an async body,
  inside an expression, where the fix is to bind it first, `x =
  g().await; f(a(), x)`, in a lambda, or in the start value of a loop's
  state. No state of the machine stands there, and a value evaluated before
  the `await` would be kept with no name.
- **What a stop keeps.** The state after an `await` keeps what the code
  after it reads by name, the tokens nothing used yet, and what the request
  names. It keeps, erased, every fact the checker holds of what it keeps:
  each hypothesis whose type is a fact of numbers (section 3.1) that names
  only kept values, or an equation of two addresses that does, as `index`
  gives of the address of a cell (section 3.2), and the definition of each
  kept local bound to a value, as an equation, but for a parameter whose
  type names a key, whose layout
  is known only at each instance, as an array's is (section 3.1). An
  address is one word at every instance, so a parameter `Pointer(T)` keeps its
  equation whatever `T` names. A value the type of a kept local names is
  kept, erased, and counts as kept for a fact: the alignment of the cell of
  a task whose type names a token the spawn took lives across the stop. A stop
  decides each fact again where it stands (section 3.1, "When"), and the code after it reads them as hypotheses. What the
  driver gives a step, its `Host`, the trace `done` the `Host` is at, its
  `Mask` and the thread, is found again after the stop and never kept. A
  step takes no `Blocking` (section 4.11): an async body that waits on
  another awaits a request. A kept local bound to a value that computes
  nothing from what the state holds in the program is kept erased, with its
  equation: a literal, a constant, a function, a constructor with no field,
  a key, a local the state holds in the program or keeps so, a field of
  one, or the address of a field of one. Where the step resumes it binds
  the local again to that value, and the state holds no byte of it; the
  equation makes the local the value its field names, so every fact of it
  holds again. A local with an address, a value used once, a value an
  operator or a call computes, a definition that names a local with an
  address, and a local that a loop around the `await` binds as a state are
  held in the program.
- **The trace.** An async body names `done` and `host` as any body with
  effects does: its `Host` is at the trace `done` where the body starts, and
  each effect adds to it (section 4.2). A task has a `Host` of its own,
  which the driver forks from the spawner's (section 4.11), so a step's
  `done` is everything the task did before that step, on every driver. The
  step gives `Host(append(_, done))` at each stop. After a stop the code
  holds the `Host` at the trace the driver gives, which no state names. A
  child that is awaited runs on its parent's `Host`, as a call does.
- **Recursion.** An async function does not await itself: its frame would
  hold the slot of its own frame, which has no size, and the checker never
  boxes a frame to make room. `self(arguments).await` in its body is LUS2043, and
  the error points to a loop over a stack of the work left, which the
  program holds. Nor does it await itself through others: a cycle needs a
  forward declaration, and an async function has none (LUS0005), so a body
  names only the async functions above it (section 2.2).
- **What a stop cannot keep.** A token in a field of a record that nothing
  after the `await` names: the state keeps a token by its own name, and one
  in a field has none. A record that the code after the stop names is kept
  whole, its tokens with it, so the fix is to name it after the `await`, or
  to take it apart before, `.Conn(socket = s, access = a) = conn;`. What the
  driver gives a step, or a value or a request whose type names it: the
  `Host`, the trace `done`, the `Mask`, the thread. A value with no name
  that a request names: the state keeps what the request names by the name
  that reaches it where the step resumes. A proof the checker finds for a
  request reads the facts in scope, so a fact a pattern left out,
  `.Yes = count < 33`, is named where it is bound, `.Yes(proof = below) =
  count < 33`, and the argument that reads it is still left out. Each is
  LUS2044, and the error names the value, the field, and the line of the
  `await`, once for each cause. A type, or a value whose type holds one at
  any depth, in a field or in a function that gives one: a driver keeps a
  task's state in the content of an invariant, so the state of every async
  function is at the lowest level of section 1.4 (section 4.11). A state
  that keeps one is LUS2006 at the async function.
- **The parts of the step.** The code after each `await` is written once,
  as a part of the step that takes what the state keeps and the value of
  the `await`. The step calls it in tail position where it resumes the
  stop, after the reply or the child's last step, and where a child ends at
  its first step. A `loop` whose body holds an `await` is written once too,
  as a part that runs the loop from given states, with the code after the
  loop at each exit of it. The step calls that part where the code enters
  the loop, and the part after an `await` in the loop calls it again where
  the turn reaches `self`, with the values `self` gives. A part calls only
  parts that stand later in the source: the loops around it, and the code
  after a later `await` or loop. So no part calls itself, and each is
  checked as any function. In a loop's part, a loop inside it and the code
  after an `await` in it are written in place, as a loop and its body are.
- **The mail.** A stop's request and its reply lie in the stop's own
  constructor of the state, in a field `MailOf(.K)` of `driver.lus` (section
  4.11) beside what the stop keeps. The kind `.K` is the constructor of `Operation`
  the request names, which its equation or its constructor shows where the
  `await` stands. Two stops are never live at once, so the mail of a stop
  overlaps the mails and the locals of the other stops, and a task is as
  large as its largest stop. An `await` of a request takes the request apart
  and makes the mail of its kind at the request, `asked`, writes the state
  whole with it, and hands up `.Wait` with the kind, the address of the
  mail's field and the access to it, cut from the access to the state
  (section 2.10). No request goes up by value. While the driver holds the
  mail, the task holds the shell of the state and the tokens of the other
  fields of the stop. Where the step resumes, it reads the tag through the
  shell. So the frame keeps its tag apart from its fields, at the smallest
  width that holds its constructors, as `#[tagged]` gives it (section 5). At a stop that holds its mail, what woke the step gives the access
  to the mail back at the reply. With the shell and the tokens of the other
  fields it mends the frame at the reply, and the step reads the frame
  whole, so the cell of the state is empty, takes the reply out of the mail
  it read, and calls the part after the `await` with the fields. Every part
  takes the cell of the state empty. An
  `await` of a future steps the child in its slot, and the child's mail
  lies in the child's state in that slot. The child's `.Wait` is the
  parent's, with the same mail and access, and the parent's state keeps
  what the child waits on, erased, with its equation to the child's family
  in what the parent holds of the slot. An async function with keys keeps
  its mails in the record of slots instead, one for each kind its body
  awaits: its frame may have no layout where the step is checked, and a tag
  is read through a shell only where the layout is known (section 2.10).
  So does a stop where a token is live across the `await`: the mend at the
  reply builds the constructor of the tokens it is given, each the name the
  cut gave it, which the facts the state keeps of its fields do not name.
  So does a stop in a loop of a function with an erased parameter: the
  loop's part takes the equations of the parameters to the arguments, which
  the erased fields of the frame read at the reply do not meet.
  A mail in the record of slots is empty in every part, whatever its stop
  asked, and a loop's part takes it so at each turn, since a stop leaves
  the loop.
- **An operation the code does not show.** Where neither the equation nor
  the constructor of the request shows its operation, as where a key picks
  it, the stop takes the request apart where it runs, `split_request`, and
  switches on the operation: each branch writes the mail of its kind and
  hands up the `.Wait` of that kind. Its mail cannot lie in its constructor
  of the state, whose fields have one type each, so the record of slots
  holds a mail of every kind for it. The state of that stop keeps the kind
  in the program, and the request by its kind erased, `Kinded`, with the
  equation to the request. Where the step resumes the stop, it switches on
  that kind and reads the reply out of the mail of that kind at the request
  it awaited, through the same address, `reply_ref`. The reply is a value
  of the program, so at each instance of the machine the kind of the
  request is known (section 5): an `await` whose reply has no layout there
  is LUS6002. The stop costs a jump on the operation where it writes the
  mail, a jump on the kind where it resumes, a byte of the state, and the
  mails of every kind, 576 bytes on `x86_64-linux`. An `await` whose
  operation the code shows costs none of it.
- **A loop.** The code after the loop is written at each exit of it, where
  the names the loop binds stand for the loop's values. So that code names
  nothing the loop binds, a state, a name a pattern of its body binds or a
  binder of a function in it: a name bound again there, or a name outside
  that a state hides, is LUS2044, and the fix is another name in the loop.
  In the loop's part the loop is the loop as written: its measure is found
  there, and each `self` owes it (section 2.14). A `self` that the part
  after an `await` reaches calls the loop's part, which starts the loop
  again from those states; the body as written, which the checker checks
  first, owes the measure at that `self` as at any other. A state named as
  what the driver gives, `host`, starts from the `Host` the step holds where
  it calls the loop's part, and a state the type of that one names, the
  `ran` of `host: Host(append(ran, done))`, starts from what the step did
  before: what the turns before the stop did is in the trace the step
  starts at. So a loop state that is the `Host`, or that names what the
  driver gives, restarts where the body resumes, since the driver gives it
  again, and a loop that awaits starts where its body starts: after an
  `await` the `Host` is at a trace no name reaches, so a loop written there
  cannot carry one as a state. A task that wants its whole trace has it in
  its own `Host`, which a join gives as `did` (section 4.11).

### 2.6 `match`

`match e { branch* }` is the dependent eliminator. A branch is a pattern and
a block (section 2.7): its value is its last expression, and a branch that
ends with `;` has none. There is no `=>`, no `,` between branches, and no
written result type, as in `natural_sum` of section 2.5.

In each branch the indices of the scrutinee's type are unified with the
constructor's result type, and the equalities that produces are applied to
the whole context (Agda style, with the K rule). A branch whose constructor
cannot unify is omitted, and a `match` with no branches is allowed when no
constructor fits (`match e { }` with `e: Empty`). A `match` on an `Exited`
is an error (LUS2042): one is only given back (section 4.2).

Unifying the indices goes equation by equation, left to right, with five
rules. A variable against a term that does not mention it is solved, on
either side. Two applications of one constructor give an equation for each
pair of fields, and so do two tuples of one tuple type. The field equations
are solved left to right, so a field whose type depends on the fields before
it is unified once they are. Two different constructors do not unify. A variable against
a term that has it under a constructor does not unify. An equation between
two terms that are already equal is dropped, which is the K rule. A closed
`Natural` counts as `.Zero` or `.Successor`. A proof that 3.1 decided mentions what
its goal mentions, and nothing else. The same procedure answers rule 5 of 1.3
and the question of 3.3.

An equation that no rule fits, such as `natural_sum(a, b)` against `.Successor(n)`,
stops the unification. The equations solved before it are applied as usual.
That equation and every one after it are hypotheses of the branch, with no
name: `Equal(natural_sum(a, b), .Successor(n))`. A hypothesis equates two values of one
type, so a later equation whose two sides have different types, because
its type mentions an index still open, is dropped, and so is every one
after it. The branch is required, its fields are bound, and the scrutinee
is not refined to the constructor there. So coverage depends on unification
alone: a constructor whose indices do not unify is omitted, and one whose
indices unify or stop has a branch (LUS2014). A branch that can never be
taken is an error (LUS2003).

A branch that its hypotheses refute closes with `absurd()`. `absurd` is
the prelude's `function (T: Type, e: Empty) -> T`. `e` is erased and left
out, and 3.1 decides it as the goal `Empty` from the hypotheses of the
branch. `absurd` runs, as `match e { }` does, and compiles to nothing
(rule 5 of 1.3). Its result is of a class not known, so it is no action, and
a call of it stands in a type and in an erased function too (rule 6 of
1.3):

```
match v {                  // v: Fin(a + b), with a + b == .Zero in scope
    .Fz { absurd() }       // hypothesis a + b == .Successor(n): 3.1 refutes
    .Fs(k) { absurd() }
}
```

**The motive.** The result type of a `match` is the expected type, and a
binding with a type gives one where nothing else does:
`same: Equal(x, x) = match x { ... };`. With no expected type the result
type is an unknown made outside the `match`. A branch solves it when the
type of its value mentions nothing the branch bound or refined. Otherwise
the unknown waits (section 2.3), the error is "cannot infer", and the
binding declares its type. There is no form that binds the indices by
name.

In each branch the scrutinee is its constructor. A name or a path is
refined in the whole context. Any other expression `e` is first a binding
with no name. Its occurrences in the expected type are read as that
binding and refined, where the abstracted type still checks; where it does
not, the expected type keeps `e`, and a type mismatch names what stayed
unrefined. The types in scope keep `e`: the hypothesis below covers them.
Inside the branch the binding is not unfolded: its value there is the
constructor.

A name bound to a value is that value (section 2.7), so in a branch on the
name the value it was bound to is the constructor too. After `B = n;` the
branch `.Successor(b1)` of `match B` has `B` and `n` as `.Successor(b1)`, and after `B
= pair(n).bottom;` it has `B` and `pair(n).bottom` so. This holds in the
whole context: a type that named `B` before the `match` reads the
constructor in the branch, and `P(B)` and `P(pair(n).bottom)` are one type
there. The binding with no name of any other expression is no such name:
the types in scope keep `e`, as above.

**A pattern on a value that is known.** A binding is its value (section
2.7). Where the scrutinee is a binding, a name bound to a value or the
binding with no name above, and that value computes to the constructor of
the branch applied to its fields, or to a tuple, each field the branch binds
is that field of the value. It is no new value: after `(to = wide) =
convert(x = 3, sign = .Unsigned, width = .Bits64);` the name `wide` is `3`
wherever it stands, in a type and in a goal of 3.1, and after `s =
Natural.Successor(x);` the branch `.Successor(p)` of `match s` has `p` as `x`. A closed
`Natural` above zero is `.Successor` of the number before it. The hypothesis of the
branch is still there, and says what computation already does. A scrutinee
that is no binding, a parameter or a name an enclosing branch refined, binds
its fields as new values, known by the hypothesis alone. So does a binding
whose value computes to no constructor: a call that is no term, or a call
stuck on a variable.

**The hypothesis of a branch.** Every branch has a hypothesis with no name,
`Equal(e, .C(fields))`, between the scrutinee and the constructor it matched:
`Equal(length(items), .Successor(n))` in the branch `.Successor(n)` of
`match length(items)`. It is an erased binder of the branch, read by 3.1
and 3.2, except where the body has the scrutinee as the constructor
(section 3.1, "Hypotheses"), and by the casts of 3.4. A field matched by `_`, or left out, is given a
name the program cannot write, so that the hypothesis can mention it. A
binding with a pattern (section 2.7) gets the same hypothesis. The
hypothesis speaks of the value the scrutinee had: a write inside the
branch, to the scrutinee or to a field of it, does not change what it
says. It is checked in the scope of the `match` with the fields of the
branch, before the branch refines the scrutinee, so a binding it names
there is the value the binding had. In the body it is read as every type
there is, so a binding the branch refines is its constructor in it too. A branch whose unification stopped has the index equations as its
hypotheses, and no `Equal(e, .C(fields))`: that one would equate values of two
different types. The kernel types the `e` the checker wrote in
`Equal(e, .C(fields))` and reads the rest by its value: the type of `e` and
`.C` at the fields are typed with the `match`, so the hypothesis is that
`Equal` when the two convert. `e` is typed again because a call that is no
term computes as a term does, and only its typing refuses it there (rule 6
of 1.3). An index equation is typed whole.

**Usage.** Taking a value apart is one use of it: a scrutinee held at `linear`
or `tracked` is used. A `match` on a value in the program is a use of it
whatever its constructors: `match t { .Tok { x } }` on `t: linear Tok` uses `t`,
and a value in the program whose fields are all `ghost` at the instance is
still used once by the `match` (rule 5 of 1.3 is about a value that is not
in the program). Each field it binds is held at the class the table of
section 2.4 gives. A scrutinee that is a call that is no term is bound
first (section 2.7). A name or a path is taken apart as it is. A catch-all
branch does not take the value apart: its name is the scrutinee itself, and
a use of it is a use of the scrutinee. Usage counts are computed per branch
and every branch must agree.

A `match` with no branches agrees with any usage and with any tokens.
Control never gets past it, so a value used once still in scope is not lost
there: the hypotheses are contradictory, or a declared function to `Empty`
was called where its binders cannot hold together (section 2.2), and this
code does not run. A branch that ends in such a `match` is a path like any
other up to that point: what it reads adds to what its path read before it.
Only what it leaves unused is excused, and only there. A `match` whose every
branch ends that way never returns itself, and excuses what all of them
leave unused.

**A path that gives an `Exited`.** The end of a path whose value is an
`Exited`, or holds one in a field of its tuples and constructors at any
depth, is such an end: `.Error(reason = exit(status = 1))`, `reason` after
`.Error(reason)`, or `(result = .Error(reason))`. `exit` never returns, and
nothing else gives an `Exited` (section 4.2), so control never gets there.
Its value is made, and what making it reads counts: a call in it runs
first, and is given what it asks. The value itself is never given, so a
token it asks, a found field of its tuple, that no token answers is owed to
no one. Then the values used once, the tokens and the cells of the locals
in scope there are excused, as at a `match` with no branches. The end of a
path is the last expression of a block, of a branch and of a branch after
`else`, and an exit of a loop (section 2.14). An `Exited` anywhere else is
a value used once like any other: `exit(status = 1);` drops it, which is
LUS4001.

**A `match` on an address.** A `match` whose scrutinee is an address,
`match p { ... }` with `p: Pointer(T)`, takes apart the value in the cell at
`p` where it lies, as C switches on `p->tag` and Rust matches a `&mut`.
`T` is a `type` whose constructors refine no index: a variant, or a record
(section 2.10). Any other `T` is LUS2013. The `match` reads the tag of the
cell, and nothing else, through the access at `p`. It asks that access as a
read does, at any part, with the content `.Initialized(v)` (section 2.10); a
content that no step brings to `.Initialized` is opened first (section 4.6). With
no access at `p`, it reads the tag through the shell a cut of the access
left, where 2.10 says the shell holds it. It
takes nothing: the access stays in scope, and the address is copied. The
access is one that no statement before the `match` took on its path: one
taken and given back is another token, and what the old one states of the
cell is what the cell held then.

The scrutinee of the `match` is `v`, the value the cell holds, and it is
erased: rule 5 of 1.3 does not apply, since the tag is read from the cell.
Each branch refines `v` as any `match` refines its scrutinee, with the
hypothesis `Equal(v, .C(fields))`, so in the branch `.C` the access states
`.Initialized(.C(fields))`. A `v` that is a constructor already states it. A `v`
that is neither a name, a path nor a constructor, a call that computes no
further, is LUS2013: no branch could refine it, so no branch would know
which constructor the cell holds. The fields a pattern binds are the fields of `v`, held at `ghost`: what the
cell of each field holds. A field in the program is a cell, and is reached
in the branch by its path from the address, `p.f`, which reads and writes
it in place (section 2.10). A catch-all branch names the value in the
cell, held at `ghost`, as a field is.

```
match seat {                          // seat: Pointer(Seat), with its access in scope
    .Woke {                           // the access states .Woke(..)
        mutable seat.ticks = seat.ticks + 1;  // one load and one store, at the offset of `ticks`
    }
    .Free { }
}
```

The `match` is one load of the tag and a jump, and no value moves (section
5). Where `T` has no tag, a record or a type of one constructor that is
built, it is no instruction, as a `match` on a value of that type is.

**Tokens.** The branches of a `match` leave the same tokens. A token leaves
a branch in one of two ways: as a token of the scope outside the branch, one
whose type names only what is in scope where the `match` starts, or in the
value of the branch. The first branch that falls through gives the tokens
the others have to leave: at the end of every other branch each of them is
asked, as a call asks a found binder (section 4.6). A token of the scope
outside the branch that is still at its own path there, unused, is that
token: another of its type in scope does not stand for it. A `match` whose every
branch never returns agrees with any tokens, as a `match` with no branches does: it never returns itself,
control never gets past it, and the tokens its branches took are owed to no
one. A token that one branch leaves and another does not is LUS4023. Where the branches leave an access
with different contents and the scrutinee is a variable, the content after
the `match` is the `match` of the scrutinee over what each branch left, so a
later `match` on the same scrutinee reads it back. Where every branch left
the cell full, the content is `.Initialized` of the `match` of the values they left,
so the cell is known to be full after it. Where the scrutinee is
not a variable, nothing after the `match` names it: the content is an erased
field of the value of the branch, which the type of the access names. Where
every branch left the cell full, that field is the value they left, and the
content is `.Initialized` of it, so the cell is known to be full after the `match`
here too. A
content that names what only a branch has does not leave it: "give it in the
value of the branch" (LUS4023). The `Host` is the exception, whatever the
scrutinee. Where the branches leave it with different traces, what each
branch did is an erased field of the value of the branch, and the trace
after the `match` is that field in front of the trace the `match` started
with, `append(did, done)` (section 4.2). The field is made in the branch,
so it may name what only the branch has. A local that the branches rebind has, after
the `match`, the value they agree on, or the `match` of the scrutinee over
what each left. Its type after the `match` is the type the first branch that
falls through leaves it with, which a write may have changed (section 2.7);
every other branch leaves it with that type, or the `match` is a type
mismatch at that branch (LUS2001). A type that names what only a branch has
does not leave it: "give it in the value of the branch" (LUS4023). A branch that ends in a `loop` owes what the loop owes first
(section 2.14): at each exit of the loop a captured token is as the loop
found it, or in its value. What the branch leaves is asked after that, at
each exit. The same holds of the branches after `else` in a binding with
exits (section 2.7).

**Patterns.** A pattern takes its form from the class of the constructor's
type, as a call does from its callee (section 2.3). The class is the one
the type has at its declaration, not the one the value is held at: a
pattern on `x: ghost Option(u64)` is `.Some(value = y)`.

- For a constructor of a type that is not of class `ghost`, and for a tuple of
  such a type, a named field is `name = pattern`, or the bare `name`, which
  binds the variable of that name. An implicit field is left out, or is
  `name = pattern` after the named ones. A `tracked` field is left out, and
  goes into scope with no name, or is `name = pattern`. In a tuple pattern
  of one bare entry, `(name)`, the name binds the field of that name
  whatever its class, a `tracked` field too: `(access) = f(at);` (section
  2.13). `name = _` is an error: leave the field out. A named or an
  implicit field left out stays in the value, reached by the paths of 2.10.
  When the value is not a name, it stays in the binding with no name, and a
  field of class `linear` there is a usage error at the binding.
- For a constructor of a type of class `ghost`, a positional field takes a
  pattern, and `_` discards it. An implicit field is left out, or is
  `name = pattern` after the positional ones.
- A pattern whose entries are all left out is written bare, `.Yes`.

```
.ArrayList(count, capacity, buffer) = numbers;     // the facts stay in numbers; the tokens of buffer go into scope
.Step(rest)                                 // k is left out
.Step(rest, k = j)                          // k is bound as j
```

An erased field matched by `_`, or left out, whose type has a goal form of
3.1, stays in scope as a hypothesis with no name: it cannot be mentioned,
and `_` still binds nothing. After `.Yes = lower < upper else { ... };` the
fact `NaturalLess(natural(lower), natural(upper))` is read by every later hole. A field
whose type is no goal form, a proof of `Accessible` or a lemma about `List`, is
not a hypothesis of 3.1. Left out, it still stays in the value, reached by
a path, and 3.2 reads it there. A fact that the search reads, a `Frozen`, an
`Invariant`, a `Permanent` or an `Exposed`, is a candidate of the search
when it is left out (section 2.7). A fact outside all of these is used by
name, through a lemma.

Patterns may nest, `.Some(value = (got, same = found_eq))`: the core sees
one level and the surface expands nesting into chained matches. A
constructor still has one branch. The nested pattern becomes a `match` of
its own inside that branch, so it covers its type alone: `.Successor(.Successor(k))`
beside `.Zero` leaves `.Successor(.Zero)` with no branch, and the program writes
the inner `match`.

**A `match` on a quotient.** A `match` on a value of `Quotient(T, Related)`
has one branch, `.Class(value = x)`, and owes that the branch gives one value
for two related values: a proof of `function (a: T, b: T, related:
Related(a, b)) -> Equal(R, branch(a), branch(b))`, with `R` its type and
`branch(a)` the branch at `x = a`. A hypothesis of the branch is a proof,
which no rule reads (section 1.5), so `related` stands for it there. Where `R`
is a proposition the `match` owes nothing: two proofs of it are one. Otherwise `R`
is one type at `.Class(a)` and at `.Class(b)`, or the `match` is an error
(LUS2050), and the core holds the proof in the `match`. The checker asks for
it where the `match` stands: a local of the scope whose type is what is owed
proves it, as a lemma bound before the `match` does, and otherwise it is a hole
of that type, decided as any hole is (section 3), whose failure is the error.
So with `ignores = total_ignores_order;` in scope, `match bag { .Class(value
= items) { total(items) } }` holds `ignores`, and `match bag { .Class(value =
items) { items.first } }` is refused: two related triples give two first
items. Nothing of the proof runs, and the `match` reads the value it holds.

**Constructors.** A constructor in a pattern is `.name`, one of the
constructors of the matched type, with no look-through (section 2.3). In a
pattern the type is always known, so `Type.name` is an expression form
only. A bare name in a pattern is always a variable.

A variable or `_` as a whole branch, or as a branch after `else`, is a
catch-all: it takes the scrutinee as it is, refines no index, and `_`
needs the scrutinee to be held at `ghost` or `free`. A catch-all that covers
exactly one constructor is an error that says which constructor to write
(LUS2026): "`_` covers only `.None`; write `.None`", or "`other` covers
only `.Prepend`; write `.Prepend(_, _) as other`". A catch-all of two or more
constructors is allowed. A `_` on a field is never this error.

**`as`.** `pattern as name` names the whole value that the pattern
immediately to its left takes apart, refined, within one field:
`.Prepend(_, _) as whole { first(whole) }`, and `(a, b as c)` names `b`. One
`as` stands on a pattern. It works in a branch, in a binding, with exits or
without, and nested: `.Some(value = (row, col) as place)`, and `.Stack(head)
as whole = stack;`. Using the name is one use of every field of the value
(section 2.10). So a field used once that is left out of the pattern is used
when the value is used through the name, and a `tracked` field left out
under `as` stays in the value the name holds. A field used once that is used
both through the name and by itself is used twice, and the error names the
field; a `free` or `ghost` field may be read both ways.

### 2.7 Blocks

`{ stmt* [expr] }` is a block. When its last item is an expression without
`;`, that expression is the value of the block, with its type. A block that
ends with `;`, or with a binding, or is empty, has no value:

```
{ x = f(a); g(x) }         // the value of g(x)
{ x = f(a); g(x); }        // no value
```

A last expression that has no value itself, a `match` or a `loop` whose
branches have none or a call of a function without `->`, gives the block no
value and needs no `;`. A `match` used as a statement is one whose every
branch has no value. A `match` used as a value is one whose every branch
has one, and they agree. A `match` with no branches agrees with both.

A block with no value where a `T` is expected is an error that says to drop
the `;` of the last expression, or to add one (LUS2012). A tuple type of
class `tracked` is the exception: no field of it is named, so a block with
no value stands where one is expected, and its fields are found there
(section 2.5). A block with a value where none is expected is an error that
says to add a `;`, or a `-> T` on the function (LUS2027).

`{ x = e; rest }` binds `x` for the rest of the block. The binding is
transparent: the checker may unfold it. A binding whose value is a call that
is no term is the exception: its name is a new value, and only the result
type of the call speaks of it (rule 6 of 1.3). So is a binding whose value
runs such a call at any depth: a block or a branch that binds one, or a
tuple built of one. `p = { a = g(x = 1); (left = a, right = a) };` with `g`
a function value gives `p` a new value, and only its type speaks of it. A
binding is not recursive, and it only creates: when `x` is already a local
or a parameter in scope, `x = e;` is the error "`x` already exists: write
`mutable x = e`" (LUS2032). There is no shadowing of a local. A local may take the name of a top-level
definition, which it hides for the rest of the block. Evaluation order is
textual order, and this is the only sequencing construct: `puts(text = "a");
puts(text = "b");` prints `a` first.

**Writes.** `mutable path = e;` is the one write there is. Through an address it
writes a cell, and asks the whole access of it: `mutable p.dereference = 7;`, `mutable
buf[i] = 0;`, `mut vector.len = len;`. On a local with an address it writes
the cell of the local. On any other local it is a rebinding: `mutable count =
count + 1;` gives `count` a new value for the rest of the block. What a
write asks and what it leaves is section 2.10. A top-level definition is
written by nothing: its value is fixed where the program starts, and `mutable`
of its name is an error (LUS2040). A cell of static memory is written
through its address, `mutable counter.dereference = 0;`.

A write inside a `match` branch reaches the enclosing block: after the
`match`, what was written holds what its branch left (section 2.6). A write
inside the body of a `loop` is section 2.14. A record may be invalid in the
middle of a change, one field written and the next not yet: a use of it as a
whole is checked in one go (section 2.10). A move, an argument by name, a
tuple field and a loop state keep `=`: they create, and write nothing.

A write in an erased position, inside the value of a binding written `ghost`, an
argument for a binder held at `ghost` or a type, writes a local bound in that
position only. Nothing there runs, so it changes nothing after it: a write
there to a local bound outside it is an error (LUS4030), and the change is a
statement of its own, `mutable x = match c { ... };`. A block, a `match` and a
loop in an erased position are bound in front of their statement there, as
anywhere.

**Bindings.** A binding may declare its type, `name: T = e;`. A mark at the
head of `T` is the mark of the binder (section 1.2): `kept: ghost ArrayList(T = u64) =
numbers;` only mentions `numbers`, and `nodes: tracked List(Entry) = .Nil;`
holds a list of tokens.

The value of a binding runs once and is counted once. Its result then
belongs to the binder, and is used at the class the binder is held at. When
the value is a variable or a path, that variable flows into the binder and
is counted at the binder's class by the tables of 1.1: `y: u64 = z` with `z:
linear u64` is the usage error of 1.1, `z` used more than once, as `plus(z, z)`
is, while `n = spend(h)` counts `h` once whatever the class of `n`. A
binding written `ghost` whose value is a call that is no term is an error
(LUS4021). With no `ghost` written, such a call stands in code whatever the
class of what it gives: `pinned = memory.freeze(at = table);` uses the
access to `table` and binds a fact. A binding written `ghost` whose value may
not end runs (section 2.8), and a value used once that it returns is
dropped, which is a usage error at the binding (LUS4001).

A statement `e;` discards the value of `e`. A value of class `linear` that
nothing else uses is a usage error; a `free` or `ghost` value is dropped. A
statement whose value is erased and whose type has a goal form of 3.1 leaves
that fact in scope with no name: `lemma(items);` is the instance of the
lemma in scope, as `_ = lemma(items);` would be.

**A statement keeps what its call gives.** A call used as a statement puts
each `tracked` field of its result in scope with no name, and each fact of
its result too. A fact whose type has a goal form of 3.1 is a hypothesis. A
fact that the search reads, a `Frozen`, an `Invariant`, a `Permanent` or an
`Exposed`, is a candidate of the search (section 4.6). So does a call bound
with a pattern that leaves such fields out (section 2.6). A token with no
name is found as a named one is (section 4.6):

```
first: u64 = 1;
second: u64 = 2;
swap(a = first.pointer, b = second.pointer);     // left and right come back with no name: first is 2, second is 1
(copy) = show(at = first.pointer);           // read comes back with no name
```

**A call that is no term** (rule 6 of 1.3) and that stands inside an
expression is bound in front of the statement it appears in, left to right,
under a name the program cannot write, as an operator is (section 2.12). The
tokens of its result go into scope as those of a statement do. The binding
in front is a statement of its own: the requests of the call are answered
where it stands, and asked for the last time right after it (section 4.6).
So an action may be an argument, the head of a path or the scrutinee of a
`match`:

```
.Some(value = (at = cell)) = memory.allocate(T = u64).made else {
    .None { ... }
};                                       // the Heap is back, and the access and the Allocation of cell are in scope
mutable cell.dereference = 7;
```

That name, and the name of what a call used as a statement leaves with no
name, is the call as the source writes it: its tokens with no comment, one
space between two where the source has any, none after `(` or `[` and none
before `)`, `]` or `,`, and no `,` before a closing one. An error and a dump
of the core print it so: the result above is `memory.allocate(T = u64)`
however the call is laid out.

**A block, a `match` or a `loop` inside an expression** that changes a local
from outside it, uses a token from outside it, or gives a new value is bound
in front of its statement the same way, in the order the statement runs, as
the `match` of one branch that a block is (section 2.6). What it changed and
the tokens it leaves are bound after it, and the parts of the statement
written before it, a name or a call, are bound before it, so they read what
was there before it ran:

```
exit(status = match c == 1 { .Yes { puts(text = "a"); 1 } .No { 2 } });   // the Host goes through the match, and leaves it behind what its branch did
y: u64 = x + { mutable x = a; x };          // reads x before the block writes it, and the block after
```

Any other such construct, one that only computes from what is in scope, stays
where it stands.

A binding or a statement that computes a closed value of class `linear` or `free`
writes `constant` (section 2.15): `seed = constant crc_step(crc = 255);`. A value
form needs none, `limit: u64 = 4096;`, and neither does a call that is no
term, `chain.empty()`.

**Patterns in a binding.** A statement may bind a pattern instead of a name.
Both forms are defined by `match`, so indices refine, the branch hypothesis
is in scope, and usage and tokens are counted exactly as in 2.6. A pattern on
a value that computes to a constructor or a tuple binds the fields of that
value, and no new values (section 2.6): the binding stays transparent
through the pattern.

- **Irrefutable binding.** `pattern = e; rest` is `match e { pattern { rest
  } }`. It is accepted when exactly one constructor can unify with the type
  of `e`: `(got = found, same = found_eq) = array_list.get(vector, index = mid);`,
  `.Reflexivity = proof;`.
- **Binding with exits.** `pattern = e else { branch* }; rest` is `match e {
  pattern { rest } branch* }`. The branches after `else` cover the other
  constructors, and each one is a value of the enclosing block: `.Yes =
  index < count else { .No { .None } };`.

**The end of a block.** A token in scope at the `}` of a block leaves the
block in one of two ways: as a token of the scope outside the block, one
whose type names only what is in scope there, or in the value of the block
(section 2.6). A token whose type names nothing, a `Heap`, leaves as it is. A local with an address ends at the `}` of its
scope, and its access has to be whole and in scope there (section 2.10). A
value used once that is left at a `}` with nowhere to go is the usage error
of 1.1 (LUS4001), a token with no name too: an `Allocation` left there is a leak.

The convention: a record whose fields are used one at a time is reached by
path, a record that ends here is taken apart with a binding, a real decision
between constructors that both continue is a `match`, and a decision where
one side leaves early is a binding with exits. A one-branch `match` stays
legal.

### 2.8 Termination

Code ends unless it says otherwise, and only a `loop` can say otherwise. The
core accepts one kind of recursion: structural recursion on an inductive
argument, the kind the recursor of the type can express.

**Structural.** The function recurses on one of its parameters, and the
checker takes the first one, in order, for which every recursive call
passes a piece. A **piece** of that parameter is a variable that a pattern
bound while taking apart the parameter or a piece of it, at any depth, in a
`match`, a binding or a path; or a piece of function type applied to any
arguments: `fuel.below(less)` is a piece of `fuel`. A binding `y = piece;`
is a piece, because bindings are transparent. Nothing else is: a piece that
went into a tuple, a constructor or a call and came back is not. In a cycle
of forward declarations each function has its own parameter, and every call
inside the cycle passes a piece of the caller's to the callee's. The
checker tries the choices in order, the parameters of the first function
first, and takes the first that passes. The core keeps the function as it
is written and does not rewrite it into the recursor.

A `function` that calls itself, directly or through a forward declaration,
must do so structurally, on a parameter or on a fuel, written or inferred
(section 2.14). Every occurrence of `self`, of a label, or of a forward
declared name inside its own cycle, has to be such a call: the name is not
a value there, so it cannot be passed to another function that would call
it back. Anything else is an error, and the message says to write a `fuel`
or a `loop` (LUS5001). A `loop` ends the same way, or says `unbounded`
(section 2.14).

**Fuel.** Recursion on a measure is built from that, in the prelude and
not in the core. `Accessible(NaturalLess, n)` says that every chain `n > m1 > m2 > ...` is
finite. It has one constructor, whose field gives an `Accessible(NaturalLess, m)` for every
`m` below `n`, and `every_natural_is_accessible` proves `Accessible(NaturalLess, n)` for every `Natural`. Its
`every_natural_below_is_accessible` takes the number apart, never the proof, and gives an `Accessible` at
once, so a fuel from a closed number computes at every step. A function
that takes `fuel: Accessible(NaturalLess, m)` and calls itself with `fuel.below(less)`
recurses structurally on `fuel`. `Accessible` has one constructor and only `ghost`
fields, so rule 5 of 1.3 lets code that runs take it apart, and nothing of
it is left at runtime. The fuel is written, as a parameter or a state, or
the checker infers it (section 2.14).

`Accessible(less, x)` is over any type and any order `less`. Two measures, the
first counting more, are a fuel over pairs:
`fuel = lexicographic_pairs_are_accessible(every_natural_is_accessible, every_natural_is_accessible, _, _, pair = (first = a, second = b))`, with
`pair` by name since its declaration writes it `= _`. The two `_` are the facts
`Objective` of the two measures, which a hole decides at `Natural` (section 3.8):
the fuel that `lexicographic_pairs_are_accessible` builds is a lambda that speaks of the pair, and a
lambda captures no variable of a type that may hold a fact of a thread
(section 2.5). A call owes `Lexicographic`, which is
"`a` goes down, or `a` stays and `b` goes down", and a hole decides it as
that: it is the constructor of the case that holds, `.LexicographicFirst(_)` or
`.LexicographicSecond(_, _)`, with a decided hole for each field. `lexicographic_pairs_are_accessible` in the prelude proves that pairs are accessible when both
parts are. More measures nest, a pair in the place of one.

A written fuel on a `function` is a parameter with a default, so a call
from outside leaves it out and gets `every_natural_is_accessible()`, and a self call writes the
piece (section 2.3):

```
log2 = function (n: u64, fuel: Accessible(NaturalLess, n) = every_natural_is_accessible()) -> u64 {
    ... self(n = n / 2, fuel = fuel.below(smaller)) ...   // smaller: the half is below n
};

log2(n = count);
```

A written fuel is part of the function's type. A fuel the checker infers is
not: the function takes the declared parameters.

Such a function is total, so total code may call it, but the checker cannot
unfold it past the point where it takes an unknown `fuel` apart. Its type is
its specification.

**May not end.** A definition **may not end** when it has an `unbounded`
loop in it or mentions a definition that may not end. A mention is enough,
a call is not needed: `apply(spin)` hands `spin` to someone who calls it.
The checker works this out; nothing is written on the definition.

A name given as a field of a constructor or a tuple is held there and runs
nothing, as in an instance of a trait (rule 6 of 1.3): a record that holds
a definition that may not end ends itself, and it may be a key. In an
erased position, and in a `constant`, such a record stands only as an argument
of a type former, which reads its identity, and as the base of a projection
of a field that ends. A projection of the field that may not end is a
mention of that definition, and so is the record anywhere else, where what
takes it may project it: an error there (LUS5003). Where it runs, a call
through such a field is a call of what may not end, and a record given to a
key of a call that runs is the instance the callee is built for.

A record written in place, a constructor applied or a tuple, is such a
record too, and so is one written in a field of a record. Only the value of
a definition of the top level, and a record written in a field of it, holds
its names as that definition: its name stands for the record. Anywhere else
what takes the record written there may project it, so the names in its
fields are mentions: an error in an erased position, and a definition that
writes one may not end, as `make = function (x: u64) -> Ops { .Ops(forge =
forge) }` does. A projection of a field of a record whose fields are known
that holds a record written in place is a mention of that record.

A field of a constructor declared of a function type that runs and takes or
gives a value used once counts for none of this. A call through it is no
term (rule 6 of 1.3): it stands only where code runs, never in an erased
position or in a tracked function, and a `constant` that reaches what it holds
is stuck there (section 2.15). So what takes the record where code has to
end never runs that field. The type is read as the constructor declares it,
under the parameters of its type and the fields before it: it is the type
any code that holds the record reads the field at, so a field of type `G`,
with `G` a parameter, is no such field at any `G`. A record whose fields
that may not end are all such fields stands in an erased position as any
value does; a projection of such a field is still a mention of what it
holds. The machine of an async function is one: its `start` and its `step`
take tokens, so a machine whose step may not end is awaited, spawned and
placed in a group as any other (sections 2.5, 4.11). A definition that runs
by its type and mentions the record may run such a field, so there the
mention counts every field and the definition may not end. One that is
erased or tracked by its type runs nothing, and there the mention counts
as in an erased position.

 Such a
definition runs, and code that runs calls it freely. It is opaque to the
checker: never unfolded, not allowed in types, never erased, so it cannot
stand for a proof. The error for such a use names the `unbounded` loop it
comes from (LUS5003). It never reduces: a `constant` that reaches it is stuck
there, and a closed call of it runs as written (section 2.15).

The same holds for an expression. An `unbounded` loop, or a mention of a
definition that may not end, is an error in an erased position. A binding
whose value may not end runs where it is written, whatever the class of its
type, and a value used once that it returns is used like any other
(section 2.7). So `never: Empty = loop () unbounded { self() };` does not
give a proof to the lines after it. It runs, and they are never reached.

**A tracked function ends.** An `unbounded` loop in a tracked function, or a
mention there of a definition that may not end, is the same error
(LUS5003). Its recursion is checked as that of any function.

### 2.9 Modules and visibility

A file is a module. `public` exports a name. On a type, `public` on the definition
exports the type only (opaque outside: no construction, no `match`); `public` on
a constructor exports that constructor. An exhaustive `match` needs every
constructor visible, so in practice a module exports all or none.

A value that holds tokens is opened only where its constructor is visible.
Inside the content of a cell, a `ArrayList` holds the access of its buffer. That
token is taken out where it is asked, and put back where the whole is
asked, in `array_list.lus` and nowhere else: outside, the request is LUS4022
(section 4.6). A client asks a function of the module. A `tracked` value
whose type leaves one constructor is opened, and built, by the search the
same way: where that constructor is visible, and nowhere else.

**Roots and paths.** Every root the compiler is given is a directory with a
name:

```
lus check --root std=std --root app=src src/main.lus
```

The root names and the names of the prelude are a scope outside every file.
A definition or a local of the file hides one, so `std = 5;` makes `std.array_list`
a field path on a `u64` in that file and touches no other. A path from a
root is `root.folder.file`: each name but the last is a folder, a directory
that holds a module at some depth, and the last is a file `name.lus`. A
path that ends in a folder, or names a file that is not there, is an error
at the path, with the directory that was looked in: "`std` has no `array_list`"
(LUS1002). A file is under one root, the one whose directory contains it;
when several roots contain it, the deepest directory names it. A file under
no root is checked but cannot be reached. A root is a directory and never a
file, so a facade `std/std.lus` is reached as `std.std`. A root that is not
a directory, two roots with one name and one directory under two names are
errors at the command line, and so is a name under a root that is both a
file and a folder, at the path (LUS1013).

`std.prelude` and `std.machine` are always in scope: their `public` names are
in scope bare in every file, below the file's own names. The checker knows
`Natural`, `Equal` and `Accessible` by name, and the operators are sugar for
`std.machine`.

**A module is a value.** A path that ends in a file is a value. Its fields
are the `public` names of the file: `std.array_list.push`, and `array_list.push` after
`array_list = std.array_list;`, are field paths. A module has no type that can be
written, so it stands only where no type is asked: the right side of a
definition, the head of a path, the right side of a pattern binding. It is
never a parameter or a field. Where a type is asked, the error is "a module
has no type: bind it, or reach a field" (LUS1010). A root or a folder is
the head of a path and is not a value.

In the theory a module is the telescope of its `public` names in dependency
order. A field that is a type, an erased function or a tracked function is
`ghost`, a function that runs is `free`, and no field is used once. A field path on
a definition reduces to the field, so `array_list.push` is `push` of `array_list.lus`.

A definition that binds a module, `array_list = std.array_list;`, is a definition like
any other: two in one file with one name are an error, a local named `array_list`
hides it, and `public array_list = std.array_list;` exports it, so that a client reaches
`app.lib.array_list.push`. A binding in a block may bind a module or take names
from one, as a definition does.

A `public` definition whose value is a field of another module is a
re-export, and it is a definition and nothing else:
`public ArrayList = std.array_list.ArrayList;`. The type stays the type of `array_list.lus`: its
constructors are found through the alias by the expected type, and it is
opaque where `array_list.lus` makes it so. Errors print it as `array_list.ArrayList`.

**A pattern on a module.** A tuple pattern takes names from a module.
Every field of a module is named, and the entries go in any order, because
a module has no layout:

```lus
(Pointer, Access, allocate, deallocate) = std.memory;
(freeze = pin, leak) = std.memory;
```

A bare name binds the field of that name. `name = other` binds the field
`name` as `other`. `name = name` written out is an error that says to write
`name`. A field that is not listed is not bound; every field is `free` or `ghost`,
so not binding one drops nothing. A name that is not a field is an error
that gives the closest field: "`memory` has no `Hepa`" (LUS2011). A name
that is not `public` is LUS1005.

`public` before an entry exports the name the file binds: `(public ArrayList, public new) =
std.array_list;` exports `ArrayList` and `new`, and `(public freeze = pin) = std.memory;`
exports `pin`. `public` in a pattern stands at the top level only. A pattern
on a module is allowed at the top level and wherever a pattern binding is.
A pattern of one entry takes one name, `(reversed) = std.orders;`, as the definition
`reversed = std.orders.reversed;` does.

**The graph.** The graph of modules comes from name resolution, which needs
no types: a path whose head resolves to a root is an edge from the file to
the file the path ends in. A file that writes a step of section 2.10, an
index, `.pointer`, `.dereference`, a string literal or a write to a path, has an edge
to `std.memory` too, where the run has that module, though no path names
it: each step is a call of that module. That edge puts none of its names in
scope, so `Pointer` is still named by a path or a pattern on the module. A module is loaded when it is first
reached. A module reached while it is still loading is a cycle, and the error lists the
modules along it (LUS1003). A file that names itself through its root is a
cycle of one. A local or a definition named like a root hides it, and the
path is then a field path, not an edge. There is no rule on where in the
file a module is reached.

**Seeing and naming.** The checker sees every module in the graph. A value
whose type mentions a module the file does not reach is held, passed and
returned like any other: `d = facade.make();` with
`make: function () -> bx.Secret` checks in a file that has no `bx`. Naming
the type needs the path: `bx.Secret` in a file that binds nothing from the
root of `bx` is an unknown name. A type is one by the file that defines it
and its name, so the same type reached through two paths is one type.

**A `public` signature names `public` things.** The type of a `public` definition,
and the types of the fields of a `public` constructor, mention `public`
definitions only. A private definition in one is an error at the
declaration: "`make` is `public` and its type mentions `Secret`, which is
not" (LUS1011). A private name whose value is a `public` name reachable from a
root is not a private definition, and may stand there: with `Heap =
std.memory.Heap;`, a `pub` signature of the file may mention `Heap`, and
the printer prints the `public` path, `memory.Heap`. A field path through a
private constructor is allowed: `held.count` in the `room` of `push`, where
the type `ArrayList` is `public` and the client never writes the path. So is
what an operator, `decide(P)` or the table stands for at a number, as
`NaturalLess` stands for `<` on `Natural`: it is private to its module, and
every client reaches it by the operator (section 2.12). Every error
message prints a definition with its module, `bx.Secret`, never bare.

**The prelude.** A definition of the file hides a name of the prelude, and
so does a name that a pattern on a module binds. `symmetry = Type;` in a file is
that file's `symmetry`. A root name that is also a name of the prelude: as the
head of a path the root wins, as a bare name the prelude wins. A
constructor written `.name` needs nothing in scope, and `Type.name` needs
the type in scope (section 2.3); the type's module has to export the
constructor. One it does not export is LUS1005, and the error names that
module: a value of the type is built by a function of it.

**Names.** A name is whole words: `allocate`, `square_root`, `remainder`,
never `rem` or `sqrt`. The names of `std/` and of the language follow these
patterns, which the checker does not enforce:

- An operation is a noun, the same at every number and in every trait:
  `sum`, `difference`, `product`, `quotient`, `remainder`, `minimum`. Where
  `Natural` and `Integer` each have a function that no trait holds, the
  number's name comes first: `natural_minimum`, `integer_total_quotient`. A
  function that one number alone has takes no prefix:
  `truncated_difference`.
- What decides is named `decide`: the form `decide(P)`, the field of every
  trait `DecidableX`, and, with what it decides after it, an entry of the
  table of `decide` (`decide_natural_less`) and a function of a module
  (`array_list.decide_order`).
- A proposition, a type and a field whose value is a type start with a
  capital: `Less`, `Comparison`, `Owes`. Two propositions joined read as
  English, with `Or`: `LessOrEqual`, `BeforeOrSame`.
- A binder that holds an instance is named by its role where it has one,
  `item`, `key`, `first`, `second`, and by its trait in lower case
  otherwise: `addition: Addition(T)`, `decidable_order: DecidableOrder(T)`.
  A trait that fixes types, as `Allocator` fixes `Instance` and `State`, is
  held by a capital, `A`, since it is read in types as a type is: `A.Owned`.
- An instance is named `of_` and the other side (section 4.7): in the
  module of its trait, what it is over, `stream.of_file`; in the module of
  its type, the trait, `point.of_decidable_order`. Two of one trait at one
  type add what tells them apart: `person.of_order_by_name`. An instance of
  the table is the trait, `of`, the number: `order_of_natural`,
  `addition_of_machine_integer`.
- A lemma is named by a short sentence of what it states, five words and
  seven at most. A law of an operation is the subject, `is`, the law:
  `natural_product_is_commutative`. An equation is the left side, `is`, the
  right side: `length_of_append_is_sum_of_lengths`. A fact about values is
  plain English, with `<` read `below` and `<=` read `at_most`:
  `ones_are_at_most_width`. An implication is the premise, `gives`, the
  conclusion: `less_gives_successor_less_or_equal`. The type comes first
  only where the module has two types with the law. `cast`, `congruence`,
  `symmetry` and `transitivity` stay nouns.
- A name of the world outside stays as it is there: `malloc`, `epoll`,
  `xor`, and every C symbol an `external` names.

### 2.10 Cells and paths

**Addresses.** An address is a value of type `Pointer(T)`, a former of `memory.lus`
that the checker and the backend know, as they know `u64`:

```
public external Pointer: function (T: Type) -> free Type;
```

`Pointer(T)` is one word, the address of a cell of `T`. It is of class `free` whatever
`T` is: an address is copied, stored and passed as a `u64` is. Its number is
above zero, and the cell ends below `2^64`: the number plus `size(T)` is below
`2^64` (below). So it is never null, and `Option(Pointer(T))` is one word too,
`.None` the zero (section 5). `T` is what the address points to. A `type` with erased value parameters is written
there with them left out, `Pointer(ArrayList(T = u64))`: they are no part of what the
cell holds (section 2.3). A declared former keeps its arguments:
`Pointer(Array(u64, 4))`.

A `Pointer` gives no right. A read or a write through it asks an access to its cell
(below), and an address whose access nobody holds is a word nobody can use.

A `Pointer` is an allocation and an offset in it, and the allocation never shows in
the source. Two `Pointer` of two allocations are never equal, whatever their
numbers. There is no `+` on a `Pointer`: an address inside an allocation is made by
`.pointer`, a field step, an index step and `slice` only (below), so it stays in
its allocation.

**What a `Pointer` says of its number.** With `a` the number of a `Pointer(T)`, `0 < a`
and `a + size(T) < 2^64`. It holds of every `Pointer` in the program, with an
access or with none, and nothing tests it when the program runs. An address
computed with no access is then never null: it lies in the cell, or at its
end, and the end is below `2^64`.

| A `Pointer` is made by | Why it holds |
|---|---|
| the cell of a local, of static memory, of an allocator, of `alloca`; an address constant | No allocation holds the address zero, and none ends at `2^64`. An `external` that gives a `Pointer` assumes it, as it assumes its type |
| `p.f.pointer`, the address of a field | The field lies inside the record: its offset plus its size is at most the size of the record |
| `index`, and `x[i].pointer` | It owes `NaturalLess(natural(i), n)`, so the cell lies inside the array |
| `slice` | It owes `NaturalLessOrEqual(natural_sum(natural(from), natural(count)), n)`, so the range lies inside the array. A range of no cell at the end of the array has the number of that end, which is below `2^64` and above zero |
| `retype`, and `bytes_of` and `value_at`, which are it | The same number, and `retype` owes `NaturalLessOrEqual(size(U), size(T))`: the cell at the new type is no larger |
| a cast between equal types (section 3.4) | The same number, and equal types have one size: a cast goes between `Pointer(A)` and `Pointer(B)` only with a proof that `A` is `B` |
| the view of the address of a cell of a some-type at the parameters an access states (below) | The same number: the parameters left out are no cell, and the layout is the same at every value of them (section 5) |
| a read of a cell that holds a `Pointer(T)` | The word is a `Pointer(T)` that was made before |
| `from_exposed` | It gives back `at: Pointer(T)`, the address of an access it takes, and `placed` holds of that address at `T` |
| `from_bytes`, and a read of a cell whose access came from an access to bytes by `as_value`: a `Pointer` in a union, in a buffer, in a record copied by its bytes | `Valid` at `Pointer(T)` owes the bound: the pieces are those of a `Pointer(U)`, the address is not null, and a cell of `T` there ends below `2^64` (section 3.5) |
| `with_address` | It owes both: `not_null` and `fits` (below) |

`pack` and `unpack` take a value and no address, and give it at the same `T`:
a `Pointer` in it points to the type it pointed to. `Unaligned(T)` has the size of
`T`: an address of one is an address as any other. `to_bytes` makes no `Pointer`:
it gives the pieces of each address in the value, and each piece names the
type its address points to.

`at_cell(at, i)` and `at_offset(at, from, count = k)` ask nothing of `i` and
`from`, and name an address at any number. Both are erased (below), so what
they name is no word of the program: a call of an erased function stands in a
type and in a proof only (section 1.3), and never where a `Pointer` that runs is
expected. A `Pointer` in the program at such an address is made by `index` or
`slice`, which owe the bound.

**A cell and its content.** A **cell** is a place in memory that holds a `T`:
what a `Pointer(T)` points to. An allocation makes one (section 4.2), a local with
an address is one (below), and so is a cell of static memory (section 2.2).
Each field of a record in a cell is a cell, and each element of an array in a
cell. The **content** of a cell is a value of `Content(T)` of the prelude,
which is `.Uninitialized` or `.Initialized(v)` with `v: T`:

```
public Content = ghost type (T: Type) { public Uninitialized, public Initialized(value: T) };
```

A `T` where a `Content(T)` is expected is its `.Initialized`, and so is a constructor
`.C(...)` of `T` there: `Access(at, .Node(item, next))` reads
`.Initialized(.Node(item, next))`. The printer shows `v`, never `.Initialized(v)`. `.Uninitialized`
is a value of `Content(T)` and nothing else: it stands in types and in
`[.Uninitialized; n]`, never as a value in the program (section 2.11). A content is
**full** when it is `.Initialized(v)` and `v` has no empty cell in it: an array in
`v` is the list of the contents of its cells (below), and each of them is
full, at any depth. `Full(content)` of the prelude says so, and the checker
decides it (section 3.1). A read of a whole cell and a `move_out` owe it, so
the value they give has no byte that nothing defined.

**`Access`.** The right to use a cell is a token:

```
public external Access: function (T: Type = _, at: Pointer(T), content: Content(T), part: Part = 1) -> tracked Type;
```

`Access(at, content, part = part)` is an **access** to the cell at the address `at`.
It says what the cell holds, and which part of the right it is (below). It is
of class `tracked`: it is counted, and it is not in the program. `Access(at,
content)` has part 1, the **whole** access. A call never names an access: the
checker finds it by its address (section 4.6). In a signature `part = _` takes
an access of any part (section 2.3).

What a use of a cell asks of its access, and what it leaves:

| Use | Asks | Leaves |
|---|---|---|
| a read at a type of class `free` | any part, and a full content | the access as it was |
| a read at a type of class `linear` | part 1, and a full content | the content `.Uninitialized`: the value moved out |
| a write | part 1, and a content that is `.Uninitialized` or of class `free` | the content written |
| the end of the cell | part 1, and a content that is `.Uninitialized` or of class `free` | nothing: the access is used |

A cell ends at the `}` of its local (below) or at a `deallocate` (section 4.2). A
read of a content that is not full is the error "`x` is uninit since line 12,
where it was moved" (LUS4005). A write over a full content of class `linear`, and
the end of a cell that holds one, would drop it: "`x` holds a `ArrayList`: it cannot
be dropped", or "cannot be freed" (LUS4006). Where no access to the cell is in
scope the error is LUS4018, and where part 1 is asked and less is held it is
LUS4019; both say where the access went (section 4.6).

A read and a write are calls of three functions of `memory.lus`, as an
operator is a call of an extern of `machine.lus` (section 2.12). Each is one
load or one store (section 5):

```
public external read: function (T: free Type, at: Pointer(T), content: Content(T), part: Part,
                           full: Full(content), access: Access(at, content, part = part))
    -> (got: T, same: Equal(.Initialized(got), content), access);

public external move_out: function (T: linear Type, at: Pointer(T), content: Content(T),
                               full: Full(content), access: Access(at, content))
    -> (got: T, same: Equal(.Initialized(got), content), access: Access(at, .Uninitialized));

public external write: function (T: linear Type, at: Pointer(T), access: Access(at, .Uninitialized), value: T)
    -> (access: Access(at, value));
```

A read at a type of class `free` is `read`, and at any other type it is
`move_out`. A write over `.Uninitialized` is `write`. A write over a content of class
`free` is `forget` (below) then `write`: the content needs nothing to end, so it
is forgotten, and the store is the same. `part` of `read` is a binder that
only the access found fixes, so a read takes all that is held of the access,
any part, and gives it back (section 4.6). The call takes the access and so
is no term (rule 6 of 1.3): it is bound in front of its statement, and its
tokens go back into scope with no name (section 2.7). A read stands in code
only. A type speaks of what a cell holds through the content of its access,
never through the address.

**Reading is knowing.** A read gives a value and the equation `same` between
that value and the content. The checker takes the equation apart where it binds
the value, as `.Reflexivity = same;` does (section 2.7). So the value a read binds is
the content read, by conversion, and no proof cites the read:

```
.Some(value = (at = cell)) = memory.allocate(T = u64).made else {
    .None { ... }
};                                 // Access(cell, .Uninitialized) and the Allocation of cell are in scope
mutable cell.dereference = 7;                // the access is Access(cell, 7)
seven = cell.dereference;                // seven is 7, and the cell still holds 7: u64 is `free`
memory.deallocate(at = cell);            // the content is forgotten, as free asks
x = cell.dereference;                    // error: there is no access to `cell` here (LUS4018)

.Some(value = (at = slot)) = memory.allocate(T = ArrayList(T = u64)).made else {
    .None { ... }
};
mutable slot.dereference = numbers;          // numbers moves in
back = slot.dereference;                 // and out: the access is Access(slot, .Uninitialized)
memory.deallocate(at = slot);
```

A cell has one type, the `T` of its `Pointer(T)`, and a write gives it a value of
that type. A cell of a some-type takes any value of it (section 2.3): a cell of
`ArrayList(T = u64)` takes a `ArrayList` of any `items`, since the type of the cell leaves
them out, and the access says which `ArrayList` it holds. So the type of a cell stays
what it is, and what a write changes is the content of the access.

**Forgetting.** A content of class `free` may be forgotten. Where an access with
the content `.Uninitialized` is asked and the access held has a content of class `free`,
the checker empties the content first: that is the first `deallocate` above. It is a
change of the content, as a write is, and not an equation. `Equal(.Initialized(v),
.Uninitialized)` is false and stays false. Forgetting goes cell by cell. A record in a
cell is forgotten field by field: a field of class `free` is forgotten, and a
field used once must have been moved out already. An array is forgotten cell by
cell: a request for `[.Uninitialized; n]` of an array of a type of class `free` forgets
each cell that is full, whatever the others hold. `n` need not be a number
the checker knows: an `Array(T, n)` of a `T` of class `free` is of class `free`, and
where the cells are not known one by one the array is forgotten whole.

**Paths.** A path is a variable followed by steps. There are three steps:

- `x.f`, the field `f` of a record;
- `x[i]`, element `i` of an `Array(T, n)`;
- `x.dereference`, the cell an address points to.

A **place** is what has an address: a variable held at `linear` or `free`, a field of a
place, an element of a place, and the `.dereference` of an address. The postfix
`.pointer` gives the address of a place: `x.pointer`, `point.x.pointer`, `buffer[i].pointer`.
It only computes an address, and touches no access. It comes last, and it is
not a step of a write or of a pattern (section 2.1). `.pointer` of what is no
place, `f(x).pointer`, is the error "keep the value in a variable first" (LUS2038).
An index step reaches its element through the address of the array, so it
too stands on a place only: `f(x)[i]` is the same error. `p.dereference.pointer` is `p`.

- A field or an index step goes through a `Pointer`, at any depth: `p.x` with `p:
  Pointer(Point)` is the field `x` of the cell `p` points to, and `pp.x` with `pp:
  Pointer(Pointer(Point))` is the same field of the point. A step through a `Pointer` that
  is held in memory is a read of that `Pointer`: `vector.buffer[i]` reads the field
  `buffer` of the cell of `vector`, and then names element `i` of what `buffer`
  points to.
- `.dereference` is written where the whole cell is meant, so never before a field or
  an index step: `p.dereference.x` is the error "write `p.x`: the step goes through
  the address", and `.dereference` on what is not a `Pointer` is the error "`x` points to
  nothing" (LUS2011). `pp.dereference` is the address `pp` points to, and
  `pp.dereference.dereference` the point. `p` alone is the word, and `p` where a `T` is
  expected is a type error, never a coercion.
- `x[i]` with `i: u64` owes `NaturalLess(natural(i), n)`, a hole of 3.1. `x[i].pointer` owes
  the same: the address of an element is the address of a cell inside the
  array. The address one past the end is `memory.slice(at, from = n, count =
  0).piece`, the address of an array of no cell, and no access is at it.
- `memory.slice` gives the address of a range of an array, and `memory.index`
  is the function `x[i].pointer` stands for (below).

A path that ends in a cell is read where a value is expected, and written by
`mutable path = e;` (section 2.7). In an erased position a path goes through no
`Pointer`: the address says nothing of what its cell holds, and the content is
named through the access, `held.count`. An index step goes through the address
of its array, so `x[i]` reads nothing there either (LUS2011): the element is
named through the content, by `nth` or `content_at` of the prelude. A path that only computes an address,
`held.buffer[index].pointer`, stands there as any term does. Nothing runs there, so
no `index` is called: the address of an element is `at_cell(at, natural(i))`, the
name a cut gives the cell (section 4.6), and the bound that `x[i].pointer` owes is
decided there. `held.buffer[index].pointer` there is `at_cell(held.buffer,
natural(index))`.

A field path on a module is section 2.9.

**A local with an address.** A local is a variable of a body: a parameter, a
name a binding or a pattern binds, a loop state. A local is a value, and the
backend holds it where it wants. A local whose `.pointer` is taken anywhere in its
scope, or whose type holds an `Array` that is not behind a `Pointer` nor in a field
written `ghost` or `tracked`, is a **local with an address**:

- It is a cell, and it lives in the frame from its binding. In an async
  body, a local whose scope holds an `await` lives in the frame of the task,
  not in the frame of a step: its address is the same at every step, and no
  stop copies it (section 4.11). Its whole access is
  in scope from there, with no name. So is its **frame mark**, a token of the
  built-in type `Frame(at)`, with `at` the address of the cell. The end of the
  cell takes it, once, and nothing else does: no declaration gives a frame mark
  or takes one. The cell stands only as a binding: it is made where the local
  is bound, written there with the value of the local, and it ends in the
  scope of that binding. So its frame mark always has an end.
- A read by name reads through that access, and `mutable x = e;` writes through it.
  So the rules of a cell hold of it: a read of a value of class `linear` moves it
  out and leaves `.Uninitialized`, and a write asks the whole access.
- `x.pointer` has the type `Pointer` of the type of `x`, with every positional value
  parameter of a `type` left out (section 2.3), but one its layout reads
  (section 5). That one stays as the type of `x` has it, so the cell has a
  size where it is made: a local of `Future(F, first)` has a cell of
  `Future(F)` at its `F`, of some `first`.
- In an erased position `x` is the content of its cell: the content of the
  access in scope there (rule 1 of 1.3). A step on it there is a projection of
  that content.
- The cell ends at the `}` of the scope of `x`, after the last statement of the
  block and before its value is given or a call in tail position is made
  (section 2.14). There the access has to be whole and in scope (LUS4019), and
  the content `.Uninitialized` or of class `free` (LUS4006). The end uses the access and
  the frame mark.

Any other local has no address and no access. `mutable x = e;` on it is a rebinding
(section 2.7): `x` has the new value for the rest of the block. The new value
has the type of `x` up to its erased value parameters, and `x` then has the
type of the new value.

```
fill = function (T: free Type, n: Natural, buffer: Pointer(Array(T, n)), old: ghost Array(T, n),
                 access: Access(buffer, old), count: u64, same: count == n, value: T)
    -> (access: Access(buffer, [value; n])) { ... };

demo = function () -> (total: u64, same: natural(total) == 14) {
    pair: Array(u64, 2) = [3, 4];                    // in the frame, with Access(pair.pointer, [3, 4]) in scope
    fill(buffer = pair.pointer, count = 2, value = 7);   // the access goes, and comes back as [7; 2]
    (total = pair[0] + pair[1])                      // read by name, through the same access
};
```

```lus
(Pointer, Access) = std.memory;

escape = function () -> (at: Pointer(u64), access: Access(at, 1)) {
    x: u64 = 1;
    (at = x.pointer)                   // error: there is no access to `x` here: it went to the `}` of `x` (LUS4018)
};

dangling = function () -> (at: Pointer(u64)) {
    x: u64 = 1;
    (at = x.pointer)                   // accepted: only the address leaves
};
```

The cell ends before the value of the block is given. So an access that the
result asks is not there to give: in `escape` the error is LUS4018, "it went
to the `}` of `x`", and not LUS4019. A `Pointer` that outlives its cell is a word
nobody can use: the access ended with the cell, so nothing reads or writes
through it.

A value moves as always: `w = v;` moves a value used once and copies a copyable
one. A `Pointer` is a `free` value and is copied.

**Records.** For a type with one constructor, and for a tuple, `v.field` names
one field of `v`. A path may go deeper: `v.inner.field`. It needs the
constructor to be visible (section 2.9), so outside its module a resource still
leaves only through an exported function. A path is for a type with one
constructor, but a quotient, whose value only a `match` reads (sections 1.5
and 2.6); any other value is taken apart with a binding. On a some-type a
path goes through to the value, and reaches a parameter left out by its name
(section 2.3).

The one constructor may refine an index. The type of a field stands under
the parameters of the type and the projections of the fields before it, as in
any record, and the indices of `v` are not read. So a path gives the field
and not the equation of the index. With `full: Full(content)` of the prelude,
whose one constructor is `Full(value: T = _, filled: Filled(value)):
Self(.Initialized(value))`, `full.value` is a `T` and `full.filled` proves
`Filled(full.value)`, and nothing ties `full.value` to `content`. A binding
or a `match` gives that equation, since it unifies the indices (section
2.6). After `mutable v.field = e;` the whole `v` is the constructor applied
to its fields as they are then (below), at the index it fixes at them.

**A record is its fields.** Usage is counted per path:

- `v.field` is a use of that path and of no other. A field held at `free` or `ghost`
  is read any number of times. A field used once is moved out, once.
- `v` by itself is one use of every field of `v`.
- Every path held at `linear` or `tracked` must reach exactly 1, and the branches of
  a `match` must agree path by path.
- A branch of a `match` may make the type of `v` a record: the type is a
  `match` on the scrutinee, and computes there (section 2.6). The paths of `v`
  written in that branch are counted in it, each against the fields the type
  has there. Outside the branch `v` counts as a whole: used once where the
  branch used a field, and not used where it used none.

`mutable v.field = e;` on a local that is a value writes that path, and only that
path. A use of `v` as a whole is the constructor applied to the fields as they
are then, checked in one go. So fields that depend on each other are replaced
one after the other, the record may be invalid in between, and the error, if
any, is at the whole use. A field that was moved out and not put back makes the
whole use an error that names the path.

What this adds to the core is projection: `v.field` is the field of a tuple or
of a constructor application, and on a constructor under a cast (section 1.5)
it is the field cast along the cast's equality, as the branch of a `match`
reads it. It is stuck on anything else. A type needs it,
since `NaturalLess(natural(held.count), natural(held.capacity))` has no block to bind the fields in.
Eta makes `v` its constructor applied to its projections where its type has
one constructor and no index (section 1.5). A pattern binding, `.ArrayList(count,
cap, buf) = held;` or `(first, second) = pair;`, names the fields, and from
there on `held.count` is `count`. A lambda that mentions `v.count` in a type captures that
field and not `v`.

A path is not a pattern (section 2.1). A result that goes to a path is bound
first and written after: `(got) = array_list.get(vector = numbers.pointer, index = mid);
mut best.item = got;`.

**A record in a cell.** A record in a cell is its fields in cells: `p.f` is the
cell of the field `f` inside the cell of `p`, the address of `p` and an offset,
`&p->f` in C. `p.f.pointer` is that address, a `Pointer` of the type of the field. An
erased field and a `tracked` field occupy no cell: a path to one is a
projection of the content, and never a load.

An access to a record whose constructor is visible is
**cut** into one access for each field in the program, at the same part, and
one token more, the **shell** of the record. It is **mended** from the shell
and the fields. The checker does both, where a field or the whole is asked
(section 4.6):

- A read or a write of `p.f` asks the access to the cell of `f`, and cuts the
  access to `p` to get it. A field is written while the others stand.
- The cell of a field whose type mentions other fields has the type of the
  field with those fields left out, a some-type (section 2.3): the fields
  left out are its erased fields, and the value of the field is its `self`.
  Its fields are what the field mentions, each under its own name: the
  parameters left out of the type of the record first, then the fields of
  the record, each in the order of the declaration, and the field last, as
  `self`. In a `ArrayList`,
  `buffer: Pointer(Array(T, natural(capacity)))` mentions `capacity`, so the cell of `buffer` takes a
  `Pointer(Array(T, natural(c)))` at any `c`, and `mutable vector.buffer = to;` is accepted
  whatever the cell of `capacity` holds then. The mend checks the fields against
  each other. A field **mentions** another field, or a parameter of its type
  that is left out, when that one occurs in its type after evaluation with
  definitions kept folded, directly or through one that it mentions.
- The cut of an access to a cell of a some-type goes through to the fields of
  its value, the field `self`: the parameters left out are erased and are no
  cell. A tuple type with no field `self` is a record like any other: a cell
  of `(k: ghost u64, v: Point)` is cut into the cell of `v` and a shell that
  holds `k`.
- A field whose type mentions erased fields only, parameters left out of the
  type of the record or fields of class `ghost`, is at the values that the
  access to the record states, where it states them. With the access
  `Access(at, .Initialized(v))`, or the shell its cut left, `Shell(at, .Initialized(v))`,
  the address of the field and its cell have the type of the field at the
  values `v` has there, and no some-type: the shell keeps those fields at
  those values until the mend, and the mend takes the cells at those types
  whatever content it gives. The value of a some-type is such a field, and
  its address is the address of the cell, since the parameters left out are
  no cell: with `Access(at.slot.pointer, .Initialized(value))` and `value:
  TaskCell(F, args)`, `at.slot.ref` is a `Pointer(TaskCell(F, args))`
  where that type is asked, and `at.slot.result.pointer` is a `Pointer(F.Output(arguments))`.
  A function written over the exact parameters takes the cell with no copy.
  Without an access or a shell that states the content, the fields are left
  out, as above.
- The view is good only while an access says so. Each use of the address
  asks an access at the type the view states. When the cells are emptied and
  mended into the access to the whole cell, its content `.Uninitialized`, that
  access is at the some-type: no access at the full type is left, and a use
  of the address viewed is refused (LUS4018). A view costs nothing: an erased
  field has no cell, and the layout of a type is the same at every value of
  its erased parameters (section 5), so the two addresses are one number.
- An empty cell of a some-type is an empty cell of its full type at any
  values of the parameters it leaves out, and back: `Access(at, .Uninitialized, T = S)`
  is taken as `Access(at, .Uninitialized, T = F(p))`, at the same part, and the second
  as the first. It is a move of the checker (section 4.6), built in, and
  nothing runs: an empty cell holds no value its parameters must agree with,
  and the layout is the same at every `p` (section 5). Where `Pointer(F(p))` is
  asked of the address of an empty cell of `S`, the cell is taken at `F(p)`
  first and the address is viewed at it, by the access at `F(p)`; where an
  access at `S` is asked of a cell held empty at `F(p)`, or a mend asks a
  field empty at `S`, it is taken back. A cell whose access was cut is not
  taken, and a full cell only as the next item says: its fields hold values
  of one type. So a child
  is started in an empty slot at its arguments, its fields stay at that
  type while it runs, and the slot is taken back at the some-type once they
  are emptied (`emptied` of `driver.lus`, section 4.11). After that, a read through an address viewed before finds an
  empty cell, and a write through it takes the empty cell at the type the
  view states.
- A full cell of a some-type is a full cell of its full type at the
  parameters its content packs, and back: `Access(at, .Initialized(packed), T = S)`,
  where `packed` holds `p` and then `value`, is taken as `Access(at,
  .Initialized(value), T = F(p))`, at the same part, and the second as the first with
  `packed` the tuple of `p` and `value`. It is a move of the checker, built
  in, and nothing runs: `value` has the type `F(p)` already, and the layout
  is the same at every `p`. Where an access at `F(p)` is asked of a full
  cell of `S` whose content packs `p`, the cell is taken at `F(p)`; where an
  access at `S` is asked of a cell held full at `F(p)`, it is taken back. A
  full cell is not taken at other parameters than the ones its content
  packs. So with `Held = type (K: Kit) { Held(n: u64, gate: K.Gate) }` and
  `Gate: tracked Type`, whose layout does not read `K`, the cell of a local
  `box: Held(kit)` is of `Held` (above); `box` is given with its access to
  a function over `Pointer(Held(kit))`, and the access is taken back at `Held`
  where `box` is read or its cell ends.
- In a type, where it stands erased, the address of a cell of a some-type,
  and of a field of it whose type names its erased fields, is an address of
  the full type at any values that the type it stands in names: the type of
  a token at that cell, `Access(at.slot.frame.state.pointer, .Initialized(s), T =
  F.State(args))`, names it so. An address grants nothing; the token
  says which type the cell has, and only a move or a view makes one.
- `Shell(at, content, part, taken)` is what is left of the access to the
  record at `at` when its fields are taken: its erased fields and its
  padding. `content` is the content the record had where it was cut, and
  `taken` the `tracked` fields that came out of the cut whose type is not
  all there is of them (below), in the order of the declaration, each with
  its type: a `List(Piece)` of `memory.lus`, whose `.Piece(T, token)` is
  erased, and `.Nil`, the default, where none came out, as from an empty
  cell. It is a token of `memory.lus`, of
  class `tracked`. Only the cut makes one and only the mend takes one, and
  both are built in.
- The cut gives what it gives for each field in the order of the
  declaration, and the shell last, whose `taken` names the tokens it gave
  before it. A token that comes out of a cut is new, as each value a pattern
  binds is: no shell names a token that another cut gave, or that the
  program made.
- Mending takes the shell, the access to each field and the `tracked` fields
  that came out. It compares the fields with the content of the shell. A field
  in the program is compared by the content of its access. A `tracked` field
  is a request at the type that the content of the shell gives it, answered by
  conversion and then by 3.2 (section 4.6), and the token that answers holds
  what the content of the shell has there only where it is **the one the
  shell names**: the token of its place in `taken`, by conversion. Where
  the **type is all there is of it**, every token of the type is that one,
  by conversion too (section 1.5): `Access`, `Allocation`, `Shell` or `Stake`,
  `Open` of `system.lus`, or a tuple of such types. A type a later
  instance fills in, `A.Owned` of an allocator `A`, is not one. Any other
  token of the type holds what it is: a `.Pending` given back where the
  cut gave out a `.Read` of the same type holds `.Pending`, and so does a
  token that a call gave back for the one the cut gave out. Where each field
  holds what the content of the shell has, the mend gives back the content of
  the shell, at any part: after its reads, `get` of `array_list.lus` gives `read`
  back as `Access(vector, held)`. The search of 4.6 offers the token the
  shell names first.
- Otherwise mending asks part 1 (LUS4019), and is a use of the whole. It gives
  any content whose fields are what the cells hold: each field in the program
  is the content of the access to that field, and each `tracked` field is
  found (section 4.6) and is, in the content, the field of the content of the
  shell where the token is the one the shell names, and the token
  otherwise. Where a content is asked, it is that one, compared
  field by field, by conversion and then by 3.2: a content that no constructor
  writes, a variable `held`, is given when its fields are those. Where none is
  asked, it is the constructor applied to the contents of the fields as they
  are then, with its erased fields found or decided (section 2.3). The shell
  keeps an erased field whose type at the content of the shell is the type
  it has now. Such a field that nothing else fixes is the one of the shell,
  and so is such a field that is a proposition of the constructor (section
  2.3), before any proof of it is decided. Any other erased field, and one
  whose type changed, is found or decided at the new content. The mend is
  checked in one go. The record may be invalid in between, and the error, if
  any, is where the whole is asked.
- Where the content that is asked is known, it says which of the two mends is
  tried. Where it is not, the first is tried first. A content asked as
  `.Initialized(v)` with an unknown anywhere in `v` is not known: the statement
  fixes the unknown only where it runs, after the mend.
- So below part 1 mending gives back the content of the shell and no other:
  the erased fields of a shared record are not chosen again, and each
  `tracked` field is the one the shell names, or the mend is LUS4019, "the
  shell of `p` gave out another `Answer` at `answer`".
- An access whose content is `.Uninitialized` is cut into accesses whose contents are
  `.Uninitialized`, and mended from them. So a record is built in its cell field by
  field. An empty cell holds no token: no `tracked` field comes out of such a
  cut, and its mend takes none.
- What a cut gives is bound before it is taken apart, as the value of a call
  that is no term is (section 2.7): a pattern takes apart the name it is
  bound to, and no path reads a field of the cut itself.
- A `tracked` field of the content comes out at the cut, and not where it is
  asked. It comes out as itself when the part is 1. Below 1 it comes out only
  when it is an `Access`, an `Allocation`, a `Device` (section 4.2), a `Stake`
  (section 4.8) or a `Seen` (section 4.10), the five tokens that have a part,
  or the token of an allocator, `A.Owned(instance, at, part)` with `A` an
  `Allocator`, whose record splits and joins it (section 4.7), at its part
  scaled by the part of the cell, `part_product(outer, inner)`. A content that holds any other
  token is not cut below 1: "the content holds a `Prophecy`" (LUS4019).
  `Splits` says it of a type (section 3.7).
- Where the constructor is not visible the access is not cut, and no token
  comes out of it (LUS4022, section 2.9).
- A record whose one constructor refines an index is cut and mended as any
  other, and so is a local with an address of such a type: the type of a
  field names the parameters and the fields before it, never an index
  (above). The content of the access, where it is a variable that nothing
  took apart, is taken apart by a pattern binding where index unification
  defines it (section 2.6): each index of its type is a variable of the
  scope that nothing defines, and no two are one. The cells then hold the
  variables of the binding, and the binding gives the equation of the
  index. Elsewhere unification could leave an equation open, and the cut
  names the fields of the content by projection.
- The mend that gives back the content of the shell owes nothing more. The
  mend that builds the constructor at the fields as they are builds it at
  the index the constructor fixes at them. An index that the type of the
  cell leaves out, in a cell of some value of the former (section 2.3), is
  that one. Any other index that does not convert with the one of the cell
  is an equation the mend owes, decided by 3.1 and 3.2 with the hypotheses
  in scope where the whole is asked, and the content is the constructor
  cast along its proof (sections 1.5 and 3.4). Where it does not hold, that
  is the error of the hole there: "`p` is asked whole, and its constructor
  fixes another index than its cell has". The equation of the index of a
  value is no hypothesis (section 3.1): where the fields the index reads are
  those of a content that no binding took apart, the program states it.

```lus
(Pointer, Access) = std.memory;

Point = type { Point(x: u64, y: u64) };

move_right = function (p: Pointer(Point), old: ghost Point, write: Access(p, old),
                       fits: old.x + 1 < power_of_two(64))
    -> (x: ghost u64, moved: x == old.x + 1, write: Access(p, .Point(x, y = old.y))) {
    mutable p.x = p.x + 1;             // one load and one store, at the offset of `x`
};
```

```
Header = type { Header(length: u64, kind: u64) };

// header: Pointer(Header), with Access(header, .Uninitialized) in scope
mutable header.length = 0;             // the access is cut: the cell of `length` is written, and the shell stays in scope
mutable header.kind = 3;               // mended where it is asked: Access(header, .Header(length = 0, kind = 3))
```

In `move_right` the read of `p.x` gives `old.x`, by conversion. The body has no
value: `x`, `moved` and `write` are found where it ends (section 2.5), `x` from
the content the write left and `moved` from the equation of `+`.

A token inside a content is used by following the path. `get` of `array_list.lus`
(section 2.3) holds `read`, an access of any part to a `ArrayList`, whose content
`held` holds the access to its buffer:

```
(got = vector.buffer[index])
```

`vector.buffer` is read through `read`, cut by field. The element is read through
`held.buffer_access`, which comes out of the content at the cut, at the part of
`read`, and goes back in where `read` is given back: every field holds what
`held` has, so the mend gives `Access(vector, held)`. Only `array_list.lus` sees the
constructor, so only there does it come out.

A record in a cell is changed field by field, with no move of the whole.
`resize_to` of `array_list.lus`, which `grow` and `reserve` call, gives a `ArrayList` a
larger block by two writes:

```
mutable vector.capacity = bigger;
mutable vector.buffer = to;               // to: Pointer(Array(T, bigger))
```

The tokens of the new block are in scope, and where the access to `vector` is
given back the mend finds them and checks the three fields against each other.

A read of the whole takes a record out of its cell, and a write of the whole
puts one in: `.ArrayList(count, capacity, buffer) = vector.dereference;` moves the `ArrayList` out, puts
its tokens in scope and leaves the cell `.Uninitialized`, and `mutable vector.dereference =
.ArrayList(len, cap, buf);` finds them back.

**A variant in a cell.** A value of a `type` of several constructors, none
of which refines an index, is a **variant**. In a cell it is its tag and
the fields of one constructor, at the offsets of section 5: the cell of the
field `f` of `.C` is `&p->u.c.f` in C. Where the access to the cell states
its constructor, `.Initialized(.C(fields))`, the cell is the record of `.C`:

- `p.f` is the cell of the field `f` of `.C`, and `p.f.pointer` its address, a
  `Pointer` of the type of that field. The constructor is the one the access in
  scope at `p` states where the path is written: in the branch `.C` of a
  `match` on `p` (section 2.6), or after a write of `.C(...)` whole. In the
  branch, an access whose content is `.Initialized(x)` states `.C` whatever `x`
  is: a name, which the branch defines as `.C(fields)`, or any other value,
  a path as `want.operation`, which the hypothesis of the branch equates with it,
  and the access is cast along that equation. A path
  to a field of a variant whose access states no constructor, outside a
  branch that names one (below), is LUS2011: "`p` holds a `Seat`, of
  several constructors: `match p` to reach a field".
- The address of a field of `.C` is an address of its own, `p.f.pointer`, which
  names that field of that constructor whatever the cell holds. Two fields
  of two constructors may lie at one offset, and no law relates their
  addresses: only an access cut at `.C` is at the fields of `.C`.
- Where no token at `p` states a constructor, `p.f` is at the constructor
  of the innermost branch around the path of a `match` on a value of the
  type of the cell: in the branch `.C` of `match state`, `state` of that
  type, `p.f.pointer` is the address of `f` of `.C`, the one the branch `.C`
  of `match p` gives. Nothing ties `state` to the cell: the address names
  that field whatever the cell holds, and grants nothing. A read or a
  write of `p.f` there asks the access to the cell of `f`, which only a
  cut at `.C` gives (LUS4018 where none is in scope). So a type names a
  field of a variant in a cell by the state it is at:

  ```
  Lent = function (at: Pointer(S), state: ghost S) -> tracked Type {
      match state {
          .A(m) { Access(at.m.pointer, .Initialized(m)) }   // S = type { A(m: u64, n: u64), B(k: u64) }
          .B(k) { Access(at.k.pointer, .Initialized(k)) }
      }
  };
  ```
- The access is cut and mended as the access to a record is (above), with
  the fields of `.C`. The shell keeps the tag, and the erased fields of
  `.C`: the mend gives back `.C` and no other constructor. Below part 1 it
  gives back the content of the shell. At part 1 it gives `.C` of what the
  cells hold, or `.Uninitialized` where every field in the program is `.Uninitialized`, as
  a record is mended to `.Uninitialized`: the tokens of the content came out at
  the cut, and are the program's. A mend to another constructor is LUS3002:
  "the cell is mended at the constructor its shell keeps".
- A token in the content comes out at the cut, as a token of a record
  does: as itself at part 1, and at its part scaled below it (section
  4.6).
- The tag is read by a `match` on the address, and written by a write of
  the whole cell, `mutable p.dereference = .D(...);`, which stores the tag and the
  fields of `.D`. It asks the whole access with a content `.Uninitialized` or of
  class `free`, as every write does: the mend of the fields of `.C`, emptied
  or of class `free` and forgotten. So a field of `.C` that is moved out and
  not put back, or whose access went to a callee, keeps the tag from being
  written: LUS4006 or LUS4018. Nothing writes the tag alone: a cell whose
  tag says `.D` and whose fields hold nothing is no content.
- The shell keeps the tag, so a `match` on the address reads it through
  `Shell(p, .Initialized(v))`, at any part, where no access at `p` is in scope.
  The shell is only mentioned, as the access is (section 2.6), and stands
  for it: the branches refine `v`, and nothing is mended. This holds where
  the layout of the type is known there (section 5) and is the tag shape,
  whose tag is bytes of its own at offset 0 that no field covers, or keeps
  no tag, so the `match` reads nothing. A type of the niche shape keeps its
  tag in a field of `held`, and the cut gave that field out; a layout not
  known may be that one. There, and where the content of the shell is not
  `.Initialized(v)`, the `match` finds no access: LUS4018, which says why the
  shell gives no tag, "the shell `shell` holds no byte of the tag: `Slot`
  keeps its tag in a field; add `#[tagged(u8)]` to `Slot`", with the
  smallest width that holds its constructors (section 2.2).

```
// seat: Pointer(Seat), with Access(seat, old) in scope
match seat {
    .Woke {
        mutable seat.ticks = seat.ticks + 1;  // the field of .Woke, in place: the access is mended to .Woke at the end of the branch
    }
    .Free {
        mutable seat.dereference = .Woke(ticks = 0);  // a .Free has no field: the cell is written whole
    }
}
```

**Arrays.** `Array(T, n)` is a type: `n` values of `T` at consecutive
addresses, `n: Natural`. It is a former of the prelude that the checker and the
backend know:

```
public external Array: function (T: linear Type, n: Natural) -> linear Type;
```

It has the class of `T`, by a rule of the checker, and `Array(T, 0)` is `free`.
Its layout is `n` times the layout of `T`, so as a local, a field or a tuple
entry `n` has to be a closed term, or it is the layout error of section 5
(LUS6002). Behind a `Pointer` it may be anything: `allocate_array` gives a
`Pointer(Array(T, natural(count)))`. A local array is a local with an address. Two
array types are the same when 3.1 decides their lengths equal (section 3.4).
`[e; n]` and `[a, b, c]` are its values (section 2.11); there is no other
spelling of the type.

An `Array(T, n)` in an erased position is the list of the contents of its
cells, a `List(Content(T))` of length `n`. The checker knows that length, by
`array_length`, which the prelude declares with `Array`, so it holds in every
file, whatever the file imports (section 2.9):

```
public external array_length: function (T: linear Type = _, n: Natural = _, a: ghost Array(T, n)) -> length(a) == n;
```

So the content of a cell of `Array(T, n)` is `.Initialized` of that list, or
`.Uninitialized`. The checker goes from `.Uninitialized` to `[.Uninitialized; n]` and back where
either is asked, with the whole access only: two parts of one access never
spell one content two ways. A `List(T)` where a `List(Content(T))` is expected
is the list of its full cells, `contents(items)`, and the printer shows
`items`. Unification goes under `contents` (section 2.3).

**The two readings of an array.** The type `Array(T, n)` is read by the class
the position holds the value at, and the mark of a binder says which.

- Held at `ghost`, in an erased position, it is the list of the contents of its
  cells, as above: each `.Initialized(x)` or `.Uninitialized`, and of a cell that is not
  written nothing is known.
- Held at `linear` or `free`, in a position that runs, it is `n` values of `T`: a value
  the program has in hand. It got it by a literal, `[a, b, c]` or `[e; n]`; by
  a call that gives values; by a read of a whole cell, which owes that the
  content is full all the way down (`Full`, section 3.1); or from a register
  read at a `Plain` type (section 4.2). No cell of it is empty.

A value in hand is a name held in the program, a field in the program of one,
and the value a call that is no term gave. A call that is a term is in hand too
where its callee is a global name applied directly, a definition or an
`external`, that is a function that runs, not a `ghost` or a `tracked` function;
its result is declared held in the program, at `linear` or `free`; and each argument
for a binder held in the program is a value in hand or of an integer type.
An argument for a binder held at `ghost` is not looked at: what runs cannot read
it. A function that runs, given values, gives values, and a field in the
program of such a call is in hand as a field of a name is. So `length_field_counts_items =
counted_of(count = n);`, with `counted_of` an `extern` or a definition, names
a value in hand, and `length_field_counts_items.items[i]` reads a full cell. `id(cells)`, with
`cells: ghost Array(T, n)`, is no value in hand, and neither is a call of a local
function, of a function value or of a field of a key, a call stuck on a
variable, nor `absurd` or `cast`, whose results are declared of a class not
known (rule 6 of 1.3). A tuple or a constructor is in hand where each of
its fields in the program is a value in hand, of an integer type, or a
function: a record built of names in hand is in hand, whether a call wrote
it or computing the call did. A binding is its value, so a name
bound to a value in hand is in hand too. A key is held in the program though
it is closed (section 2.15): in each copy it is a value form, and it is in
hand. A name held at `ghost` is not, whatever
its type: a parameter of an erased function, a binding written `ghost`, the name
a pattern binds from a field that is erased or in an erased position. The
locals of a hole are the values of the site, each in hand where it was.

A type names a value in hand by its name, and the name stands for the list of
the contents of its cells, every one full. So a value in hand is `Filled`
(section 3.1) and its bytes are full (section 3.5), and a write of `xs` leaves
the content `.Initialized(xs)`, which `Full` holds of. A literal is the one value
that is written as values, so where a type names it, at a binding, a write,
any other call, and the start of a cell of static memory, it is the list of
its cells, every one full: `[a, b, c]` is `contents([a, b, c])` and `[e; n]`
is `[.Initialized(e); n]`, the one spelling an erased `[e; n]` has too. A top-level
constant (section 2.15) is a value in hand that is closed, so a type names it
by its name, and the checker keeps the name: it unfolds it to its value form,
named so, only where a step needs what the constant holds. With `table = [1,
2];` the type of a read of `table[1]` names `table`, and a step that needs the
cell computes `contents([1, 2])`. A key is a variable of the body, so a type
names it by its name too, and nothing unfolds it there. A local of type
`constant T` is a binding, and a type reads it as its value, named so (section
2.7). The rule reaches into a value
written out, at any depth: each field of a record or of a tuple, and each
element of a literal, is named so at its type. So `copy: Pair = .Pair(first
= 1, rest = [2, 3, 4]);` names `.Pair(1, contents([2, 3, 4]))`, and
`copy.rest[1]` reads a full cell, as `copy = pair;` does with `pair` a
constant of that value. A list of the contents of cells, and a name in
hand, stand as they are.

A value in hand given to a binder held at `ghost`, `cells: ghost Array(T, n)`, is a
list of contents there, as any erased array is. The function that takes it
knows nothing of its cells unless its signature states them, `contents(l)`
or `Filled(cells)`; the caller knows them full, and so decides `Filled` of
what it gives. A cell behind an address is no value in hand: the buffer of a
`ArrayList` is a cell whose content is `append(contents(items), [.Uninitialized; ...])`.

A read of a whole array is a read as any other: its equation is taken apart
where the value is bound (reading is knowing, above). So the value read is the
content read, by conversion: the list of the contents of the cells, which
`Full` says are full. A later goal that names the value names that list, and
no rule is special to arrays.

**The length of a content.** An erased value of `Array(T, n)` is a list of
contents whose length is known to be `n`, and it stands wherever a
`List(Content(T))` is expected. So a binder that stands for the content of an
array is written as an erased array, `cells: ghost Array(T, n)`, and never as a
bare `List(Content(T))`: `array_length` writes `a` so, and `fill` above writes
`old` so.

A list given where an erased `Array(T, n)` is expected owes that its length is
`n`: the content of an access to an array, and an argument for such a binder.
The checker decides it and keeps the proof with the list. There the array is
the list and a proof of `Equal(length(list), n)`, a pair that the program never
writes and that is erased with the list: it is the list wherever it is read.
A term of type `Array(T, n)`, and a list whose length is `n` by computation,
need no proof. The length of any other list is a goal of 3.1, whose steps
(section 3.1, "Contents") read it off the form of the list by the equations
of the prelude:

| The list | Its length |
|---|---|
| `.Nil`, `.Prepend(c, rest)` | `0`, and one more than the length of `rest` |
| `[e; k]` | `k` |
| `append(l, r)` | the sum of the two lengths |
| `take(k, c)` | `k`, or the length of `c` where `c` is shorter: `truncated_difference(length(c), truncated_difference(length(c), k))` |
| `drop(k, c)` | `truncated_difference(length(c), k)` |
| `update(c, i, v)` | the length of `c` |
| `contents(items)` | `length(items)` |
| a term of type `Array(T, m)` | `m` |

Each row is a lemma of the prelude, `length_of_append_is_sum_of_lengths`, `length_of_replicate_is_count`,
`length_of_take_is_minimum`, `length_of_drop_is_difference`, `update_keeps_length` and `contents_keep_length`, but the
last, which is `array_length`. A list of any other form is an atom: a variable of
type `List`, a call of another function. The equality of that length with `n`
then goes to 3.1, with the facts in scope, so a list that is an atom needs an
`Equal(length(v), n)` in scope. A length that is not decided is the error of 3.1,
with its counterexample (LUS3001).

Who checks it reads no length off a list. It checks the proof the list
carries as it checks any decided proof (section 3), and the pair then has the
type `Array(T, n)`. A list given with no proof is of length `n` only when the
two convert, or when 3.1 decides `Equal(length(list), n)` with the facts in scope.

In a type the facts in scope are the binders before it. `binary_search` of
section 4.7 takes `values: Pointer(Array(T, length(items)))`, so the content
`contents(items)` has the length that is asked. A `ArrayList` declares `length_ok` and
`capacity_ok` before `buffer_access`: the content of its block is
`append(contents(items), [.Uninitialized; truncated_difference(natural(capacity), natural(count))])`, which is
`natural(capacity)` cells long only by those two facts (section 4.7).

A read or a write at an index is one of three more functions of `memory.lus`,
`read_at`, `move_out_at` and `write_at`. Each is its function above at an
index, takes the access to the array, owes `inside`, and leaves `update` in
the content. `cells` is the content of the array, an erased array:

```
public external read_at: function (T: free Type, n: Natural, at: Pointer(Array(T, n)), cells: ghost Array(T, n),
                              part: Part, i: u64, inside: i < n,
                              full: Full(content_at(cells, i)), access: Access(at, cells, part = part))
    -> (got: T, same: .Initialized(got) == content_at(cells, i), access);

public external move_out_at: function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), cells: ghost Array(T, n),
                                  i: u64, inside: i < n,
                                  full: Full(content_at(cells, i)), access: Access(at, cells))
    -> (got: T, same: .Initialized(got) == content_at(cells, i),
        access: Access(at, update(cells, i, .Uninitialized)));

public external write_at: function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), cells: ghost Array(T, n),
                               i: u64, inside: i < n,
                               empty: content_at(cells, i) == .Uninitialized,
                               access: Access(at, cells), value: T)
    -> (access: Access(at, update(cells, i, value)));
```

The content at `i` is `content_at(cells, natural(i))`, brought to a constructor by
the steps of 3.1, which is how `full` is decided. `empty` of `write_at` says of
the cell at `i` what `write` asks of its access: nothing is in it, so nothing
is dropped. A write at an index over a content of class `free` is `forget_at`
then `write_at`, as a write over such a content is `forget` then `write`. The
content it leaves is `update(cells, natural(i), value)`: the two updates at `i`
are one, by `second_update_overwrites_first` of the prelude, and the access is cast along it.

```
.Some(value = (at = buffer)) = memory.allocate_array(count = 4, T = u64).made else {
    .None { ... }
};                                 // Access(buffer, [.Uninitialized; 4]) is in scope
mutable buffer[0] = 10;
mutable buffer[1] = 20;
total = buffer[0] + buffer[1];           // 30
x = buffer[2];                        // error: `buffer[2]` is uninit (LUS4005)
```

An address inside an array is named by two erased functions of `memory.lus`,
and made by two functions that run. Each is an addition, takes no token, and so
is a term. A cell is the range of one at it, at the type of its element
(`retype`, below). `element_fits_in_array_of_one(T)` proves `NaturalLessOrEqual(size(T), size(Array(T, 1)))` by
a hole of 3.1, in a lemma of its own: a hole is read at its site (section 3),
and a call of `at_cell` is unfolded at many sites:

```
public external at_offset: ghost function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), from: Natural, count: Natural = _)
    -> Pointer(Array(T, count));
public at_cell = ghost function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), i: Natural) -> Pointer(T) {
    retype(at = at_offset(at, i, count = 1), U = T, fits = element_fits_in_array_of_one(T))
};

public external index: function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), i: u64, inside: i < n)
    -> (cell: Pointer(T), same: Equal(cell, at_cell(at, i)));

public external slice: function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), from: u64, count: u64,
                            fits: from + count <= n)
    -> (piece: Pointer(Array(T, count)), same: Equal(piece, at_offset(at, from, count)));
```

`count` of `at_offset` is `count: Natural = _`, so it is implicit (section
2.3): a call writes it by name, `at_offset(at, from, count = k)`, or leaves it
to the expected type. Three laws of addresses are in `memory.lus`, each an
erased function whose result is an equation. `offset_of_offset` and
`offset_whole` are declared, and `cell_of_offset_range_is_shifted_cell` is proved from the first:

| | |
|---|---|
| `offset_of_offset` | `at_offset(at_offset(at, i, count = m), j, count = k)` is `at_offset(at, natural_sum(i, j), count = k)` |
| `cell_of_offset_range_is_shifted_cell` | `at_cell(at_offset(at, i, count = m), j)` is `at_cell(at, natural_sum(i, j))` |
| `offset_whole` | `at_offset(at, 0, count = n)` is `at`, with `at: Pointer(Array(T, n))` |

None of the three has a condition: the laws ask nothing of the numbers `i`,
`j`, `m` and `k`. What keeps an address inside its array is what `index` and
`slice` owe, and what a cut owes. `index` gives no address one past the end: a
cell of `T` there may end above `2^64`, and the address of a field of it would
be zero. The checker states the laws where it cuts an
access (section 4.6), and 3.2 reads them where it compares two addresses.

The number of a range is its array's and its offset. `address_offset` of
`memory.lus` says so, the arithmetic of offsets on numbers, as
`offset_of_offset` is on addresses:

```
public external address_offset: function (
    T: linear Type = _,
    n: Natural = _,
    at: Pointer(Array(T, n)),
    i: Natural,
    k: Natural,
    within: i + k <= n,
) -> address(at = at_offset(at, i, count = k)) == address(at) + i * size(T);
```

Only the number is said, since the two addresses are of two types. `within`
keeps the range inside the array, so the sum is below `2^64`. A program
calls it; the checker never states it. An allocator that carves cells from
one block reads the number of each cell off its place: its alignment, and
that two cells at two places are two addresses (section 4.7).

`x[i].pointer` is `index(at = x.pointer, i).cell` where it runs, and `at_cell(x.pointer,
natural(i))` in an erased position (above). An access to an array is cut at an
index into the accesses to two ranges, and the access to one cell of it is
taken as an access to a cell, at `at_cell(at, i)`. The pieces are mended into
the access they were cut from. The checker cuts and mends where a range or a
cell is asked (section 4.6): `swap(a = buffer[0].pointer, b = buffer[1].pointer)` takes two
cells of one array.

The content of a piece is spelled one way, whatever cuts made it. With `cells`
the content of the array:

| Piece | Its content |
|---|---|
| the front, the first `k` cells | `take(k, cells)` |
| the back, the cells from `k` on | `drop(k, cells)` |
| the range of `count` cells from `from` | `take(count, drop(from, cells))` |
| the cell at `i` | `content_at(cells, i)` |

What the pieces hold when they are mended is spelled one way too:

| Mended | The content of the array |
|---|---|
| the pieces as they were cut | `cells` |
| with the cell at `i` changed to `c` | `update(cells, i, c)` |
| and with the cell at `m` of the cells after `i` changed to `d` | `update(update(cells, i, c), natural_sum(.Successor(i), m), d)`, each such change outside the ones before it |
| with the range of `count` cells from `from` changed to `r` | `append(take(from, cells), append(r, drop(natural_sum(from, count), cells)))` |

The lemmas that say so are proved in the prelude, and the checker calls them
where it cuts and where it mends.

Each of them states an equation between two lists. The content of an array is
an erased array, so the access is cast along the equation between the two
arrays, and the family of the cast is over an `Array(T, n)`, never over a
list. `equal_contents_give_equal_arrays` of the prelude gives that equation from the one between the
lists. Each list is given for an erased array there, and owes its length:

```
public equal_contents_give_equal_arrays = function (T: Type = _, n: Natural = _, a: ghost Array(T, n) = _, b: ghost Array(T, n) = _,
                         same: Equal(a, b, T = List(Content(T)))) -> Equal(a, b) { .. };
```

**Layout.** `layout(T)` of the prelude is the layout section 5 gives `T`, as
a value of the data type `Layout`:

```
public Scalar = ghost type { public Number(signed: Bool), public Byte, public Address, public Code };
public Layout = ghost type {
    public Scalar(kind: Scalar, size: Natural, align: Natural),
    public Array(element: Self, count: Natural),
    public Unaligned(inner: Self),
    public Record(fields: Self, size: Natural, align: Natural),
    public Field(offset: Natural, layout: Self, rest: Self),
    public Erased(rest: Self),
    public End,
    public Tagged(constructors: Self, tag: Natural, start: Natural, size: Natural, align: Natural),
    public Untagged(constructors: Self, size: Natural, align: Natural),
    public Choice(record: Self, rest: Self),
    public Last(record: Self),
    public Niche(constructors: Self, held: Natural, at: Natural, width: Natural, low: Natural, size: Natural, align: Natural),
};
public external layout: function (T: Type) -> Layout;
```

The fields of a record are a chain to `.End`, in the order they are
declared: `.Field(offset, layout, rest)` for a field with bytes, `.Erased(rest)`
for one held at `ghost` or `tracked`. The records of the constructors of a type
of several are a chain too, `.Choice(record, rest)` to `.Last(record)`, in
the order they are declared. A link of a chain has no size of its own.
`.Tagged(constructors, tag, start, size, align)` is a type of the tag shape (section
5): its tag is `tag` bytes at offset 0, and each record starts at `start`.
`.Niche(constructors, held, at, width, low, size, align)` is a type of the niche
shape: each record is at offset 0, the constructor at `held` is its record,
and the `j`-th other is the number `low + j`, below `2^(8 width)`, in the
`width` bytes at `at`, where it takes no byte else.

`layout` is declared with no body, and it is the one place where a type
becomes data: no Luminus function reads the formers of a type (rule 3 of
1.3). The checker computes it, in conversion, one former at a time:

| `T` | `layout(T)` |
|---|---|
| `MachineInteger(sign, width)`, of a closed sign and width | `.Scalar(.Number(signed), w, w)`, `w` the bytes of the width and `signed` whether the sign is `.Signed` |
| `Byte` | `.Scalar(.Byte, 1, 1)` |
| `Pointer(T)`, `Thread(R)`, whatever their argument | `.Scalar(.Address, 8, 8)` |
| a function type that runs | `.Scalar(.Code, 8, 8)` |
| `Array(T, n)`, whatever `T` and `n` | `.Array(layout(T), n)` |
| `Unaligned(T)`, whatever `T` | `.Unaligned(layout(T))` |
| a type of class `ghost` or `tracked`, `Type` | `.Record(.Erased(.End), 0, 1)`: no byte, and a field no byte holds |
| a type of no constructor | `.Record(.End, 0, 1)`: no byte |
| a tuple type, or a `type` of one constructor | `.Record` of its fields, each at its offset with its layout, with the size and the alignment of section 5 |
| a `type` of several constructors whose tag, fields and built constructors are decided whatever the variables (below) | `.Tagged`, `.Niche` or `.Untagged` of the records of its constructors, or the `.Record` of the one that is built (section 5) |

Conversion knows no local, so a record is laid out where the layout of each
of its fields is known whatever the variables it names: `ArrayList(T)` of
`array_list.lus`, whose fields are two integers, an address and erased fields, is
laid out for every `T`. A field whose layout reads a variable, as a field of
type `T` does, leaves the record stuck. A type names a variable in an
argument, in a parameter of a `type`, in an element or a length, or in the
type of a field of a tuple type.

A type of several constructors asks three questions of its parameters, and
it is laid out where each has the same answer whatever the variables they
name:

- whether it needs a tag (section 3.3). The result types of each pair of
  its constructors are unified as 3.3 asks, with the fields of both as the
  only unknowns: a variable of the parameters stands as it is. A pair is
  decided where the unification clashes, where it ends with no equation
  left open, and where the equation it stops at, with what it solved put
  in, names no variable but the fields. An equation that names a variable
  of the parameters and that no rule decides, as `n` against `0`, leaves the
  pair waiting: a value of the variable may decide it either way. The type
  needs a tag where one pair is decided to unify, whatever the pairs that
  wait, and needs none where every pair is decided to clash. Where no pair
  unifies and one waits, the type is stuck;
- the layout of every field of every constructor, as for a record;
- which constructor it is laid out as alone, if one (section 5). A
  constructor is not built where one of its fields is of a `type` of no
  constructor, whatever its other fields. It is built where the type of
  each of its fields, held at `ghost` or not, has a former at its head, a
  `type`, a declared type, an array, a function type, a tuple type or a
  sort, whose constructors no variable changes, or names no variable but the
  fields before it. A frame mark type is not among them. A field whose type
  is a type variable, an application of one, or a call stuck on a variable
  leaves the constructor waiting: a value of the variable may be a type of
  no constructor. Where two constructors are built, none is alone, whatever
  the constructors that wait. Where fewer are built and one waits, the type
  is stuck.

In the first and the third question a value names a variable in every part
of it, the indices of a `type` among them: a value of the variable may make
two indices equal, and the unification go on past them. A function, a
function type and a tuple type name what they were made under.

Each question is answered for the whole type. A pair or a constructor
whose answer waits on a variable leaves the type stuck only where the
answer of the type waits on it: `type (n: Natural, k: Natural) { A(x: u64):
Self(n, n), B(y: u64): Self(n, n), C(z: u64): Self(n, 0) }` needs a tag
whatever `n` is, since `A` and `B` unify, and `type (T: Type) { A(x: ghost
T, never: Empty), B(n: u64) }` is `B` alone whatever `T` is.

`Option(Pointer(T))` is one word for every `T`, and `Result(Pointer(T), E)` of an
`E` that is laid out is laid out for every `T`: the result types of their
constructors are the same, and each field is known.
`type (n: Natural, k: Natural) { A(x: u64): Self(n, n), B(y: u64): Self(n, 0) }`
is stuck where `n` is a variable: at `n = 0` it has a tag, and at `n = 1`
none. So is `type (T: Type) { A(x: ghost T), B(n: u64) }`: at a `T` of no
constructor it is `B` alone, and elsewhere it has a tag. Where the parameters name no
variable each answer is decided, and the type is laid out. A field in the
program whose layout a variable gives, as `value: T` of a `type` over `T:
Type`, leaves its type stuck as it leaves a record. An
index is erased and no layout reads it, so `layout(Pick(n))` of a `Pick`
whose index leaves one constructor computes whatever `n` is. `layout` is
stuck everywhere else: at a type variable, at an integer whose sign or width
is not closed, at a field whose layout is stuck, at `Text`, at a declared
`free Type` or `linear Type` the table does not hold, and at a type asked inside its
own layout, which holds itself (section 5).

**A value seen through its layout.** `rep(value)` of the prelude is `value`
seen through the layout of its type, a value of `Rep(layout(T))`:

```
public Rep = function (layout: Layout) -> Type { .. };
public external rep: ghost function (T: Type = _, value: T) -> Rep(layout(T));
public rep_cells = function (T: Type = _, cells: List(Content(T))) -> List(Content(Rep(layout(T)))) { .. };
```

`Rep` of an array is the list of the contents of its cells, of a record the
chain of its fields with bytes, `(head, tail)` to `Unit`, and of a type of
several constructors which one it is: `.Error` past each record before it,
then `.Ok` of its record, but at the last, whose record stands alone, at
the tag shape and the niche shape alike. A scalar holds no
cell, and is seen as its bytes: its `Rep` is `ScalarRep(kind)` of the
prelude, which is `List(Byte)`, but at an address. An address is seen as
`(number: Natural, reach: Natural, word: List(Byte))`: its number, the size of a cell
of what it points to, and its eight bytes. `Byte` is declared in the prelude
for it. `rep` is declared with no body, and is the
value half of `layout`: no Luminus function takes a value of any `T` apart.
The checker computes it where `layout(T)` computes: at an array as
`rep_cells` of its cells, at an `Unaligned` on `pack(x)` as `rep(x)`, at an
integer `x` as `bytes.machine_integer_bytes(x)`, at a `Byte` `b` as `[b]`, at an
address `at: Pointer(U)` as `bytes.address_rep(at)`, whose word is
`[bytes.piece(at, 0), .., bytes.piece(at, 7)]`, at a
record whatever the value is, each field read by projection, and at a type
of several constructors where the value is a constructor and the type is not
laid out as one constructor alone (section 5). It is stuck everywhere else: at a `Thread`, at a function, and where `bytes.lus` is not
loaded, at an integer and an address.

No function goes back from a view. A value is read from bytes by a proof
of `Valid`, which holds it, and the layout says how its bytes read as it
(section 3.5).

**Size and alignment.** `size(T)` and `align(T)` of `memory.lus` are the
size of `T` in bytes, padding included, and its alignment, definitions over
the layout:

```
public size = function (T: Type) -> Natural { size_of(layout(T)) };
public align = function (T: Type) -> Natural { align_of(layout(T)) };
```

`size_of` and `align_of` of the prelude read the numbers of a layout: of an
`.Array(element, count)` `natural_product(count, size_of(element))` and the alignment of
the element, of an `.Unaligned(inner)` the size of `inner` and `1`, and of
every other the numbers it holds. So each
computes to a number where the layout does, in conversion as in arithmetic:
`size(u64)` is `8`, as `natural_sum(4, 4)` is, and `size(Pointer(T))` is `8` whatever `T`
is. `Array(Byte, size(u64))`, `Array(Byte, 8)` and `Array(Byte,
size(Halves))`, with `Halves` a record of two `u32`, are one type, and no
cast goes between them. Where the layout of `T` is stuck the call is stuck:
it is no number to conversion, and an atom to 3.1. A substitution that
closes `T` lets it compute. `NaturalLess(0, size(T))` says that a cell of `T` has a
size. `size(Array(T, n))` is above zero exactly when `n` and `size(T)` are,
and 3.1 knows it for a `T` and an `n` that are not closed.

The checker computes a layout from the rules of section 5, and the backend
lays out every type by its own code. Where it compiles a type whose
`layout` computes, it compares the two, and refuses to build on a
difference (section 5).

**Floats.** `f32` and `f64` are the binary32 and the binary64 formats of
IEEE-754, C's `float` and `double` where they cross to C (section 5). The
two are one declared former of `floats.lus`, of class `free`, in the
backend's table, which a program reaches by a path, `std.floats`:

```
public Precision = ghost type { public Single, public Double };
public external Float: function (precision: Precision) -> free Type;
public f32 = Float(.Single);
public f64 = Float(.Double);
```

A float is its bits. `bits_of(x)` is the number they spell, a `Natural` below
`power_of_two` of the width, and exists only in erased positions, as `natural(x)` does.
Every operation states its result over the bits of its operands, with
functions of `Natural` and of `Integer`; the arithmetic reads a finite float as the
rational it is, and rounds a rational to bits (below). A float literal,
`1.0`, is the float `from_bits` gives of the integer literal of its bits,
`from_bits(bits = 4607182418800017408, precision = .Double).x`, and it is a
value form (sections 2.11, 2.15).

The bits are three fields, from the top: the sign, one bit; the exponent,
`exponent_bits` of them, 8 or 11; the fraction, `fraction_bits` of them, 23
or 52. Over the bits `b`, `floats.lus` writes `sign_place(p)`, `power_of_two` of the
width less one; `sign_bit(p, b)`, the sign, 0 or 1; `unsigned_bits(p, b)`,
the bits below it; `exponent_field(p, b)` and `fraction_field(p, b)`; and
`class_of(p, b)`, one of `.Nan`, `.Infinite`, `.Zero`, `.Subnormal` and
`.Normal`: an exponent of all ones is an infinity with a fraction of zero and
a NaN with any other, and an exponent of zero is a zero with a fraction of
zero and a subnormal number with any other.

Every operation is an extern of `floats.lus`, each one instruction (section
5), declared once for the two types: the precision is a key, found from the
type of a float operand. Below, `p` is the precision and `b(x)` is
`bits_of(x)`:

| Extern | What it gives |
|---|---|
| `to_bits(x)` | `(bits, same)`, an integer of the width with `Equal(natural(bits), b(x))` |
| `from_bits(bits)` | `(x, same)`, a float with `Equal(b(x), natural(bits))` |
| `equal_bits_give_equal_naturals(a, b, same)` | given `Equal(b(a), b(b))`, `Equal(a, b)`. With the two above, `to_bits` and `from_bits` each undo the other |
| `negation(x)` | `Equal(b(result), natural_total_remainder(natural_sum(b(x), sign_place(p)), power_of_two(bits(width_of(p)))))`: the sign bit flipped |
| `absolute(x)` | `Equal(b(result), unsigned_bits(p, b(x)))`: the sign bit cleared |
| `copy_sign(x, y)` | `Equal(b(result), natural_sum(unsigned_bits(p, b(x)), natural_product(sign_bit(p, b(y)), sign_place(p))))` |
| `is_negative(x)` | `Decision(Equal(sign_bit(p, b(x)), 1))` |
| `is_nan(x)`, `is_infinite(x)`, `is_zero(x)`, `is_subnormal(x)` | `Decision(Equal(class_of(p, b(x)), .Nan))`, and so of `.Infinite`, `.Zero` and `.Subnormal` |
| `decide_before(a, b)`, `decide_before_or_same(a, b)`, `decide_same(a, b)`, `decide_not_same(a, b)` | `Decision(Before(a, b))`, `Decision(BeforeOrSame(a, b))`, `Decision(Same(a, b))`, `Decision(Not(Same(a, b)))` |
| `to_integer(x)` | `(n, same)`, an integer of the type the call names, with `Equal(integer(n), saturated(sign, width, p, b(x)))` |
| `from_integer(n)` | `(x, same)`, a float of the precision the call names, with `Equal(b(x), rounded(p, integer(n)))` |
| `to_precision(x)` | `(result, same)`, a float of the precision the call names, `q`, with `Gives(q, converted_outcome(p, q, b(x)), b(result))` (below) |

Each of the three on the sign changes the sign bit and no other, of a NaN
too. A comparison reads `order_key(p, b)`: `sign_place(p)` and the bits below
the sign where the sign is clear, and `sign_place(p)` less them where it is
set, so -0.0 and +0.0 have one key. `Before(a, b)` is that neither is a NaN,
`ordered`, and `NaturalLess` of the two keys, `less`; `BeforeOrSame` has `NaturalLessOrEqual`, and `Same`
has `Equal`. Each comparison with a NaN is `.No`, but `not_equal`, which is
`.Yes`. `saturated` is zero of a NaN,
the nearest end of the range of the type of an infinity and of a value past
it, and the value rounded towards zero of any other. `rounded` is the bits of
the float nearest the integer, a tie to the one whose last digit is even:
every integer type converts with no overflow. `to_integer` takes the sign and
the width of the integer it gives as keys after the precision, and
`from_integer` the precision after the sign and the width of `n`.
`to_precision` takes the precision of `x` and then the one it gives, `q`, as
keys, and goes from any precision to any, as `convert` does between integer
types. It owes nothing. `converted_outcome(p, q, b)` is `.Nan` of a NaN, the
infinity of its sign at `q` of an infinity, and `nearest(q, sign, value_top(p,
b), value_bottom(p, b))` of any other: the nearest float, a tie to the even
one, and a zero to the zero of its sign. Every `f32` is an `f64`, so to a
wider precision nothing rounds; to a narrower one a value rounds, to an
infinity past the largest finite float and to a zero below the least. On
literals each test and each comparison computes, to `.Yes` or `.No` with its
proof (section 2.15).

**The value of a float.** A finite float, `Finite(p, b)`, an exponent below
all ones, is the rational `m * 2^e`: its significand with its sign, over or
times the power of two that places its point. `value_top(p, b)` is that
numerator, an `Integer`, and `value_bottom(p, b)` that denominator, a power of
two; `value(p, b)` is the `Rational` of the two. `value` forgets the sign of a
zero, so what a statement says of -0.0 it says over the bits. Of an infinity
and of a NaN `value` is a number of no meaning: a statement about one owes
`Finite`.

**The rounding.** `round(p, mode, x)` is the bits of the float the rational
`x` rounds to, with `mode` a `Mode`: `.Nearest`, a tie to the one whose last
digit is even, `.Down`, `.Up` or `.TowardZero`. `round_fraction(p, mode, n,
d)` is the same of `n / d`, with `n` an `Integer` and `d` above zero, and `round`
is it of the numerator and the denominator of `x`. Zero is +0.0, and the
sign of any other result is that of `x`. `binary_logarithm(n, d)` places the
highest digit of `n / d`, `field_of` gives the exponent field, at least 1,
so that a number below the normal ones keeps the digits of the lowest
subnormal one, and `round_magnitude` keeps `fraction_bits + 1` digits from
there, the rest deciding the last as the mode says (`round_increment`). A
rounding up that carries makes the exponent one more by the sum, and a
result past the largest finite float is an infinity, or the largest finite
float where the mode rounds towards zero (`overflow`). Each of them computes:
on literals the checker and the kernel evaluate it, as they do the functions
of `Natural`.

**Arithmetic.** Each operation is one instruction or intrinsic of LLVM, owes
nothing, and gives `(result, same)` with `same: Gives(p, outcome,
b(result))`. An `Outcome` is `.Bits(n)`, and `Gives` is then `Equal(b(result),
n)`, or `.Nan`, and `Gives` is then `Equal(class_of(p, b(result)), .Nan)`: any
NaN.

| Extern | Its outcome |
|---|---|
| `sum(a, b)` | `sum_outcome(p, b(a), b(b))` |
| `difference(a, b)` | `difference_outcome(p, b(a), b(b))`, the sum with the sign bit of `b` flipped |
| `product(a, b)` | `product_outcome(p, b(a), b(b))` |
| `quotient(a, b)` | `quotient_outcome(p, b(a), b(b))` |
| `square_root(x)` | `root_outcome(p, b(x))` |
| `fused_multiply_add(a, b, c)` | `fused_outcome(p, b(a), b(b), b(c))`, `a * b + c` rounded once |

Each outcome is IEEE-754's in its default environment. Of finite operands
the exact result is a fraction of their numerators and denominators, and
`nearest(p, sign, n, d)` rounds it to the nearest, or gives the zero of the
sign bit `sign` where it is zero: of a sum the sign of two -0.0, and +0.0 of
any other exact zero; of a product and a quotient the xor of the two signs;
of a fused multiply-add -0.0 where the product and `c` are both -0.0. A NaN
operand gives a NaN, and so do an infinity less an infinity, zero times an
infinity, zero by zero, an infinity by an infinity, and the root of a number
below zero. An infinity otherwise gives an infinity, of the xor of the signs
in a product or a quotient; a number by zero is an infinity, and a number by
an infinity a zero. The root of a zero is that zero, of +infinity itself,
and of a finite float above zero `root_bits(p, b)`: its significand shifted
to an integer `X` of `2 * fraction_bits + 1` or `+ 2` digits, `integer_square_root` of
it, and one more where `X` less its square is past the root. A root of an
integer is never a half, so it has no tie. Which NaN a NaN outcome is, its
sign and its payload, is not said: the targets differ in it.

On literals whose outcome is `.Bits(n)`, each operation computes, and gives
the literal of `n` with its equation (section 2.15). One whose outcome is
`.Nan` stays as it is written: no literal stands for a NaN whose bits the
target chooses, so a `constant` of it is stuck (LUS2029), and a program that
wants a NaN writes its bits, `from_bits`.

**The error of a rounding.** `rounding.lus`, which a program reaches by a
path, `std.rounding`, proves in the language what IEEE-754 says of a result,
so that a program states it of a float it computed. Each is a lemma, proved
from the definitions of `floats.lus` and `rationals.lus`, with no `external`.
Below, `p` is the precision, `point_of(p)` is `bias + fraction_bits`, the
exponent field where the last digit of a significand weighs 1, `u` is
`unit_roundoff(p)`, `2^-(fraction_bits + 1)`, `half_least(p)` is
`2^-point_of(p)`, half the least subnormal number, `least_normal(p)` is
`2^(1 - bias)`, and `v(b)` is `value(p, b)`:

| Lemma | What it proves |
|---|---|
| `rounding_error_is_bounded(p, x, finite)` | where `round(p, .Nearest, x)` is finite, `|v(round(p, .Nearest, x)) - x| <= |x| u + half_least(p)` |
| `normal_rounding_error_is_relative(p, x, finite, normal)` | the same, `<= |x| u`, where `|x|` is at least `least_normal(p)` |
| `representable_rational_rounds_to_itself(p, mode, m, rep, digits, one, range)` | a rational `x` with `|x| = m 2^(e - point_of(p))`, `m` below `2^(fraction_bits + 1)`, `e` at least 1 and `m 2^e` below `2^(exponent_top + fraction_bits)`: `round(p, mode, x)` is finite, of value `x`, in every mode |
| `float_value_rounds_to_itself(p, mode, x, finite, not_negative_zero)` | a finite float other than -0.0 is `round(p, mode, v(b(x)))`, in every mode |
| `small_integer_rounds_to_itself(p, mode, n, small)` | an `Integer` below `2^(fraction_bits + 1)` in magnitude rounds to itself, finite |
| `rounded_fraction_is_rounded_rational(p, mode, n, d, positive)` | `round_fraction(p, mode, n, d)` is `round(p, mode, rational_fraction(n, d))`: it reads only the ratio of `n` and `d` |
| `sum_is_exact_sum_rounded_once`, `difference_is_exact_difference_rounded_once`, `product_is_exact_product_rounded_once`, `quotient_is_exact_quotient_rounded_once`, `fused_multiply_add_rounds_once` | of finite operands, `v` of the result is `v` of the exact result rounded once to the nearest: of `fused_multiply_add`, of `x y + z` |
| `sum_error_is_bounded`, `difference_error_is_bounded`, `product_error_is_bounded`, `quotient_error_is_bounded`, `fused_multiply_add_error_is_bounded` | where the result is finite, its error is that of `rounding_error_is_bounded` |
| `normal_sum_error_is_relative`, `normal_difference_error_is_relative`, `normal_product_error_is_relative`, `normal_quotient_error_is_relative`, `normal_fused_multiply_add_error_is_relative` | its error is that of `normal_rounding_error_is_relative` |
| `sum_error_is_always_relative`, `difference_error_is_always_relative` | of a sum and a difference, in every range, `<= |x| u` alone: below the least normal number a sum is exact |
| `small_integer_sum_is_exact`, `small_integer_difference_is_exact`, `small_integer_product_is_exact`, `small_integer_fused_multiply_add_is_exact` | of floats whose values are the integers `i`, `j` (and `k`), a result below `2^(fraction_bits + 1)` in magnitude is exact and finite |
| `sterbenz_difference_is_exact` | of finite floats with `y / 2 <= x <= 2 y`, the difference is exact and finite |
| `square_root_midpoint`, `root_midpoint` | of a finite float `x` above zero, the result `r` of `square_root` is finite and the exact root of `v(x)` lies strictly between the two midpoints around it: `(v(r) - h(r - 1))^2 < v(x) < (v(r) + h(r))^2`, with `half_unit_in_last_place(p, b)` = `h(b)` half the weight of the last digit of `b`. So `r` is the float nearest the root, and there is no tie |

Each lemma on an operation takes the operands and the result as floats,
with the `same` the operation gave and `Finite` of each operand; a quotient
owes that the class of its divisor is not `.Zero`. A result past the largest
finite float is no finite float, so a lemma of its error owes `Finite` of it,
and a program has that by `is_infinite` or by a bound of its own. The lemmas
on which they stand are in the file too: the length of a number
(`length_of_bounds_number`), the highest digit of a fraction and that it reads only
the ratio (`binary_logarithm_bounds_ratio`, `ratio_bounds_give_binary_logarithm`, `binary_logarithm_reads_only_ratio`), the
bounds of the digits `round_magnitude` keeps (`scaled_ratio_fits_in_digits`, `scaled_ratio_above_field_one_has_all_digits`),
the value of the bits it gives (`rounded_magnitude_value_is_kept_digits_scaled`), and that one ratio is
one rounding (`rounded_magnitude_reads_only_ratio`, `rounded_fraction_reads_only_ratio`).

**Vectors.** A vector is a fixed count of lanes, each a machine integer of one
sign and one width, acted on all at once. The vector types are one declared
former of `simd.lus`, of class `free`, in the backend's table, which a program
reaches by a path, `std.simd`:

```
public Lanes = ghost type { public X2, public X4, public X8, public X16, public X32, public X64 };
public external Vector: function (sign: Sign, width: Width, lanes: Lanes) -> free Type;
public u32x4 = Vector(.Unsigned, .Bits32, .X4);
```

`count(lanes)` is 2, 4, 8, 16, 32 or 64. `simd.lus` names the sixteen types of
128 and of 256 bits, `u8x16` to `i64x2` and `u8x32` to `i64x4`; every other
`Vector` is written whole. A vector is `count(lanes)` integers with no space
between them, lane 0 at the lowest address, aligned to the lesser of its
size and 16 bytes (section 5).

The checker reads a vector through its lanes. `lane(v, i)` is the number the
bits of lane `i` spell, `pattern` of the integer in it: a `Natural` below `power_of_two` of
the width, by `lane_bound`, and 0 past the last lane. It exists only in erased
positions, as `natural(x)` does. Two vectors of the same lanes below the count are
one vector, by `vector_injective`. `vector_bits(v, count(lanes))` is the lanes as one
number, lane `i` times `power_of_two(natural_product(bits(width), i))`, and its digits are the
bytes of the vector (section 2.10). A vector is made by `splat`, `insert` and
`shuffle`, by a vector literal, or read from a cell or from the cells of an
array.

**A vector literal.** Where a `Vector(sign, width, lanes)` is expected, a list
literal builds a vector, one item per lane:

```
v: u32x4 = [10, 20, 30, 40];
```

It has exactly `count(lanes)` items, each a value of the lane type,
`MachineInteger(sign, width)`, and its lane `i` is its item `i`. It is the vector
that `splat` of item 0 builds, then `insert` of item `i` at lane `i` for each
`i` from 1 up, in order: here `insert(v = insert(v = insert(v = splat(x =
10).v, i = 1, x = 20).result, i = 2, x = 30).result, i = 3, x = 40).result`,
each `inside` decided. Where an item is not closed it runs as those calls
run, and its items are values in the program, computed in order. Where every
item is an integer literal it is a value form, a vector constant, and where
every item is closed the checker computes it to one (section 2.15). The sign, the width and the count
are those of the expected type, and each is closed there. A literal of
another number of items is a type mismatch that names both counts (LUS2001),
and so is `[e; n]`, which builds no vector: `splat(x = e)` gives every lane
`e`. An item that is no value of the lane type is the mismatch of that item.
A vector literal only builds a vector: no operator takes one (section 2.12).

`lane` computes on what `splat` and `insert` give, at a closed index below
the count, by their statements: `lane(splat(x).v, i)` is `pattern(x)`, and
`lane(insert(v, k, x, inside).result, i)` is `pattern(x)` where `i` is
`natural(k)` and `lane(v, i)` where it is not, with `natural(k)` closed. At an index
that is not closed, at the count or past it, `lane` is stuck, as neither
statement speaks of it. So the lanes of a vector literal compute: with `v`
above, `lane(v, 2)` is `30`, and `Equal(lane(v, 2), 30)` holds by `.Reflexivity`.

Every operation is an extern of `simd.lus`, each one instruction or intrinsic
(section 5), declared once for every vector type: the sign, the width and the
count are keys, found from the type of a vector operand. Each states its result
lane by lane, as a function of the form `function (i: Natural, below: NaturalLess(i,
count(lanes))) -> P(i)`. Its `P(i)` is the statement of the scalar operation
of `machine.lus` on lane `i`, over the same functions of `Natural` and `Integer`, so a
proof of a vector rests on one statement whatever the count. Below, `l(v)` is
`lane(v, i)`, `w` is `bits(width)`, and `val(p)` is `value_of(sign, width, p)`,
the value of the bits `p` at the sign: `p` on an unsigned type and `p` less
`power_of_two(w)` on a signed one where the top bit is set:

| Extern | What lane `i` of the result is |
|---|---|
| `splat(x)` | `pattern(x)`, in every lane |
| `extract(v, i, inside)` | the integer `x` with `Equal(pattern(x), lane(v, natural(i)))`, given `NaturalLess(natural(i), count(lanes))` |
| `insert(v, i, x, inside)` | `pattern(x)` at `natural(i)`, `l(v)` at every other lane |
| `shuffle(a, b, indices, inside)` | `shuffled(a, b, content_at(indices, i))`: lane `p` of `a` where the index `p` at `i` is below the count, and lane `p` less the count of `b` where it is not |
| `wrapping_sum`, `wrapping_difference`, `wrapping_product` | `natural_total_remainder(natural_sum(l(a), l(b)), power_of_two(w))`, and so of the difference and the product, as the scalar forms |
| `machine_integer_minimum`, `machine_integer_maximum` | `val` of it is `integer_minimum(val(l(a)), val(l(b)))`, or `integer_maximum` |
| `and`, `or`, `xor` | `bitwise(.And, w, l(a), l(b))`, and so of `.Or` and `.Xor` |
| `not(a)` | `truncated_difference(truncated_difference(power_of_two(w), 1), l(a))` |
| `shift_left(a, b, shifts)`, `shift_right(a, b, shifts)` | `natural_total_remainder(natural_product(l(a), power_of_two(l(b))), power_of_two(w))`; `val` of it is `floored_quotient(val(l(a)), power_of_two(l(b)))`. Each owes `NaturalLess(l(b), w)` of every lane |
| `rotate_left`, `rotate_right` | `rotation(w, natural_total_remainder(l(b), w), l(a))`, and of `truncated_difference(w, natural_total_remainder(l(b), w))` |
| `count_ones`, `count_leading_zeros`, `count_trailing_zeros` | `ones(w, l(a))`, `leading_zeros(w, l(a))`, `trailing_zeros(w, l(a))` |
| `swap_bytes`, `reverse_bits` | `reverse_digits(8, natural_total_quotient(w, 8), l(a))`, `reverse_digits(1, w, l(a))` |
| `less(a, b)`, `equal(a, b)` | `mask_lane(width, integer_before(val(l(a)), val(l(b))))`, `mask_lane(width, natural_same(l(a), l(b)))` |
| `select(mask, a, b)` | `pick(top_set(width, l(mask)), l(a), l(b))` |

A comparison gives a mask: a vector of the type of its operands, each lane all
ones where the comparison holds and zero where it does not. `select` reads the
top bit of each lane of its mask, which may have the other sign. A reduction
gives one integer of the lanes, folded from lane 0:

| Extern | What it gives |
|---|---|
| `reduce_sum(v)` | `(sum, same)` with `Equal(pattern(sum), natural_total_remainder(sum_lanes(v, count(lanes)), power_of_two(w)))` |
| `reduce_and(v)`, `reduce_or(v)`, `reduce_xor(v)` | `Equal(pattern(result), bits_lanes(.And, v, count(lanes)))`, and so of `.Or` and `.Xor` |
| `reduce_minimum(v)`, `reduce_maximum(v)` | `Equal(integer(least), least_lanes(v, count(lanes)))`, and `greatest_lanes` |

The indices of `shuffle` are a key, `indices: constant Array(u32, count(out))`:
the checker knows each, and the backend makes the mask of the instruction of
them (section 2.15). Lane `i` of the result is the lane that index `i` names
in `a` and then `b`, numbered from lane 0 of `a` to the last lane of `b`.
`inside` is `Equal(indices_below(indices, natural_sum(count(lanes), count(lanes))),
.Yes)`, which computes on the closed array of the key, so `.Reflexivity` or a hole
proves it. `out` is a key too: the count of the result, as many lanes as
indices, and the count of `a` and `b` where the call does not name it. An
empty cell names no lane, and `shuffled` of it is 0, which no key has.

A vector in a cell, a `Pointer(Vector(sign, width, lanes))`, is read and written
as any value of class `free` (section 4.6): one load or one store, at the
alignment of the vector, which the type of the address says. A vector is read
from the cells of an array of integers of its sign and width, and written into
them, at an index `i`: lane `j` is cell `i + j`. Each is one load or one store
of the vector type at the address of cell `i`. `cell_bits(cell)` is `pattern`
of the integer a cell holds, and 0 of an empty cell. With `cells` the content
of the array, `n` its count and `c` the count of lanes:

| Extern | What it owes and gives |
|---|---|
| `load_lanes(at, i)` | owes `NaturalLessOrEqual(natural_sum(natural(i), c), n)` and that the cells read are filled, `Filled(take(c, drop(natural(i), cells)))` at `Array(MachineInteger(sign, width), c)`; takes any part of the access and gives it back; lane `j` of `v` is `cell_bits(content_at(cells, natural_sum(natural(i), j)))` |
| `store_lanes(at, i, v)` | owes `NaturalLessOrEqual(natural_sum(natural(i), c), n)`; takes the whole access and gives `Access(at, append(take(natural(i), cells), append(written, drop(natural_sum(natural(i), c), cells))))`, with `written` the `c` cells written, erased: `Filled(written)`, and `cell_bits(content_at(written, j))` is lane `j` of `v` |
| `load_lanes_aligned`, `store_lanes_aligned` | the same, and they owe `Equal(natural_total_remainder(natural(i), c), 0)` and `Aligned(Vector(sign, width, lanes), at)` |

The aligned forms read and write at the alignment of the vector, which is
then that of the address of cell `i`: the array is aligned for the vector,
and the offset is a multiple of its size. The others read and write at
alignment 1. `Filled` of the cells a load reads is a goal of 3.1, and the
hole reads the content as it is written: after a store, the cells before
and after `i` as they were, and `written` by its fact. So a vector stored
and loaded at the same index is the vector stored, by `vector_injective`, and a
load of cells a store overlaps owes nothing more. The cells a store writes
held integers, of class `free`, so nothing is dropped and no cell owes to be
empty.

There is no division of lanes, no shuffle by an index that runs, and no
read of lanes at addresses that the program computes one by one. A vector
never crosses to C (section 5).

**Parts.** `Part` is the positive rationals, a type of class `ghost` of
`memory.lus` that is data: the continued fraction of the rational, so that each
rational has one spelling and two equal parts are one value.

```
public Above = ghost type { Last(n: Natural), More(n: Natural, rest: Self) };
public Part = ghost type { Whole(n: Natural), Fraction(whole: Natural, rest: Above) };
```

`.Whole(n)` is `n + 1`, and `.Fraction(w, rest)` is `w + 1/rest`. An `Above` is a
rational above 1: `.Last(n)` is `n + 2`, and `.More(n, rest)` is `n + 1 +
1/rest`. Every value of these types is a handles_are_positive rational, and no two values
are the same rational. The constructors are not exported.

Where a `Part` is expected, `1` and `m/n` with two numbers that are not zero
are its literals, and the checker writes each as its spelling: `1/2` is
`.Fraction(0, .Last(0))`, and `2/4` is the same value. `m/n` there is one literal
and no operator, so it stands in a type: `Access(at, value, part = 1/2)`. Its
functions and its orders are definitions of `memory.lus`, over the numerator
`part_top(p)` and the denominator `part_bottom(p)` in lowest terms, with
`part_fraction(top, bottom)` the part of a fraction:

| | |
|---|---|
| `part_sum(p, q)` | the sum of two parts |
| `part_half(p)` | the half of a part |
| `part_product(outer, inner)` | their product: the part `inner` of a token held inside a content whose access has part `outer` |
| `PartLessOrEqual(p, q)`, `PartLess(p, q)` | the orders, of class `ghost`, by cross products |

So two parts written alike compute to one value: `part_sum(1/2, 1/2)` is `1` by
conversion. An equation and an order between parts are decided by 3.1. The part of an
access says what it gives: any part reads, and part 1 writes, moves out and
ends the cell. What a request takes of the parts in scope, how parts are split
and joined, and what the checker knows of the parts it holds are in section
4.6.

**Rationals.** `Rational` is the rationals of either sign, a type of class `ghost` of
`rationals.lus`, which a program reaches by a path, `std.rationals`. It is
data, as `Part` is: zero, or a part with a sign.

```
public Rational = ghost type { public Zero, public Positive(part: Part), public Negative(part: Part) };
```

So each rational has one spelling, and two equal rationals are one value:
`Equal(x, y)` between two rationals is an equation of terms, with no relation of
equivalence beside it. `Natural`, `Integer` and `Rational` are a tower: `.NonNegative(n)` is the
integer of a natural number, and `rational_of_integer(n)` the rational of an integer. The
functions read a rational as a fraction in lowest terms, the numerator
`rational_top(x)`, an `Integer` that carries the sign, over the denominator
`rational_bottom(x)`, a `Natural` above zero, and give their result in its spelling by
`rational_fraction(top, bottom)`:

| | |
|---|---|
| `rational_sum(x, y)`, `rational_difference(x, y)`, `rational_product(x, y)` | the sum, the difference and the product |
| `rational_negation(x)`, `rational_absolute(x)` | the negation and the magnitude |
| `rational_inverse(x)`, `rational_quotient(x, y)` | `1 / x` and `x / y`; both are `0` where the divisor is zero, as `natural_total_quotient` is |
| `RationalLessOrEqual(x, y)`, `RationalLess(x, y)` | the orders, of class `ghost`, by cross products over `Integer` |

A hole does not decide an equation or an order between rationals: 3.1 has no
sort for them. A proof names the laws of `rationals.lus`: `rational_fraction` reads
only the ratio of its two numbers (`equal_cross_products_give_equal_fractions`, `rational_fraction_ignores_common_factor`),
each function and order reads a fraction as the rational it is
(`rational_sum_of_fractions_is_cross_sum`, `rational_product_of_fractions_multiplies_parts`, `cross_less_or_equal_gives_fraction_less_or_equal` and its converse),
the sum and the product are commutative and associative with `0` and `1`, a
rational and its negation sum to `0`, the product distributes over the sum, a
nonzero rational times its inverse is `1`, and the order is total
(`decide_less_or_equal`, `rational_not_less_or_equal_gives_reverse_less`), transitive and antisymmetric, and kept by a sum
and by a product with a rational at or above zero. The laws of the sign say
how a negation goes through a fraction, a product and a difference, and the
magnitude through a product by a rational at or above zero (`rational_absolute_passes_nonnegative_factor`);
a bound of `x` and of `-x` bounds `|x|` (`rational_bound_on_both_signs_bounds_absolute`); the inverse of
`n / d` is `d / n`; and a sum, a difference and a product of integers are
those of the `Integer`s (`rational_sum_of_integers_is_integer_sum`, `rational_difference_of_integers_is_integer_difference`, `rational_product_of_integers_is_integer_product`). Each is
proved in the file, from the laws of `Natural` and `Integer` of the prelude.

**One address at another type.** An address is one word, whatever it points
to (section 5). `retype` of `memory.lus` says so: the same address at another
type. It takes no token, so it is a term, and it is no instruction. It owes
that a cell of `U` is no larger than a cell of `T`, so the cell still ends
below `2^64`, as a `Pointer` says (above):

```
public external retype: function (T: Type, U: Type, at: Pointer(T), fits: size(U) <= size(T)) -> Pointer(U);
```

`U` occurs in the result only, so a call names it, `retype(at, U = u64)`, and
`fits` is erased, so a call leaves it out and a hole of 3.1 decides it.
Three laws are declared with it, and nothing else is known of it:

| | |
|---|---|
| `retype_same` | `retype(at, U = T)` is `at`, with `at: Pointer(T)` |
| `retype_retype` | `retype(at = retype(at, U = U), U = V)` is `retype(at, U = V)` |
| `address_retype` | `address(at = retype(at, U = U))` is `address(at)` |

`at_cell` is `retype` of a range of one cell, and `bytes_of` and `value_at` of
`bytes.lus` are `retype` (below). The address of a field (`p.f.pointer`) is no
`retype` of the address of its record: no law relates the two, even where the
field is at offset 0 and the two numbers are one. So they are two addresses
for the checker, and an access at one is never taken for an access at the
other (section 3.5).

**The number of an address.** Four functions of `memory.lus` go between an
address and its number:

```
public external address: function (T: Type, at: Pointer(T)) -> u64;

public external with_address: function (T: Type, at: Pointer(T), a: u64,
                                   not_null: natural(a) != 0,
                                   fits: a + size(T) < power_of_two(64))
    -> (to: Pointer(T), same: Equal(address(at = to), a));

public external Exposed: function (T: Type = _, at: Pointer(T)) -> ghost Type;

public external expose: function (T: Type, at: Pointer(T), content: Content(T), part: Part,
                             sized: 0 < size(T), access: Access(at, content, part = part))
    -> (number: u64, same: Equal(number, address(at)), exposed: Exposed(at), access);

public external from_exposed: function (T: Type, a: u64, at: ghost Pointer(T), content: Content(T),
                                   part: Part, exposed: Exposed(at),
                                   same: natural(a) == natural(address(at)),
                                   access: Access(at, content, part = part))
    -> (back: Pointer(T), is: Equal(back, at), access);
```

- `address(at)` is the number of an address. It is a function of its argument
  and exposes nothing: it is no way back to the address.
- `with_address(at, a)` is the address of the same allocation at another
  number: a byte offset by the difference. It makes a `Pointer` from a number, so
  it owes what a `Pointer` says (above): `not_null`, that `a` is not zero, and
  `fits`, that a cell of `T` at `a` ends below `2^64`. Each is a hole of 3.1,
  decided from what `placed` gives of an access in scope (section 4.6). No
  access is at the address it gives, unless a law says which address that is.
  It is how a tag is kept in the low bits of an address and taken out again
  (below).
- `expose` takes any part of the access to the cell and gives it back, with the
  number and the fact `Exposed(at)`. It takes a token because it is no function
  of its argument (rule 6 of 1.3). It owes `sized: NaturalLess(0, size(T))`: only a cell
  that has a size is exposed. A hole computes it on a closed type, and at a
  type that is not closed it is a premise of the function.
- `from_exposed` takes a number, an erased `at`, its `Exposed`, the proof that
  the number is that of `at`, and any part of the access to the cell, and gives
  `at` back with the access. It is the only way from a number to an address.
  The access says that the cell is still there: two cells that are there, each
  with a size, are at two numbers, so the number names that one cell. The
  number of a cell that ended may be the number of a cell allocated since, and
  names no one address. It owes nothing more of the number: the access gives
  `placed` of `at`.

`==` on two addresses compares their numbers (section 2.12).

Two laws of `memory.lus` bring an address back, each an erased function whose
result is an equation, and a lemma is proved from them:

| | |
|---|---|
| `with_address_same` | an address moved to its own number is that address: `with_address(at, a = address(at)).to` is `at` |
| `with_address_twice` | two moves are the second one alone: `with_address(at = with_address(at, a).to, a = b).to` is `with_address(at, a = b).to` |
| `moving_back_to_own_number_restores_address` | an address moved to the number `a`, and then to a number that is the one it had, is the address it was. It is proved from the two laws and `equal_naturals_give_equal_unsigned` |

Each law takes the two premises of every `with_address` it names: `not_null`
and `fits` for the first, and `first`, `first_fits`, `second` and
`second_fits` for the other two. A call gives each as a hole.

**A tag in the low bits.** The address of an access is aligned for its type,
is not null and its cell ends below `2^64`: `placed` (section 4.6). `Aligned(T,
at)` is an equation of numbers (below), so 3.1 decides from it that the low
bits of the number of the address are zero. With `at: Pointer(u64)` and its access
in scope, `untagged: Equal(natural_total_remainder(natural(address(at)), 2), 0) = _;` is decided: the
alignment of a `u64`, eight, divides the number. `tagged.lus` keeps one bit of
the program in the low bit of an address this way. It adds the tag with `+` and
`with_address`, reads it back with `%`, takes it out with `-`, and
`moving_back_to_own_number_restores_address` says that the address it has then is the one it started
from. The tagged number owes `fits`, and 3.1 decides it from the two facts
together: the cell of a `u64` ends at a multiple of eight that is below `2^64`,
so eight below it or more, and the tag adds one. Nothing is tested when the
program runs.

**Bytes.** A value in a cell is its bytes, and raw memory is cells of `Byte`.
`Byte` of the prelude is the type of one byte of memory. It is declared in
the prelude, since a scalar seen through its layout is its bytes, and
`bytes.lus` makes and reads them:

```
public external Byte: free Type;
```

It is a declared type of the backend's table, one byte, as `u8` is. A `Byte` is
a value in the program: it is read, written, copied and forgotten as any value
of class `free` is. What it is differs from a `u8`: a `Byte` is a number, or one
byte of an address.

- `bytes.number(n)`, with `n: u8` of `machine.lus`, is the byte that is the
  number `n`. It runs, and it is nothing at runtime (section 5).
- `bytes.piece(of, k)` is byte `k` of the address `of`. It is erased: it names
  a byte in a content.
- `bytes.value(b)` is the number of any `Byte`, a `u8`: `n` for
  `bytes.number(n)`, which the law `value_number` states, and for a piece that
  byte of the number of its address, which the law `value_piece` states
  (section 3.5). It exposes nothing.
- There is no arithmetic on a `Byte`: no operator takes one (section 2.12).
- A byte that nothing defined is no `Byte`: it is the content `.Uninitialized` of its
  cell, as for every cell, and it is not read (LUS4005). So the bytes of memory
  are a list of contents, a `List(Content(Byte))`.
- `Array(Byte, n)` is `n` bytes of raw memory, and a `Pointer(Array(Byte, n))` is
  their address. Raw memory is allocated, read, written, cut by range and freed
  as any array is.
- A `Pointer(Array(u8, n))` is numbers, not bytes. A cell of `u8` holds a number
  or is `.Uninitialized`, and it holds no piece of an address.
- `to_bytes(value)`, with `value: T`, is the bytes that the value is: a list
  of `size(T)` contents of `Byte`, with `.Uninitialized` for each byte of padding. It
  is erased, and it is always there. `size` is of `memory.lus` (above), and
  the law `length_of_bytes_is_size` says that the list has `size(T)` entries. A value of
  an `Array(U, n)` is the list of the contents of its cells (above), so its
  bytes are those of each cell in turn: the bytes of `x` for a cell
  `.Initialized(x)`, and `size(U)` bytes `.Uninitialized` for a cell `.Uninitialized`. The bytes
  of a value are full only where its cells are.
  `content_bytes(content)` is the bytes of the content of a cell: `to_bytes`
  of its value, and `[.Uninitialized; size(T)]` where the content is `.Uninitialized`. Its
  result is an erased `Array(Byte, size(T))`: the content of the bytes of a
  cell, of a length that is known (above).
- `from_bytes(valid)`, with `valid: Valid(T, bytes)`, is the value of `T` that
  the bytes are, the value the proof holds. It is erased. `bytes` is
  implicit: it is found from the type of `valid`, whose proof the checker
  writes by reading the bytes at `T` (section 3.5), so a call writes the
  proof or a hole, `from_bytes(_, bytes = raw)`. The law `from_to_bytes` says
  that `from_bytes` of the bytes of a filled value is that value.
- An access to a cell is an access to its bytes. `bytes_of(at)`, with `at:
  Pointer(T)`, is a `Pointer(Array(Byte, size(T)))`: the address of the bytes of the
  cell, which is the same address, `retype(at, U = Array(Byte, size(T)))`. The access to the cell at `at` is an access
  at `bytes_of(at)`, at the same part, whose content is `content_bytes` of the
  content of the cell. It is an `Access` as any other: it is cut by range,
  split by part and found by the search, with no rule of its own (section
  4.6).
- `Aligned(T, at)` of `memory.lus` says that the address `at` is aligned for
  `T`, whatever the type that `at` points to. It is a definition, the equation
  `Equal(natural_total_remainder(natural(address(at)), align(T)), 0)`: the alignment of `T` divides the
  number of the address. `placed` gives it of the address of an access (section
  4.6). `bytes_of` keeps the number of an address, the lemma
  `address_of_bytes_is_address` from `address_retype`, so it keeps the fact: the lemma `bytes_keep_alignment` gives `Aligned(T,
  bytes_of(at))` from `Aligned(T, at)`.
- `value_at(raw)`, with `raw: Pointer(Array(Byte, size(T)))`, is a `Pointer(T)` at the
  same address, `retype(at = raw, U = T)`. An access at `raw` whose content is `bytes` is an access to a
  cell of `T` at `value_at(raw)` when `Valid(T, bytes)` and `Aligned(T, raw)`
  hold, and its content is then `from_bytes(valid)`. It owes `Kept(T, bytes,
  part)` too: the cell keeps its bytes, so they are the bytes of the value
  they make, and below part 1 exactly, since another holder keeps them
  (section 3.5). Bytes that are all
  `.Uninitialized` are an access to the cell with the content `.Uninitialized` again, and owe
  no `Valid`.
- `value_at(bytes_of(at))` is `at`, and `bytes_of(value_at(raw))` is `raw`: the
  lemmas `value_at_of_bytes_is_itself` and `bytes_of_value_at_is_itself`, from `retype_retype` and
  `retype_same`. Neither function takes a token, so each is a function of its
  argument, and each gives the word it was given (section 5). The checker goes from the
  access to a cell to the access to its bytes, and back, where bytes or the
  value are asked (section 4.6).
- No bytes are `Valid` at a `Pointer` but the eight pieces of one address, in
  order: a number becomes an address by `with_address` or `from_exposed`
  only. The pieces of a `Pointer(U)` are a `Pointer(T)` where the address is not null
  and a cell of `T` there ends below `2^64` (section 3.5). The pieces are no
  integer: a program that wants the number reads the `Pointer` and takes
  `address` of it, or takes `bytes.value` of each byte, and exposes nothing.
- `copy_bytes` is `memcpy` between two `Pointer(Array(Byte, n))`. It reads the
  source through any part of its access, and writes the target through its
  whole access. It copies a byte that nothing defined and a piece of an address
  as they are, which a loop of reads does not: a read takes no `.Uninitialized` cell.
  So padding stays padding, and an address copied byte by byte is still that
  address.
- `freeze_bytes` is a load, a `freeze` and a store, over a `Pointer(Array(Byte,
  n))`. A byte that nothing defined becomes some number, which stays. A number
  stays. A piece of an address becomes that byte of its number: `pieces`
  (section 3.5). What it leaves
  is numbers: `numbers(values)` is the bytes that a list of `u8` is, and the
  content it leaves is `contents(numbers(values))` for some `values`, as many
  as the bytes it was given: `long`. The lemma `length_of_numbers_is_length` says that
  `numbers(values)` is as long as `values`.
- `Unaligned(T)`, with `T: free Type`, is `T` at alignment 1, for packed data: the
  same bytes, at any address. It is of class `free`. The lemmas `unaligned_size_is_size`
  and `unaligned_alignment_is_one` say that it has the size of `T` and the alignment 1,
  and the lemma `every_address_is_aligned_for_unaligned` that every address is aligned for it.
  `pack(item)`, with `item: T`, is that value as an `Unaligned(T)`, and
  `unpack(item)` gives it back as a `T`. Each runs, and is no instruction
  (section 5). The laws `unpack_pack` and `pack_unpack` say that each undoes
  the other, and the lemma `packing_keeps_bytes` that `pack(item)` has the bytes
  of `item`. So a packed record is written and read by its fields, as any
  record is: `mutable at.length = pack(item = n);` is a store at alignment 1, and
  `unpack(item = at.length)` a load at alignment 1.
- A union is a cell of bytes, read with `from_bytes` and written with
  `to_bytes`. There is no union type.

`bytes.lus` has these, but for `Aligned`, which is of `memory.lus`. What is
trusted of them is the table of layouts, the order of bytes of the target, what
LLVM says of `load`, `store`, `memcpy` and `freeze`, and IEEE-754.

**Writes in branches and loops.** A write inside a `match` branch reaches the
enclosing block, and the accesses the branches leave are section 2.6. A write
inside the body of a `loop` is section 2.14.

**What is built in.** Three forms of memory are built into the checker (section
0): the cell of a local, which gives an address, its whole access and its frame
mark, and takes the access and the mark back where the cell ends; the address
of a field; and the cut of an access by field, with its shell and its mend.
`Pointer` and `Array` are the two names it knows them for, and a new record adds no
`external`. What a cell gives and what a cut gives is a tuple, and a field of it
that is a token writes no mark: an `Access`, a `Shell` and a `Frame` are of
class `tracked` by their type (section 1.2). The layout they rely on is the one of section 5: the fields in the
program, in the order they are declared. Everything else of this section is an
`external` of the library.

### 2.11 Literals

A decimal literal is typed by the expected type: `Natural`, `Integer`, an integer type
whose sign and width are closed, a float type, or a `Part` (below). A literal that does not
fit its integer type is an error (LUS2015). No integer type is the default:
in code that runs, a literal that nothing gives a type is LUS2002, "cannot
infer", since the width matters there. A literal whose type is an unknown
where it stands waits for the end of its definition, as any unknown does
(section 2.3): `limit = constant { 4000 + 96 };` is a `u64` where a later `x <
limit` with `x: u64` fixes it, and is checked to fit and computed then. A
literal is a value form (section 2.15), so it never needs `constant`.

**Where nothing runs** a literal that nothing gives a type is a number: a
`Natural`, or an `Integer` where it is negative. It waits, as any unknown does,
and is decided at the end of its definition, so a later use that gives it a
type gives it that type. Where a sort is expected, `1 < 2` is `NaturalLess(1,
2)`, `-1 < 2` is `IntegerLess(-1, 2)`, and `0 <= x` with `x: i64` is a
proposition of `i64`. At the
end of a definition the literals are decided first, then the binders that the
table of instances fills (section 4.7), and what is still open is LUS2002.

Where the sign or the width of the expected integer type is a key of the
definition (section 2.15), the literal is one literal for each value of that
key: it stands as a `match` on the key, which each copy decides, so each copy
holds one immediate. It has to fit each integer type the keys can give, or it
is LUS2015 at the first it does not fit: `0` fits `MachineInteger(sign, width)`, and
`300` does not fit `MachineInteger(.Unsigned, width)`, since `width` can be `.Bits8`.

`-` right before a number, where an operand starts, is part of the literal:
`-1`. A negative literal is an `Integer` or a value of a signed type. Where an
unsigned type is expected it does not fit (LUS2015), and where a `Natural` is
expected it is a value of another type (LUS2001). There is no unary minus: the negation of `x` is the difference `0 - x`, which owes that it
fits as any difference does (section 2.12).

**Integers.** There is one integer type for each sign and width. The eight are
one declared former of `machine.lus`, of class `free`, in the backend's table:

```
public Sign = ghost type { public Unsigned, public Signed };
public Width = ghost type { public Bits8, public Bits16, public Bits32, public Bits64 };

public external MachineInteger: function (sign: Sign, width: Width) -> free Type;

public u8 = MachineInteger(.Unsigned, .Bits8);
public i64 = MachineInteger(.Signed, .Bits64);
```

`u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32` and `i64` are its eight
definitions. `u64` is the integer of a count of cells and of an index,
`public u64 = u64;`: every target of section 5 is of 64 bits. It is a name of
`u64` and no ninth definition, so a value of one is a value of the other.
The library takes and gives `u64` where it counts or indexes cells. There
is no integer of 128 bits: `wide_product` gives a whole product in two words,
and `sum_with_carry` and `difference_with_borrow` chain a sum or a difference across words.
`MachineInteger` is injective, as `Pointer` is (section 3.4): two integer
types are the same when their signs and their widths are, and unification finds
a sign and a width from the type of a value. `bits(width)` is the number of bits
of a width, a `Natural`.

`natural(x)` is the value of an integer of an unsigned type, a `Natural`. `integer(x)` is
the value of an integer of any type, an `Integer`. The sign and the width of each
are found from the type of `x`:

```
public external natural: function (width: Width = _, x: MachineInteger(.Unsigned, width)) -> Natural;
public external integer: function (sign: Sign = _, width: Width = _, x: MachineInteger(sign, width)) -> Integer;
```

So `natural(x)` of an `x` of a signed type is a type error. Of an unsigned `x` the
two are one number: the law `integer_natural` gives `Equal(integer(x), .NonNegative(natural(x)))`.
`integer_low(width)` is the lowest value of a signed type and `integer_high(width)` one
past its highest. `range_low(sign, width)` and `range_high(sign, width)` are the
same of a type of either sign: an unsigned type goes from zero to below
`power_of_two(bits(width))`. The laws `integer_range_low` and `integer_range_high` give the
value of every integer between the two, and `integer_injective` that two integers of one
type with the same value are one. `unsigned_value_is_below_power_of_two`, `NaturalLess(natural(x), power_of_two(bits(width)))`
on an unsigned type, and `equal_naturals_give_equal_unsigned`, the same as `integer_injective` over `natural`, are
proved from them and `integer_natural`.

**The operations.** Every operation on integers is an extern of `machine.lus`,
and each is one instruction (section 5):

| Externs | What each is |
|---|---|
| `machine_integer_sum`, `machine_integer_difference`, `machine_integer_product`, `machine_integer_quotient`, `machine_integer_remainder` | `+`, `-`, `*`, `/` and `%`. Each owes what section 2.12 says, and gives the result with the equation between its value and what it computes |
| `and`, `or`, `xor` | the and, the or and the exclusive or of the bits of two integers. They owe nothing, and no operator stands for one (section 2.12) |
| `shift_left`, `shift_right` | the bits shifted by a count below the width (section 2.12). No operator stands for one |
| `decide_machine_integer_less`, `decide_machine_integer_less_or_equal`, `decide_machine_integer_equal`, `decide_machine_integer_not_equal` | `<`, `<=`, `==` and `!=`, and `>` and `>=` with the operands the other way round. Each gives a `Decision`: of `MachineIntegerLess(a, b)` and `MachineIntegerLessOrEqual(a, b)`, the orders of the two values, of `Equal(a, b)`, and of `Not(Equal(a, b))` |
| `wrapping_sum`, `wrapping_difference`, `wrapping_product` | the wrapping forms. They owe nothing, and give the value modulo `power_of_two` of the width. No operator stands for one |
| `checked_sum`, `checked_difference`, `checked_product`, `checked_quotient`, `checked_remainder`, `checked_shift_left`, `checked_shift_right` | the checked forms. Each decides when the program runs what its operator or its function owes, and gives a `Result` whose `.Error` carries the refutation |
| `convert`, `checked_convert`, `wrapping_convert` | the conversions (below) |
| `not`, `count_ones`, `count_leading_zeros`, `count_trailing_zeros`, `swap_bytes`, `reverse_bits` | on the bits of one integer: each bit flipped; how many are ones; how many zeros stand above the highest one, and below the lowest one, the width where there is no one; the bytes, and the bits, in the other order. A count has the type of the operand, so it is a count of a shift of it |
| `machine_integer_minimum`, `machine_integer_maximum` | the lesser and the greater of two integers |
| `rotate_left`, `rotate_right` | the bits turned by a count, modulo the width: the bits that leave at one end come back at the other |
| `wide_product`, `sum_with_carry`, `difference_with_borrow` | on unsigned integers, a result in two words: the whole product, the sum with a carry and its carry out, the difference with a borrow and its borrow out |

Each is declared once, for the eight types. Its sign and its width are keys
(section 2.15), and `MachineInteger(sign, width)` is the type of its operands:

```
public external machine_integer_sum: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
    fits: Fits(.Sum, a, b),
    under: Under(.Sum, a, b),
) -> (sum: MachineInteger(sign, width), same: Is(.Sum, sum, a, b));
```

A call finds the two keys from the type of an operand, and writes neither:
`checked_sum(a = total, b = item)`. Where both operands are literals nothing
gives the keys, and the call writes them, `sign = .Signed, width = .Bits32`.
`wide_product`, `sum_with_carry` and `difference_with_borrow` are on unsigned integers alone, and
their one key is the width: `MachineInteger(.Unsigned, width)` is the type of their
operands.

What an operation owes and what it gives is a `match` on the sign, written once
as a former of `machine.lus` that declares `-> ghost Type`. The sign is a key, so at
a call each is one branch: a fact about `Natural` on an unsigned type, and about
`Integer` on a signed one. `natural` stands under the branch `.Unsigned` only, where the
operands are of an unsigned type. A binder whose branch is `Unit` is left out
(section 2.3).

| Former | On an unsigned type | On a signed type |
|---|---|---|
| `Is(operation, result, a, b)` | `Equal(natural(result), natural_operation(operation, natural(a), natural(b)))` | `Equal(integer(result), integer_operation(operation, integer(a), integer(b)))` |
| `Fits(operation, a, b)` | for `.Difference`, `NaturalLessOrEqual(natural(b), natural(a))`; for any other, `NaturalLess(natural_operation(operation, natural(a), natural(b)), power_of_two(bits(width)))` | `IntegerLessOrEqual(integer_low(width), integer_operation(operation, integer(a), integer(b)))` |
| `Under(operation, a, b)` | `Unit` | `IntegerLess(integer_operation(operation, integer(a), integer(b)), integer_high(width))` |
| `Misses(operation, a, b)` | `Not(Fits(operation, a, b))` | a function from `Fits(operation, a, b)` to `Not(Under(operation, a, b))` |
| `MachineIntegerLess(a, b)` | `NaturalLess(natural(a), natural(b))` | `IntegerLess(integer(a), integer(b))` |
| `MachineIntegerLessOrEqual(a, b)` | `NaturalLessOrEqual(natural(a), natural(b))` | `IntegerLessOrEqual(integer(a), integer(b))` |
| `NotZero(b)` | `Not(Equal(natural(b), 0))` | `Not(Equal(integer(b), 0))` |
| `Divides(a, b)` | `Unit` | a function from `Equal(integer(a), integer_low(width))` to `Not(Equal(integer(b), -1))` |
| `DivisionMisses(a, b)` | `Equal(natural(b), 0)` | a function from `Not(Equal(integer(b), 0))` to `Equal(integer(a), integer_low(width))` and `Equal(integer(b), -1)` |
| `Counts(b)` | `Unit` | `IntegerLessOrEqual(0, integer(b))` |
| `Shifts(b)` | `NaturalLess(natural(b), bits(width))` | `IntegerLess(integer(b), .NonNegative(bits(width)))` |
| `ShiftMisses(b)` | `Not(Shifts(b))` | a function from `Counts(b)` to `Not(Shifts(b))` |
| `ShiftedRight(result, a, b)` | `Equal(natural(result), natural_total_quotient(natural(a), power_of_two(shift(b))))` | `Equal(integer(result), floored_quotient(integer(a), power_of_two(shift(b))))` |
| `Complement(result, a)` | `Equal(natural(result), truncated_difference(truncated_difference(power_of_two(bits(width)), 1), natural(a)))` | `Equal(integer(result), integer_difference(-1, integer(a)))` |
| `Minimum(result, a, b)` | `Equal(natural(result), natural_minimum(natural(a), natural(b)))` | `Equal(integer(result), integer_minimum(integer(a), integer(b)))` |
| `Maximum(result, a, b)` | `Equal(natural(result), natural_maximum(natural(a), natural(b)))` | `Equal(integer(result), integer_maximum(integer(a), integer(b)))` |

`Arithmetic` is the five operations of arithmetic, `.Sum`, `.Difference`, `.Product`, `.Quotient` and
`.Remainder`. `natural_operation(operation, a, b)` is what one computes of two `Natural`, `natural_sum`, `truncated_difference`,
`natural_product`, `natural_total_quotient` or `natural_total_remainder`, and `integer_operation(operation, x, y)` the same of two `Integer`. An `operation` is
written at each use, so each reduces there. `shift(b)` is the count of a shift,
a `Natural`: `natural(b)`, and `magnitude(integer(b))` on a signed type. `pattern(x)` is the
bits of an integer as a number below `power_of_two` of its width: `natural(x)`, and
`modulo(integer(x), power_of_two(bits(width)))` on a signed type. The operations on bits,
`shift_left` and the wrapping forms give an equation over it, on either sign: `and`
gives `Equal(pattern(result), bitwise(.And, bits(width), pattern(a), pattern(b)))`.

The operations called by name that are no form of an operator owe nothing,
but the carry of `sum_with_carry` and the borrow of `difference_with_borrow`, which owe
`NaturalLessOrEqual(natural(carry), 1)`. Below, `w` is `bits(width)`. Each gives its result with
this equation:

| Extern | Its equation |
|---|---|
| `not(a)` | `Complement(result, a)` |
| `count_ones(a)` | `Equal(integer(count), .NonNegative(ones(w, pattern(a))))` |
| `count_leading_zeros(a)` | `Equal(integer(count), .NonNegative(leading_zeros(w, pattern(a))))` |
| `count_trailing_zeros(a)` | `Equal(integer(count), .NonNegative(trailing_zeros(w, pattern(a))))` |
| `swap_bytes(a)` | `Equal(pattern(result), reverse_digits(8, natural_total_quotient(w, 8), pattern(a)))` |
| `reverse_bits(a)` | `Equal(pattern(result), reverse_digits(1, w, pattern(a)))` |
| `machine_integer_minimum(a, b)`, `machine_integer_maximum(a, b)` | `Minimum(result, a, b)`, `Maximum(result, a, b)` |
| `rotate_left(a, b)` | `Equal(pattern(result), rotation(w, natural_total_remainder(pattern(b), w), pattern(a)))` |
| `rotate_right(a, b)` | `Equal(pattern(result), rotation(w, truncated_difference(w, natural_total_remainder(pattern(b), w)), pattern(a)))` |
| `wide_product(a, b)` | `(low, high)` and `Equal(natural_sum(natural(low), natural_product(natural(high), power_of_two(w))), natural_product(natural(a), natural(b)))` |
| `sum_with_carry(a, b, carry)` | `(sum, carry_out)` and `Equal(natural_sum(natural(sum), natural_product(natural(carry_out), power_of_two(w))), natural_sum(natural_sum(natural(a), natural(b)), natural(carry)))` |
| `difference_with_borrow(a, b, borrow)` | `(difference, borrow_out)` and `Equal(natural_sum(natural(difference), natural_sum(natural(b), natural(borrow))), natural_sum(natural(a), natural_product(natural(borrow_out), power_of_two(w))))` |

The count of a rotation is the bits of `b`, so on a signed type `-1` turns
by `w - 1`. The equations of the two in two words are exact: nothing is lost,
and 3.1 reads from them that a carry out and a borrow out are 0 or 1.

**Conversions.** There is no implicit conversion: a value of one integer type
never stands where another is expected. Three externs go from any integer type
to any other, between two signs too:

```
public external convert: function (
    from_sign: constant Sign,
    from_width: constant Width,
    sign: constant Sign,
    width: constant Width,
    x: MachineInteger(from_sign, from_width),
    fits: range_low(sign, width) <= x,
    under: x < range_high(sign, width),
) -> (to: MachineInteger(sign, width), same: integer(to) == integer(x));

public external checked_convert: function (
    from_sign: constant Sign,
    from_width: constant Width,
    sign: constant Sign,
    width: constant Width,
    x: MachineInteger(from_sign, from_width),
) -> Option((to: MachineInteger(sign, width), same: integer(to) == integer(x)));

public external wrapping_convert: function (
    from_sign: constant Sign,
    from_width: constant Width,
    sign: constant Sign,
    width: constant Width,
    x: MachineInteger(from_sign, from_width),
) -> (to: MachineInteger(sign, width), same: pattern(to) == modulo(x, power_of_two(bits(width))));
```

- `from_sign` and `from_width` are those of the source, found from the type of
  `x`. `sign` and `width` are those of the target: the call writes them, or the
  type that is expected gives them. `convert(x = count, sign = .Unsigned, width
  = .Bits64)` makes an index of a C `int`.
- `convert` keeps the value. It owes that the value fits the target: `fits`,
  that it is not below the lowest value, and `under`, that it is below one past
  the highest. Both are holes of 3.1. To a type that holds every value of the
  source they are decided from the bounds of the source, and nothing is
  written.
- `checked_convert` decides the two when the program runs, and gives `.None`
  where the value does not fit.
- `wrapping_convert` owes nothing and gives the bits: those of the source, cut to
  the width of the target, or extended to it by the sign of the source. Its
  value is that of the source modulo `power_of_two` of the width.

**Floats.** A literal with a point, a digit on each side of it, or an
exponent, `e` or `E` and a decimal number with a sign or none, is a float
literal: `2.0`, `1.5`, `-0.25`, `6.02e23`, `linear e-9`. Its type is `f32` or
`f64`, by the expected type, or `Float(precision)` with the precision a key,
which makes it one literal for each value of the key, as an integer literal
is of a sign or a width. It is the float nearest the decimal number it
writes, a tie to the one whose last digit is even, and an infinity past the
largest finite float, as IEEE-754 says of a conversion from decimal, so
`0.1` is the `f64` of bits `4591870180066957722`, and `-0.0` has the sign
bit set. It stands as `from_bits(bits = n, precision = p).x` of those bits,
a value form (section 2.15), so the kernel reads a float literal as it
reads `from_bits` of an integer literal, and nothing of the decimal. A
literal with no point and no exponent is no float: where a float is
expected, `2` is a type error, and `2.0` is the literal. A float literal
where no float is expected is a type error too, and one whose type nothing
gives is LUS2002, "cannot infer", as an integer literal is. A number right
after a `.` is never a fraction: `pair.0.1` is a path.

**Parts.** Where a `Part` is expected, `1` and `m/n`, with `m` and `n` two
numbers that are not zero, are literals. `m/n` there is one literal and no
operator, so it stands in a type (section 2.10). A zero in either place is an
error (LUS2039).

Where nothing runs and nothing is expected, `m/n` of two digit literals waits,
as a literal does. It is a `Part` where anything ties it to a `Part` by the end
of its definition: with `p: Part`, `1/2 + 1/3 < p` is `PartLess(part_sum(1/2,
1/3), p)`. Otherwise it is the quotient of two `Natural`, `1/2 < 1` is
`NaturalLess(natural_quotient(1, 2), 1)`, which owes that `2` is not zero, and
is decided so. In code that runs `m/n` with nothing expected is `/` of two
literals, LUS2002 as any literal with no type there.

**Strings.** A string literal is a `Pointer(Text)` where a `Pointer(Text)` is expected or
where nothing is: the address of its bytes, which end in a zero byte, in
read-only static data. In an erased position it is those bytes, a `Text`. The
fact `Frozen(literal, bytes)` holds of it: the bytes are read through it, and
nobody writes or frees them (section 4.6). So `puts(text = "hello")` names no
access.

**Lists and arrays.** `[a, b, c]` is a literal of `List(T)` or of `Array(T,
3)`, by the expected type, and `[]` is the empty one. Where a `Vector` is
expected, a list literal is a vector literal (section 2.10). `[e; n]` is `n` copies of
`e`, which is `replicate(n, e)`. `e` has to be of class `free`, or `.Uninitialized`: an
`e` of class `linear` is a usage error, `e` used `n` times (LUS4001). With no
expected type the error is "cannot infer the type of `[1, 2]`". `[a, ..rest]`
is not a pattern: the error says to write `.Prepend(a, rest)`.

The checker keeps `replicate(n, e)` with a closed `n` as that call, `n` copies
of `e`, as it keeps a closed `Natural` in binary, and never makes its `n` cells. A
`match` on it sees `.Nil` where `n` is `0`, and `.Prepend(e, replicate(n - 1,
e))` otherwise, one copy at a time. `length` of it is `n`, and `content_at` of
it at a closed index is `e` below `n` and `.Uninitialized` from `n` on, each in one
step. Two of them are equal where their counts are the same and their copies
are equal, which is read off the calls before either is unfolded. A write at a
closed index over one, `update(c, i, v)`, is kept as that call too, and so is a
write over such a write: `length` of it is the count, and `content_at` of it at
a closed index is the last content written there, or the copy where nothing
was, and `.Uninitialized` from the count on. `contents` of a repeat is the repeat of
the copy as `.Initialized`. So a local `[0; 100000]` written at its last cell costs
the checker what `[0; 4]` does.

**`.Uninitialized`** is the content of an empty cell (section 2.10): a constructor of
`Content(T)`, found by the expected type. It is written in types and in
`[.Uninitialized; n]`, never as a value in the program, so `x = .Uninitialized;` is an error,
a value of an erased type in a position that runs (LUS4002).

**`Natural`.** `Natural` is declared in the prelude with `Zero` and `Successor`, and the
checker keeps closed `Natural` values in binary. `3` and
`.Successor(.Successor(.Successor(.Zero)))` are the same value, and `match` sees `.Zero` and
`.Successor`. Its functions are definitions of the prelude:

| | |
|---|---|
| `natural_sum(a, b)`, `natural_product(a, b)` | the sum and the product |
| `truncated_difference(a, b)` | the difference, truncated: `0` where `b` is above `a` |
| `half(n)` | `n / 2`, rounded down |
| `power_of_two(w)` | 2 to the power `w` |
| `natural_total_quotient(a, b)`, `natural_total_remainder(a, b)` | the quotient, rounded down, and the remainder. Both are total: `natural_total_quotient(a, 0)` is `0` and `natural_total_remainder(a, 0)` is `a`. What divides on the machine owes that the divisor is not zero (section 2.12) |
| `bitwise(operation, w, a, b)` | the operation `operation` on the low `w` bits of `a` and `b`, bit by bit. `operation` is a `Bitwise`: `.And`, `.Or` or `.Xor` |
| `natural_minimum(a, b)`, `natural_maximum(a, b)` | the lesser and the greater: `truncated_difference(a, truncated_difference(a, b))` and `natural_sum(b, truncated_difference(a, b))` |
| `ones(w, n)` | how many of the low `w` bits of `n` are ones |
| `leading_zeros(w, n)`, `trailing_zeros(w, n)` | of `n` below `power_of_two(w)`, how many zeros stand above its highest one, and below its lowest one: `w` where `n` is zero |
| `reverse_digits(d, k, n)` | the low `k` digits of `n` in base `power_of_two(d)`, in the other order |
| `rotation(w, s, n)` | `n`, below `power_of_two(w)`, turned left by `s`, at most `w`: its low `w - s` bits go up by `s`, and its high `s` bits come down to the bottom |
| `NaturalLessOrEqual(m, n)`, `NaturalLess(m, n)` | the orders |

On closed values they compute in binary as well, so `power_of_two(64)` is the literal
`18446744073709551616`, and `truncated_difference(power_of_two(64), 1)` is one step and not `2^64` of
them. `NaturalLessOrEqual(m, n)` and `NaturalLess(m, n)` of two closed numbers
compare them in binary too, to `Unit` where the order holds and `Empty` where
it does not, so `NaturalLess(4095, 4096)` is one step and not four thousand
of its recursion.  Where a side is not closed and both carry a closed offset,
the steps of the recursion that peel it are taken in one: the order is that
of what `min(k, j)` steps of its recursion reach, computed in binary, and no
new equation. An offset is a tower of `.Successor`, or a closed first argument
of `natural_sum`, which recurses on its first number and so unfolds to that
tower; its second argument is no offset, since `natural_sum(x, 3)` with `x`
open does not unfold. So `k + x <= j + y` is `x <= (j - k) + y` where `j >= k`,
and `(k - j) + x <= y` otherwise. The rest of a side is `natural_sum(r, x)`,
`x` alone where `r` is zero, and `r` alone where the side has no `x`. A side
with no offset leaves the call to its recursion. Both are rules of reduction, not of
construction: a call of the order stays the call until it is computed, so
what reads it by its head, 3.1 and the bounds of a `depth`, reads
`NaturalLess(0, level)` as that order and not as the `Unit` it computes to. `ones`, `leading_zeros`, `trailing_zeros` and `reverse_digits` take `n`
apart before anything else, so where `n` is not closed each is stuck, an
atom of 3.1, and a program reasons about it by a lemma of the prelude:
`ones_are_at_most_width` gives `NaturalLessOrEqual(ones(w, n), w)`, `leading_zeros_are_below_width` that a number
that is not zero has fewer than `w + 1` leading zeros in `w + 1` bits, and
`trailing_zeros_are_below_width` the same of trailing zeros of a number below
`power_of_two(w + 1)`. `natural_minimum` and `natural_maximum` are read by 3.1 where their call
stands, as one unknown each (section 3.1). `rotation` takes nothing apart, so 3.1
reads it through its body: a rotation by a closed count is sums of
quotients by literals.

**`Integer`.** `Integer` is the integers of specification, in the prelude beside `Natural`:
the value of a machine integer is one (above). It has two constructors,
`.NonNegative(value)` with `value: Natural`, and `.Negative(predecessor)`, the number `-(predecessor + 1)`,
so every integer has one spelling. A literal where an `Integer` is expected is one
of the two: `5` is `.NonNegative(5)` and `-1` is `.Negative(0)`. Its closed values are
kept in binary too. Its functions are definitions of the prelude:

| | |
|---|---|
| `signed_difference(a, b)` | `a - b`, of two `Natural` |
| `integer_negation(x)`, `magnitude(x)` | the negation, and how far from zero, a `Natural` |
| `integer_sum(x, y)`, `integer_difference(x, y)`, `integer_product(x, y)` | the sum, the difference, which is not truncated, and the product |
| `integer_total_quotient(x, y)`, `integer_total_remainder(x, y)` | the quotient rounded towards zero, and the remainder that goes with it, which has the sign of `x`: what the division of the machine gives |
| `floored_quotient(x, m)`, `modulo(x, m)` | with `m: Natural`, the quotient rounded down, an `Integer`, and the remainder that goes with it, a `Natural` that is never below zero: `-1` and `m` give `-1` and `m - 1`. They say what a shift right of a signed integer gives, and what its bits are |
| `integer_minimum(x, y)`, `integer_maximum(x, y)` | the lesser and the greater. Each takes its two arguments apart, so where one is not closed it is an atom of 3.1 |
| `IntegerLessOrEqual(x, y)`, `IntegerLess(x, y)` | the orders, of class `ghost` |

The names the checker treats specially are the definitions of `prelude.lus`,
`machine.lus` and `memory.lus` themselves: `Natural`, `natural_sum`, `truncated_difference`, `half`, `power_of_two`,
`natural_product`, `natural_total_quotient`, `natural_total_remainder`, `Integer` with its functions and orders, `natural`, `integer`, `Equal`,
`NaturalLessOrEqual`, `NaturalLess`, `Not`, `List`, `length`, `replicate`, `update`, `contents`, `content_at`, `Accessible`, `every_natural_is_accessible`, `Full`, `Part` with its
functions and orders, `size`, `align`, and the externs of `machine.lus` that
compute. A local definition with one of those names is just another function,
and an atom.

The checker knows three facts about `natural` and `integer` from `machine.lus`. On a
literal each reduces to the same literal as a `Natural` or an `Integer`, so `natural(1)`
and `.Successor(.Zero)` are definitionally equal. Decided arithmetic (section 3.1)
assumes the bound of its type for every `natural(x)` and `integer(x)` it meets:
`integer_range_low` and `integer_range_high` are the declarations behind that, and
`unsigned_value_is_below_power_of_two` the lemma it reads the bound of an unsigned `x` off. And it reads
`integer(x)` of an unsigned `x` as `natural(x)`: `integer_natural`.

The externs of `machine.lus` that compute, the ones the operators stand for,
their checked and wrapping forms, the conversions and the operations called
by name, reduce on literals to the value their equation names. Every other declared function has no equation and
never reduces (section 2.15). A checked form decides when the program runs what
its operator owes: it returns a `Result`, whose `.Error` carries the
refutation.

### 2.12 Operators

The operators are `+`, `-`, `*`, `/` and `%`, and the six comparisons `<`,
`<=`, `>`, `>=`, `==` and `!=`. The table is fixed: no user type can use them
and there is no overloading, so an operator is never a hidden call. How they
bind is section 2.1.

The type expected of an operator says which operation it is, and its
position says whether it runs:

- Where a sort is expected, a comparison is its proposition. Anywhere else it
  decides that proposition: its value is a `Decision` of it (**Propositions**, below).
- Where a `Natural` or an `Integer` is expected, an operator of arithmetic is the
  function of that number (**Numbers**, below). So is one where nothing is
  expected and an operand is a `Natural`, an `Integer` or a constructor of one.
- Anywhere else an operator is the machine's: on the numbers of the
  machine, the eight integer types and the two float types, and `==` and
  `!=` on two addresses. Each is sugar for an extern of `machine.lus`, of
  `floats.lus` or of `memory.lus`, and each of those is one instruction
  (section 5). In a position that runs it runs, and in an erased one it is
  erased.

An operator of the machine takes two operands of one integer type, and it
takes their sign and their width: the keys of its extern are found from the
type of an operand, and the result of an arithmetic operator has that type.
An operand with no type of its own takes the type of the other: a literal,
and a `match` or a block whose value is a literal in some branch, `match done
{ .Yes { 0 } .No { 1 } } + x`. The type that is expected of `+`, `-`, `*`,
`/` and `%` is the type of its operands, so it reaches two such operands:
`limit: u64 = constant { 4000 + 96 };`. A comparison that decides gives a
`Decision`, and what is expected of it says nothing of its operands: two
literals there are LUS2002, "cannot infer". Two operands of two types are a
type error, and one of them is converted by name first (section 2.11).

What each operator owes is a hole, decided as in 3.1. Each is a former of
section 2.11 at the sign of the operands. Below, `w` is the number of bits of
their width:

| Operator | Extern | Owes |
|---|---|---|
| `a + b` | `machine_integer_sum` | that the sum fits, `Fits(.Sum, a, b)` and `Under(.Sum, a, b)`: on an unsigned type `natural_sum(natural(a), natural(b)) < power_of_two(w)`, and on a signed type that `integer_sum(integer(a), integer(b))` is not below `integer_low` and is below `integer_high` |
| `a - b` | `machine_integer_difference` | that the difference fits: on an unsigned type `b <= a`, and on a signed type the same two bounds of `integer_difference(integer(a), integer(b))` |
| `a * b` | `machine_integer_product` | that the product fits, as the sum does. By a literal it is decided. A product of two variables is one atom of 3.1, so it takes a proof in scope that bounds it, or the program calls `checked_product` |
| `a / b`, `a % b` | `machine_integer_quotient`, `machine_integer_remainder` | that the divisor is not zero, `NotZero(b)`. On a signed type also `Divides(a, b)`: the divisor is not `-1` where the dividend is the lowest value of the type, the one quotient that does not fit. By a literal both are decided |
| `a < b`, `a <= b` | `decide_machine_integer_less`, `decide_machine_integer_less_or_equal` | nothing; the value is a `Decision(MachineIntegerLess(a, b))` or a `Decision(MachineIntegerLessOrEqual(a, b))`, the order of the two values |
| `a > b`, `a >= b` | `decide_machine_integer_less`, `decide_machine_integer_less_or_equal` of `b` and `a` | nothing; the value is a `Decision(MachineIntegerLess(b, a))` or a `Decision(MachineIntegerLessOrEqual(b, a))` |
| `a == b`, `a != b` | `decide_machine_integer_equal`, `decide_machine_integer_not_equal` | nothing; the value is a `Decision(Equal(a, b))` or a `Decision(Not(Equal(a, b)))` |

Operands run left to right. Each operand that runs is bound in front of the
operator in the order it is written (**Hoisting**, below), so `f() > g()`
runs `f` first and `g() < f()` runs `g` first: two programs. `>` and `>=`
give their extern the two operands the other way round, `icmp ult b, a`,
which is `icmp ugt a, b`, one instruction.

`+` does not wrap and does not trap. It compiles only when the checker proves
that the sum fits, and when it cannot, the error is the counterexample. Where
the proof is not available the program calls the checked extern by name and
handles the `Result` (section 2.11). Wrapping is by name too: `wrapping_sum`,
`wrapping_difference` and `wrapping_product` owe nothing, and give the value modulo `power_of_two(w)`.

`+`, `-`, `*`, `/` and `%` leave the equation between the value of the result
and the function of `Natural` or of `Integer` they compute, `Is` of section 2.11. On a
signed type `/` rounds towards zero and `%` has the sign of its first operand:
they compute `integer_total_quotient` and `integer_total_remainder`. There is no unary minus (section 2.11).

**Bits.** No operator stands for an operation of bits. `and`, `or`, `xor`,
`not`, `shift_left` and `shift_right` are functions of `machine.lus`, called
by name as `rotate_left` and `count_ones` are: `and(a = x, b = mask).result`.
Each finds its sign and its width from the type of an operand, as an
operator does, and gives the tuple `(result, same)` of section 2.11:

| Function | Owes | `same` |
|---|---|---|
| `and`, `or`, `xor` | nothing | `pattern(result)` is `bitwise` of `.And`, `.Or` or `.Xor` over the bits of `a` and `b` |
| `not` | nothing | `Complement(result, a)`: every bit flipped |
| `shift_left` | that the count is below the width. On an unsigned type `Shifts(b)` is `NaturalLess(natural(b), w)`. On a signed type the count has the type of the value that is shifted, so it owes two facts of `integer(b)`: `Counts(b)`, which is `IntegerLessOrEqual(0, integer(b))`, and `Shifts(b)`, which is `IntegerLess(integer(b), w)` | `pattern(result)` is `pattern(a)` times `power_of_two` of the count, modulo `power_of_two(w)` |
| `shift_right` | the same as `shift_left` | the quotient by `power_of_two` of the count, rounded down: `natural_total_quotient` on an unsigned type, and `floored_quotient` on a signed one, which keeps the sign |

What each owes is a hole, decided as in 3.1, and `checked_shift_left` and
`checked_shift_right` decide it when the program runs and return a
`Result`. An equation over `pattern` is one that 3.1 reads as an atom: what a
program needs of it is a lemma. A call bound by a tuple pattern,
`(result = high) = shift_right(a = y, b = 56);`, keeps `same` in scope for the
holes after it, as the binding of an operator does (below). `.result` of the
call is its value alone.

**Floats.** On two operands of one float type, `+`, `-`, `*` and `/` are
`float_sum`, `float_difference`, `float_product` and `float_quotient` of `floats.lus`, and `<`, `<=`,
`==` and `!=` are `decide_before`, `decide_before_or_same`, `decide_same` and `decide_not_same`; `>` and `>=`
are `decide_before` and `decide_before_or_same` of the operands the other way round. The
precision is the key of each, found from the type of an operand as the sign
and the width are of an integer, and an operand with no type of its own, a
float literal, takes the type of the other: `{ a + b } / 2.0`. None of them
owes anything: each rounds, and is always defined (section 2.10). An
arithmetic operator leaves its `Gives` fact as an operator on integers leaves
its `Is`: of literals it computes, so `constant { 1.0 / 2.0 }` is 0.5 with its
equation. `<`, `<=` and `==` give a `Decision(Before(a, b))`, a
`Decision(BeforeOrSame(a, b))` and a `Decision(Same(a, b))`, each `.No` where either is a
NaN, and `!=` a `Decision(Not(Same(a, b)))`, `.Yes` there. `%` takes integers
alone: on a float it is a type error. `fused_multiply_add` and `square_root`
are called by name, and no operator stands for one: `a * b + c` is a product
and a sum, two roundings, never one fused.

**Addresses.** `a == b` on two `Pointer(T)` compares their numbers. Its value is a
`Decision(Equal(address(at = a), address(at = b)))`, never a `Decision(Equal(a, b))`: two
addresses of two allocations are never equal, whatever their numbers (section
2.10). On the addresses of two cells that are both live it decides whether
they are one cell: where an access to each is in scope, at parts that sum
above 1, two cells that are not one are apart and their numbers differ
(`apart`, section 4.6), so equal numbers say that the two are one. It is
`decide_address_equal` of `memory.lus`, and `a != b` is `decide_address_not_equal`, whose value is a
`Decision(Not(Equal(address(at = a), address(at = b))))`. No other operator takes an
address.

**Propositions.** Where a sort is expected, a comparison is the proposition its
`Decision` decides in code, and nothing of it runs. Where the table of
instances gives the type of the operands an `Order` (section 4.7), `a < b` is
`Less(a, b)` and `a <= b` is `LessOrEqual(a, b)`, the functions of the
prelude at that instance; `a > b` is `Less(b, a)` and `a >= b` is
`LessOrEqual(b, a)`. `a == b` is `Equal(a, b)` and `a != b` is `Not(Equal(a,
b))`. The operator elaborates to the definition that the instance holds at
that number, so the term is the number's own and nothing unfolds to reach
it. Floats and addresses have no `Order`, and their row says what their
comparisons are:

| Operands | `a < b` | `a <= b` | `a == b` |
|---|---|---|---|
| two integers of one type | `MachineIntegerLess(a, b)` | `MachineIntegerLessOrEqual(a, b)` | `Equal(a, b)` |
| two floats of one type | `Before(a, b)` | `BeforeOrSame(a, b)` | `Same(a, b)` |
| two `Natural` | `NaturalLess(a, b)` | `NaturalLessOrEqual(a, b)` | `Equal(a, b)` |
| two `Integer` | `IntegerLess(a, b)` | `IntegerLessOrEqual(a, b)` | `Equal(a, b)` |
| two parts | `PartLess(a, b)` | `PartLessOrEqual(a, b)` | `Equal(a, b)` |
| two addresses | none | none | `Equal(address(at = a), address(at = b))` |
| two values of any other type | none | none | `Equal(a, b)` |

Each definition of the table is private to the module of its number, and
no program names it (section 2.9): a program reaches it through the
operator, through `decide(P)` (below), and through the functions of the
prelude that read an instance, `Less`, `LessOrEqual`, `sum` and the others
(section 4.7). The row of floats is the comparisons of IEEE 754, so `0.0 ==
-0.0` holds where `Equal(0.0, -0.0)` does not, and `<=` is false at a NaN.

At an integer type every proposition is the proposition about the numbers:
`MachineIntegerLess(a, b)` is `natural(a) < natural(b)` on an unsigned type
and `integer(a) < integer(b)` on a signed one or one whose sign is not known,
`MachineIntegerLessOrEqual` likewise, and `Equal(a, b)` computes to the
equality of the two numbers (section 1.5). So a proposition about two words is
one proposition however it is reached, and the `.Yes` of `y == x` in a body
proves the `y == x` of a signature.

An order of a type that has none is LUS2001. The operand with a type of its
own is read first, as in code, and the other is checked against its type;
where the left one cannot be read alone, the right one is read first.

A proposition is over numbers where an operand is a `Natural` or an `Integer`, or an
operator of arithmetic, which in a proposition is the function of a number, or
where its two operands are words of two different integer types. Its two
operands then meet in `Integer` where one is an `Integer`, a word of a signed type
or a word whose sign is not known, and in `Natural` otherwise. A word is read
as its number, by `natural` on an unsigned type and by `integer` on a signed one or
one whose sign is not known, and a `Natural` beside an `Integer` is read by
`.NonNegative`. Each reading is injective. With `count: u64` and `n: Natural`,
`count + 1 <= n` is `NaturalLessOrEqual(natural_sum(natural(count), 1), n)`; with `a`, `b` and `sum` of
`u64`, `sum == a + b` is `Equal(natural(sum), natural_sum(natural(a), natural(b)))`, which is what
`Is(.Sum, sum, a, b)` says; and with `i: i64` and `u: u64`, `i < u` is
`IntegerLess(integer(i), integer(u))`. Two words of two types are each read alone, and
neither is checked against the type of the other. Two words of one type are
compared as that type: the proposition of the order of words, above. A signed
word where a `Natural` is declared is a type error, since `natural` reads
unsigned words only. `Part` meets no other number, and a float is never read
as a number: a float beside a value of another type is a type error.

**The open binder.** Two arguments that meet in one binder whose type is
still open meet by the same rule, whichever comes first. With `len: u64`
and `Same = function (T: Type = _, a: T, b: T) -> proposition Type { Equal(a, b)
}`, both `Same(len, length(items))` and `Same(length(items), len)` take `T =
Natural` and read `len` by `natural`. The checker gathers the arguments that
meet in an open binder before it checks any of them against it, and solves
the binder from all of them: a word beside a `Natural` is a `Natural`, beside an
`Integer` an `Integer`. This holds where nothing runs. In code that runs two
types stay a type error, since an instruction takes one width.

Two operands that nothing gives a type, two literals, are numbers decided at
the end of the definition, as section 2.11 says: `2 < 3` where a sort is
expected is `NaturalLess(2, 3)`, `-1 < 2` is `IntegerLess(-1, 2)`, and `1/2
+ 1/3 < p` with `p: Part` is `PartLess(part_sum(1/2, 1/3), p)`. In code that
runs two literals stay LUS2002.

**Deciding a proposition.** `decide(P)` is a form of the checker with a fixed
table, as an operator is. `P` is read where a sort is expected, so a
comparison in it is its proposition. The checker reads the head of `P` before
each step of computing it, as 3.1 reads a goal, and stops at the first row
that matches, in the order of the table:

| Proposition | Call |
|---|---|
| `Equal(address(at = a), address(at = b))` of two `Pointer(T)` | `decide_address_equal` of `memory.lus` |
| `Not(Equal(address(at = a), address(at = b)))` | `decide_address_not_equal` of `memory.lus` |
| `MachineIntegerLess(a, b)`, `MachineIntegerLessOrEqual(a, b)` of two integers of one type | `decide_machine_integer_less`, `decide_machine_integer_less_or_equal` of `machine.lus` |
| `Equal(a, b)` of two integers of one type | `decide_machine_integer_equal` of `machine.lus` |
| `Not(Equal(a, b))` of two integers of one type | `decide_machine_integer_not_equal` of `machine.lus` |
| `Before(a, b)`, `BeforeOrSame(a, b)`, `Same(a, b)` of two floats of one type | `decide_before`, `decide_before_or_same`, `decide_same` of `floats.lus` |
| `Not(Same(a, b))` of two floats of one type | `decide_not_same` of `floats.lus` |
| `NaturalLess(a, b)`, `NaturalLessOrEqual(a, b)`, `Equal(a, b)` of two `Natural` | `decide_natural_less`, `decide_natural_less_or_equal`, `decide_natural_equal` of the prelude |
| `IntegerLess(a, b)`, `IntegerLessOrEqual(a, b)`, `Equal(a, b)` of two `Integer` | `decide_integer_less`, `decide_integer_less_or_equal`, `decide_integer_equal` of the prelude |
| `PartLess(a, b)`, `PartLessOrEqual(a, b)`, `Equal(a, b)` of two parts | `decide_part_less`, `decide_part_less_or_equal`, `decide_part_equal` of `memory.lus` |
| `Not(Q)`, of any other `Q` of this table, a `Not` of a row included | `decide_not` of the prelude on the decision of `Q`, its two cases swapped |

Each entry is `function (a: T, b: T) -> Decision(…)`, its binders named `a`
and `b`, and is private to its module. At the integer types, floats and
addresses it is an `external`, one instruction, and a `Not` of a row is the
inverse instruction where the table has one. At `Natural`, `Integer` and
`Part` it is a ghost function by recursion, since nothing of those runs. The
operands are bound left to right in front of the statement where a
statement can bind them, and the form is the call in place elsewhere, as an
operator is (**Hoisting**, below). So `Not(Not(Q))` of a row is decided:
`decide_not` of `decide_not` of the row's call.

The value is that call, and its type is `Decision(P)` with `P` as written:
where `in_range(i, count)` unfolds to `i < count`, `decide(in_range(i,
count))` gives what a binding of `in_range(i, count)` needs. The kernel sees
only the call. A program writes the form where no operator serves: with `a`
and `b` of `u64`, `decide(Not(a < b))` decides `Not(MachineIntegerLess(a,
b))`, where `a >= b` gives `MachineIntegerLessOrEqual(b, a)`, and with `p`
and `q` of `Pointer(T)`, `p == q` is the row of addresses. A proposition that
reaches no entry is LUS2001: `decide(Equal(f, g))` of two functions. A
definition named `decide` in scope is called as it is, and the form is not
used.

**The `.No` of a comparison.** The `.No` branch of `a != b` gives
`Not(Not(Equal(a, b)))`, and the `.No` of `decide(Not(Q))` gives
`Not(Not(Q))`. For every proposition `Q` of the table above, floats
included, the checker and the kernel read `Not(Not(Q))` in scope as `Q`, so
that branch keeps its fact. Each such `Q` is decidable, so the step is
sound. Over `Natural`, `Integer` and parts 3.1 reads it so. Elsewhere a hole
whose goal is `Q`, with `twice: Not(Not(Q))` in scope, is decided by the
term `decided_is_double_negation(d, twice, P = Q)` of the
prelude, `d` the call of the row of `Q`: `function (P: proposition Type = _,
decision: Decision(P), twice: Not(Not(P))) -> P`, which gives the proof of
`.Yes` and refutes `.No` by `twice`. Conversion does not take `Not(Not(Q))`
for `Q`: a `match` on the proof would then stop at a function.

**Numbers.** Where a `Natural` or an `Integer` is expected, `+`, `-`, `*`, `/` and
`%` are the functions of those numbers, with no width: `natural_sum`, `natural_difference`,
`natural_product`, `natural_quotient` and `natural_remainder` of `Natural`, and `integer_sum`, `integer_difference`,
`integer_product`, `integer_quotient` and `integer_remainder` of `Integer`, all of the prelude.
What is expected of the operator reaches its operands, through operators of
arithmetic. Where nothing is expected, an operand of type `Natural` or `Integer`, or
a constructor of one, `.Successor(n)` or `.NonNegative(n)`, makes the operator that
number's, and an operand of a machine type then makes it the machine's. Such
an operator is erased: a value of `Natural` and of `Integer` is never in the
program.

A value of a machine type where a `Natural` is expected is read by `natural`, and
where an `Integer` is expected by `integer`, wherever it stands: an operand, an
argument whose binder is of `Natural` or of `Integer`, the length of an `Array`, the
count of `[v; n]`, the value of a binding declared `Natural`. With `capacity: u64`,
`Pointer(Array(T, capacity))` is `Pointer(Array(T, natural(capacity)))`. `natural` takes an unsigned
type alone, so a value of a signed type where a `Natural` is expected is
LUS2001; `integer` takes either sign.

`-` on `Natural` owes `b <= a`, as `-` on an unsigned type does, and
`natural_difference(a, b, fits)` keeps that proof in its term. `/` and `%` owe a
divisor that is not zero, `Not(Equal(b, 0))`, on `Natural` and on `Integer`. Each owed
proof is a hole, decided as in 3.1. Nothing else is owed: there is no width.
Each of the five computes as the total function it stands beside, `truncated_difference`,
`natural_total_quotient`, `natural_total_remainder`, `integer_total_quotient` and `integer_total_remainder`, which a program calls by name where
it means the total one: `truncated_difference(a, b)` is `0` where `b` is above `a`.

```
// joined: Pointer(Array(T, count + { capacity - count })), capacity_ok: count <= capacity, with count and capacity of u64
buffer: Pointer(Array(T, capacity)) = joined;       // the proof of count <= capacity is inside `-`
n = count + 1;                             // runs: a u64 sum that owes that it fits
m: Natural = count + 1;                        // erased: the number natural(count) + 1
k: Natural = count;                            // erased: natural(count)
```

**One spelling.** The operator is the one spelling of what it stands for.
Each of these, written by name, is an error, LUS2046, that names the operator
and says what to write:

- `natural_sum`, `natural_product`, `natural_difference`, `natural_quotient`, `natural_remainder`, `integer_sum`, `integer_difference`,
  `integer_product`, `integer_quotient` or `integer_remainder` called on two arguments by
  position, where a `Natural` or an `Integer` is expected or an argument has a type
  of its own: `natural_sum(a, b)` is `a + b`;
- where a type is expected, `NaturalLess`, `NaturalLessOrEqual`, `IntegerLess`, `IntegerLessOrEqual`, `MachineIntegerLess`,
  `MachineIntegerLessOrEqual`, `Before`, `BeforeOrSame`, `PartLess`, `PartLessOrEqual`, `Same` or `Equal`
  called on two arguments by position, one of which has a type of its own,
  but `Equal` of two floats or of two addresses, whose `==` is another proposition;
  and `Not` of such a call of `Equal` or of `Same`, which is `!=`.

  A word that the binder of a number reads by `natural` or `integer` is written so
  in the operator, where no number is expected of it and no other operand
  is a number by its own type, or, in a proposition, an operator of arithmetic:
  with `x: u64`, `NaturalLess(x, 10)` is `natural(x) < 10`, since `x < 10` is the order of
  words, and `natural_sum(x, n)` of `n: Natural` is `x + n`;
- `natural(x)` or `integer(x)`, of an `x` that is no operator, as an operand that the
  operator reads by `natural` or `integer` anyway: where a number is expected of the
  operator, where the other operand is a `Natural` or an `Integer` by its own type,
  and, in a proposition, where the other operand is an operator of arithmetic. So
  `natural(i) < n` with `n: Natural` is `i < n`, and `natural(x) == natural(y)` stays, since
  `x == y` is the proposition on two words;
- `natural(x)` or `integer(x)`, of an `x` that has a type of its own, where a `Natural`
  or an `Integer` is expected, which reads `x` so anyway: `Array(T, natural(capacity))` is
  `Array(T, capacity)`.

The definitions of each number are private to its module (above), so these
are met inside the library. A program meets the ones that follow. Where the
table of instances fills the instance (section 4.7), each of these is
LUS2046 too:

- `Less`, `LessOrEqual`, `sum`, `difference`, `product`, `quotient` or
  `remainder` of the prelude called with its operands, where an operator
  makes the same term: with `a` and `b` of `u64`, `Less(a, b)` is `a < b`,
  `sum(a, b)` is `a + b`. The table fills at a number whose keys are open
  too, so at `MachineInteger(sign, width)` `Less(a, b)` is `a < b`. In a body
  generic over `T` the table fills nothing and nothing searches, so `Less(a,
  b)` there is no second spelling, but its instance is not found, LUS2002:
  the body reads the instance it holds by its field, `order.Less(a, b)`
  (below);
- `decide(P)` where `P` is the proposition of an operator: `decide(Less(a,
  b))` and `decide(a < b)` are `a < b`. A proposition no operator writes is
  decided by the form: `decide(Not(a < b))` stays;
- an instance of the table written at a call, or one that converts to it.
  At `Less` and the other functions of one operation the error names the
  operator: `Less(a, b, order = order_of_natural)` is `a < b`. At any other
  call it says to leave the instance out: `minimum(a = x, b = y,
  decidable_order = decidable_order_of_machine_integer(.Unsigned, .Bits64))`
  is `minimum(a = x, b = y)`. Any other instance at a number is legal: with
  `items` of `u64`, `sort(items, decidable_order = decidable_orders.reversed())`
  sorts down;
- an instance the program passes, written at a function of one operation:
  `Less(a, b, order = order)` is `order.Less(a, b)`, the field of the
  instance;
- a lambda that applies an operator to its binders in their order, where a
  function of the prelude has the type the lambda is checked against:
  `Sorted(function (a, b) { a < b }, items)` is `Sorted(Less, items)`
  (below). `function (a, b) { b < a }` names nothing and stays.

These stay, since no operator writes them: `Equal(a, b)` of two floats or of
two addresses, whose `==` is another proposition; `decide(Not(Less(a, b)))`;
`minimum(a, b)` and `maximum(a, b)`; the tuple pattern of an operator
(below).

An argument has a type of its own where it is no literal, constructor,
list, hole or lambda, and no local whose type is still to be found, as the
parameter of a lambda with none written. The check is on the source, as
written, before anything is filled: a generic body that passes its own
binder on, `minimum(a = x, b = y, decidable_order = decidable_order)`,
writes no instance of the table, whatever `T` becomes. The definition is checked as
the name says, which is what the operator makes, so one run reports every
such call. A definition of the library does not name the operator that
stands for itself: the body of `MachineIntegerLess` writes `natural(a) <
natural(b)`.

**A name standing unapplied.** Where a function is expected, a name of a
function stands without its arguments. Its implicit binders are found from
the expected type, and a binder of a trait of the table is filled, so
`Sorted(Less, items)` with `items: List(u64)`, `Accessible(Less, m)` with `m:
Natural` and `fold(items, sum)` with `items` of `f64` check. The checker makes
it the lambda over the binders of the expected type, `function (a, b) {
Less(T = u64, order = …, a = a, b = b) }`, a call with every argument: no
call is partial. Where the table fills the instance at a number, the name is
the definition that instance holds there, as an operator is: `Accessible(Less,
m)` with `m: Natural` is `Accessible(NaturalLess, m)`, so what reads the
relation by its head, `Accessible` and 3.1, reads the number's own. A binder of the name that the expected type has no binder
for is filled as a binder left out is, and a proposition among them that
nothing fills is refused: `sum` at `u64` owes `Fits` and `Under`, so it fits
`function (a: u64, b: u64, owes: (Fits(.Sum, a, b), Under(.Sum, a, b))) ->
u64` and no function of two `u64`, and there it is LUS2001, which says what
it owes.

**The equation of an operator.** A tuple pattern on an operator of
arithmetic names its result and its equation, as one on a shift does: `(sum
= s, same = e) = a + b;` binds `s` and the equation `e` that a `cast` needs.
The result is named after the operation at every number: `sum`,
`difference`, `product`, `quotient`, `remainder`. `minimum(a, b)` and
`maximum(a, b)` of two integers of one type, where the table fills the
instance, are one `min` or `max` instruction, the externs
`machine_integer_minimum` and `machine_integer_maximum` of `machine.lus`, and
their tuple pattern names `(minimum, same)` and `(maximum, same)`: `(minimum
= m, same = e) = minimum(a, b);`. 3.1 reads the value as `natural_minimum`
or `natural_maximum` of the numbers, and `integer_minimum` or
`integer_maximum` on a signed type.

**Hoisting.** An operator expression is hoisted, left to right, into bindings
in front of the statement it appears in. `mid = lower + { upper - lower } / 2;`
is

```
t1 = upper - lower;                // e1: t1 == truncated_difference(upper, lower)
t2 = t1 / 2;                       // e2: t2 == natural_total_quotient(t1, 2)
mid = lower + t2;                  // e3: mid == lower + t2
```

with fresh names, each binding a call of the extern its operator stands for.
The equations `e1`, `e2`, `e3` cannot be named by the program, but they are in
scope as hypotheses for every later hole. Code that needs an equation by name,
for a `cast` for instance, binds the operator with a tuple pattern (above).

A call that is no term and that stands inside an expression is bound in the
same way and in the same order, left to right with the operators around it
(section 2.7). So a read through an address, which is such a call (section
2.10), may be an operand: `mutable p.x = p.x + 1;` is a read, a sum and a write.

`{ upper - lower }` groups: a block with no statement inside an expression is
transparent, and its operators are hoisted in front of the statement the block
stands in. The body of a function, a lambda, a branch or a loop is a block of
its own: an operator in its last expression is hoisted in front of that
expression, after the block's own statements, so its equations stay in scope
where the names it mentions are: `.Some(value = x) { x + 1 }` binds the sum
inside the branch.

An operator of the machine in an erased position is bound in front of a
statement of that position, a statement of a block there, which is erased
too, so nothing of it runs: `p: ghost u64 = { t: u64 = a + b; t * 2 };`.
Where no such statement stands, in a type, an erased argument or the erased
value of a binding, it is the call of its extern where it stands, erased with
it; its equation is then no hypothesis of the holes after it, and a comparison
is its `Decision`. A proposition and a function of a number are never bound in front:
each stands where it is written, and is erased.

### 2.13 Tuple types

A tuple type is a list of binders in parentheses, one at least. It is how a
function gives back several things, a value, a fact about it and a token:

```
(got: T, same: Equal(.Initialized(got), content), access: Access(at, content, part = part))
```

- **Fields.** A later binder mentions an earlier one bare, as a parameter
  mentions an earlier parameter: `same` mentions `got` above. Names resolve
  lexically, the innermost first, so a field with the name of something outside
  hides it from that point to the end of the tuple. To reach the outer name,
  rename the field. There is no self name. Inside a type everything counts 0,
  so a field used once may be mentioned without being used (rule 1 of 1.3).
- **A result.** After `->` a parenthesized list is a tuple type, whatever its
  first entry, and a bare parameter name in it is a field of that name with the
  parameter's type: `-> (got: T, read)`, `-> (host)` (section 2.5). A tuple
  type has a bare entry nowhere else.
- **Class.** A tuple type has the class its fields give, by the two answers of
  section 1.1, as a `type` with one constructor has (section 2.4). It is used
  once when a field is, and it is in the program when a field is; it has one
  constructor, so it never needs a tag. A tuple of a `u64` and a fact is `free`,
  one that holds a `Thread(R)` is `linear`, one of tokens and facts only is
  `tracked`, and one of facts only is `ghost`. A mark at the head of a binder's
  type holds the tuple at another class (section 1.2): `pair: ghost (got: T, same:
  Equal(got, stored))` only mentions it, and `made: tracked (at: Pointer(T), access:
  Access(at, .Uninitialized))` owns it out of the program. A number is never applied,
  so `ghost (` is a mark and not a call.
- **Values** follow the rule of a call, a tuple type being a callee like any
  other (section 2.3). A field is implicit if and only if it writes `= _` or
  `= e`, a bare entry of a result included, `-> (got: T, read = _)`, and
  every other field is written. A value of a tuple type that is not of class
  `ghost` writes its written fields by name, as a constructor of a type that
  is not `ghost` does; one of a tuple type of class `ghost`, by position. The
  four errors of one spelling and `_` hold as at a call. A body that ends
  with no value leaves every field of its result out, so each is `= _`. A
  tuple value takes its type from the expected type where one exists (a
  result, an argument, a binding with a declared type).
- **Patterns** on a tuple take its fields as section 2.6 says, whatever
  their defaults; `_` there ignores a field.
- **A tuple with no type to take** makes its own from its fields: an exit
  of a loop with no expected type, a binding with no type. Each field is
  written by name, `name = e`, or as a bare local, `served`, which is the
  field of that name. A field's type is the type of its value; a field
  whose value is a local held at `ghost` is declared `ghost`, but where its type
  is of class `ghost` already and the mark says nothing (section 1.2), and any
  other field is unmarked. A state of a loop around the tuple is held at the class of
  its type, or at `ghost` where it is written so, since how the body holds it
  is found only once the body is read; a name bound to another local is
  held as that local is. Where a later field's type names a local that exactly one
  field before it holds as that bare local, the mention is that field: in
  `(after = now, access = a)` with `a: Access(room, now)`, the type is
  `(after: ghost Array(u8, n), access: Access(room, after))`. A local bound to
  a value is that value in a type, and holds no variable. This is the
  pattern fragment of unification (section 2.3): nothing is guessed and
  nothing waits. Two cases are refused, LUS2002 with the type the fields
  would make written out, to declare where the tuple is bound: the same
  local held bare by two fields, which a later type names, and a field
  held as any other expression, its value named in a later type,
  `(bytes = natural(n), cells = cells)` with `cells: Array(u8, natural(n))`.
  Such a tuple has no goal for `_`: a field given `_` is LUS2002, with the
  type the fields would make written out, to declare.
- **A loop's type** is made by an exit whose type names nothing bound
  inside the loop, since a value bound there is out of scope after it. The
  exits are read in order. One whose tuple type names a value bound inside
  the loop, or whose fields give no type, is left out; the first other one
  makes the type, and the loop is read again against it, which checks the
  ones left out. In a loop on `i` whose branch binds `pair: (n: u64, fits:
  Less(n, 10))`, the exit `(at = pair.n, below = pair.fits)` is left out,
  `(at = i, below = small)` makes `(at: u64, below: MachineIntegerLess(at, 10))`, and the
  first exit meets it. When every exit is left out, the first one's error
  is given, LUS2002, with the type it makes written out, to declare where
  the loop is bound. A type written out checks as it is written: a later
  field's type names an earlier field where it names the value that field
  holds, and a local bound inside the loop that no field holds is added to
  the tuple, first, as a field of its own name, which the type then names.
- **A default** on a field is the default of a parameter (section 2.3):
  `(count: u64, fuel: Accessible(NaturalLess, natural(count)) = every_natural_is_accessible())`.
- **Equality is structural**: the same types in the same order, with the same
  marks, up to renaming of fields. A default, `= _` included, is no part of
  the type, as it is no part of a function type (section 2.3): what a value
  leaves out is read off the type it is checked against. Field names still
  serve for paths, `result.got`, with the rules of 2.10.
- **Not a resource.** Anyone can build a tuple. A resource stays a `type` with
  a private constructor (section 4.1); a tuple only carries resources.
- **Layout.** The fields in the program, in order. Fields held at `ghost` or
  `tracked` are gone, so `(got: u64, same: ..., access: ...)` is one register.
- **One field.** `(x: T)` is a tuple type of one field. It has the layout of
  `x`, and it is a type of its own: `(x: T)` is not `T`, and one where the
  other is expected is a type error whose message says to write `(x = e)` or
  `r.x`. A generator of tuple types gives `Unit` for a list of none: `()` does
  not exist.
- **A some-type** is a tuple type: the parameters left out, in the order of the
  declaration, then the value, in a field named `self` (section 2.3). That
  field is what tells a some-type from another tuple type. Packing a value is
  building that tuple, and a path, a pattern or a constructor that goes through
  to the value is a projection of it. The core has no other form for it
  (section 5).

Whether a parenthesized list is a tuple type, a tuple value or a pattern is
read off its tokens, by the rule of `(` in section 2.1.

**One entry.** A tuple pattern of one entry is `(name)` or `(name = pattern)`.
It binds the field of that name, in a tuple of one field or in a longer tuple,
whose other fields are left out by the rules of section 2.6: `(got) =
vec.get(vector, index = mid);` binds `got`, and `same` and `read` are left out.
A tuple with no field of that name is the error that gives the closest field
(LUS2011). `x = e;` with no parentheses binds the whole value. A tuple value of
one written entry is `(name = e)`, on a tuple of class `ghost` too: it is the whole
of a tuple of one field, or one entry of a longer tuple whose other fields are
found. Where a tuple type with a field `name` is expected, `(name)` is that
tuple with the field `name` given the variable `name`: `(element)` as the value
of a body whose result is `(element: Pointer(T), ...)`. `(name = name)` written out
is the error "write `(name)`". Any other `(e)` in a value is the grouping error
of section 2.1, since there a block groups; nothing groups in a pattern, where
only a bare name is one bare entry. `(name)` in a value where no tuple type
with a field `name` is expected is that grouping error too. Only the expected
type tells it from the tuple, so the checker reports it, under the code of the
syntax error (LUS0001).

A tuple type where a value is expected is an error that says "a tuple value
writes a field as `name = value`" (LUS2023). A tuple value where a type
is expected, `(u64, u64)`, is an error that says "a tuple type names its
fields: `(a: u64, b: u64)`" (LUS2036). A bare entry of a result that names no
parameter is the same error (section 2.1).

A tuple pattern on a module takes names from it, every field named, in any
order (section 2.9).

### 2.14 `loop`

```
loop (lower: u64 = 0, upper = count, upper_ok: upper <= length(items)) {
    .Yes = lower < upper else {
        .No { .None }
    };
    mid = lower + { upper - lower } / 2;
    ...
    match ord.less(a = key, b = probe) {
        .Yes { self(lower, upper = mid) }
        .No { self(lower = mid + 1, upper) }
    }
}
```

A `loop` is a function called where it is written. Its parameters are the
state, and a call to `self` is the back edge. `self` is the innermost `loop` or
`function`. The optional name after `loop` is a label, for a nested loop that
has to reach this one (section 2.2).

- **State.** A state is a parameter of the loop, and its `=` is where it
  starts. It is held at the class of its type, as every binder is (section
  1.1), and takes a mark as one does (section 1.2). A type may mention the
  states before it, so the list is a telescope, and the types together are the
  loop invariant. A state is written in one of four forms:
  - `name`: it starts from the variable of the same name, with its type:
    `vector` is `vector = vector`;
  - `name: T`: the same with its type declared, where a variable of that name
    is in scope, whatever the class of the state. Where there is none, a
    state declared `ghost` is found by the checker at the entry and at every
    `self`, which may leave it out: `upper_ok` above is one, an invariant with
    no start value. A state declared `tracked` is then found by the search at
    the entry and at every `self` (section 4.6): a token with no start value.
    A state declared `linear` or `free` always has a variable or a start value;
  - `name = e`: it starts at `e`, with the type of `e` as it stands;
  - `name: T = e`: it starts at `e`, at the type `T`.
- **Start values.** The states before a state are in scope in its start value,
  as variables, and hide the names outside. A state's own name in its start
  value is the outer one, so `vector` is still `vector = vector`. The type of a
  state is the type of its start value under those variables, and the entry
  checks it at the start values: `fuel = every_natural_is_accessible(n = truncated_difference(natural(count), natural(i)))`
  mentions the state `i`.
- **What may be left out.** Write the type when it mentions another state
  (`upper_ok` speaks of `upper`, not of `count`) and when `e` is a literal. A
  type that was left out and turns out too narrow is never unsound: the first
  call that does not fit is a type error.
- **The result.** A `loop` writes no result type. Its result is the expected
  type, the same at every turn: an exit gives a value of that type, and `self`
  gives what the next turn gives. With no expected type the result is an
  unknown made outside the loop, as for a `match` (section 2.6), and a binding
  with a type gives one where it is needed: `index: u64 = loop (...) { ... };`.
  Where no value is expected, every exit of the loop has none, and the loop is
  a statement. What the result depends on from turn to turn is a state declared
  `ghost` with no start value. At an exit the value of the loop is made first. A
  `tracked` field and an erased field of it are found there, as those of the
  result of a function are (section 2.5): a `tracked` field among the tokens
  in scope, the captured ones included.
- **Continue and exit.** A call to `self` gives a new value to every state and
  jumps to the top. A loop is a counted callee wherever it stands (section
  2.3): a state declared `linear` or `free` is written by name at every `self`,
  `self(lower = mid + 1, upper)`, a `tracked` state is found, or given as `name
  = e`, and a state declared `ghost` is left out and found, or given as `name = e`.
  A state's `=` is where it starts, and no default, so its class says what
  `self` leaves out; the errors of one spelling hold all the same: a state
  that `self` gives what the checker finds there is LUS2052 (section 2.3).
  Any other value in tail position leaves the loop and is the value of the
  loop. There is no `break` and no `continue`: a binding with exits (section
  2.7) leaves early, and `a && b` of C, where `b` needs the proof of `a`, is
  two of them in a row. Several values leave as a tuple. A loop with no exit
  has the type that is expected, whatever it is, since no value ever has to fit
  it. It agrees with any tokens too, as a `match` with no branch does (section
  2.6): control never gets past it, so no token has to leave it. With no
  expected type, the error is "cannot infer". An exit whose value is an
  `Exited`, or holds one, gives no captured token and no hidden state beside
  its value: control never gets there (section 2.6).
- **Tail position.** A loop's `self`, or a loop's label, may be called in tail
  position only, and anywhere else it is an error (LUS5002). It is not a value:
  it cannot be passed or stored. The tail positions of a block are its last
  expression, or its last statement when the block has no value, the branches
  after `else` of any binding with exits in it, and, when the last one is a
  `match`, a block or a `loop`, the tail positions of each branch body, of that
  block, or of that loop's body. An argument is never in tail position, and
  neither is the body of a lambda. An operator inside the call is hoisted in
  front of it (section 2.12) and does not move it. No destructor runs after a
  call, and the cell of every local with an address of the block has ended
  before it (section 2.10), so a call in tail position is always a real tail
  call.
- **Nested loops.** A loop that is the last statement of another loop's body
  may call the outer loop's label in its own tail positions. That call gives
  every state of the outer loop a value by name and jumps to the outer head, as
  `self` does for the inner one. For the inner loop it is an exit; for the
  outer one it is a call to its name and owes what a `self` of the outer loop
  owes. An inner loop bound to a name, `row = loop (...) { ... };`, is not in
  tail position and cannot jump.
- **Capture.** The body runs many times, so it captures what does not change:
  the variables of the enclosing scope held at `free` or `ghost` (`items`, `key`), and
  the tokens in scope. What is used once in the program is a state.
- **Tokens.** A token from outside that is no state is captured, and the body
  may use it: read through an access, allocate with the `Heap`, stop the
  program with the `Host`. At every `self` it has the type it had at the entry: it is asked
  there, as a call asks a found binder. At an exit the value of the loop is
  made first, and may take a captured token as a `tracked` field of it, or
  as several where the checker splits it by part for them (section 4.6). A
  captured token that the value does not take has there the type it had at
  the entry, and is asked the same way. Every exit takes the same captured
  tokens. A token that the body leaves with another type is the error "carry
  it as a state" (LUS4023). A token that changes is a state: a `tracked` state
  with no start value, found at the entry and at every `self`. A state is
  taken, as a parameter is. It leaves the loop only in the loop's value,
  but for the `Host` (below).
- **Effects.** A body that does an effect changes the trace of the `Host`
  at every turn (section 4.2), so the `Host` is a state, with what the turns
  did as a state before it: `ran: List(Event) = .Nil, host:
  Host(append(ran, done))`, where `done` is the trace where the loop starts.
  `ran` is found at each `self`, as an erased state is: what the `Host` in
  scope there has in front of `done`. At an exit where the value of the loop
  takes the `Host`, what the loop did is `ran` and what the last turn did in
  front of it. A loop that carries the `Host` as a state and is not the end
  of its body gives the `Host` back beside its value at every exit, at the
  trace the loop started from, behind what the loop did, which is a field of
  its value. A loop whose value takes the `Host` gives nothing back beside
  it.
- **Writes.** A write in the body through an address changes the content of an
  access. So does `mutable x = e;` on a local with an address from outside (section
  2.10). That access is then a state, whose type says what the cell holds at
  each turn. `mutable x = e;` in the body on any other local from outside is a
  rebinding that the next turn would not see, and is the same error: the value
  that changes is a state, and what the loop computes comes out in its value.
- **Locals of the body.** A local bound in the body is new at every turn. A
  state whose `.pointer` is taken is a local with an address for the turn. The cell
  of a local with an address ends at the `}` of the body at every turn, before
  the `self` (section 2.10), so no access to it is a state.

An array filled by a loop carries the access to it as a state, whose content
says how far it is filled:

```lus
(Pointer, Access) = std.memory;

fill = function (n: Natural, buffer: Pointer(Array(u64, n)), access: Access(buffer, [.Uninitialized; n]),
                 count: u64, same: count == n, value: u64)
    -> (access: Access(buffer, [value; n])) {
    loop (
        i: u64 = 0,
        i_ok: i <= n,
        access: Access(buffer, append([Content.Initialized(value); i], [.Uninitialized; truncated_difference(n, i)])),
    ) {
        .Yes = i < count else {
            .No {
                // i is n: no empty cell is left
                full = filled_prefix_without_spare_is_full(value, _, _, k = i, n = n, spare = truncated_difference(n, i));
                (access)
            }
        };
        mutable buffer[i] = value;
        next = i + 1;
        step = writing_next_cell_grows_filled_prefix(value, _, _, k = i, next, spare = truncated_difference(n, i), rest = truncated_difference(n, next));
        self(i = next)                 // `access` is found, with the content `step` names
    }
};
```

The state `access` is found at the entry, where its content is proved to be the
`[.Uninitialized; n]` of the access in scope, and at the `self`, where `writing_next_cell_grows_filled_prefix` of
the prelude says that the content the write left is the one the state asks.
At the exit it is the field `access` of the result of `fill`, which is the
expected type of the loop, and `filled_prefix_without_spare_is_full` says that the content is
`[value; n]` once no empty cell is left. The `_` of each are decided where
the search needs them (section 3.1, "When").

An invariant is a state declared `ghost` with no start value, and the result type
may depend on the states through it:

```
// Seq(T, n): a list of length n, spec data
filled: Seq(T, m) = loop (k: Natural = m, j: Natural, accessible: Seq(T, j) = .Nil, invariant_holds: k + j == m) {
    match k {
        .Zero { accessible }                                           // invariant_holds is Equal(j, m) here: 3.4 casts accessible
        .Successor(rest) { self(k = rest, accessible = .Prepend(item, accessible)) }  // j by unification, invariant_holds by 3.1
    }
};
```

`j` is found at the entry from `.Nil` and at each `self` from the type of
`accessible`. `invariant_holds` is proved at the entry, `natural_sum(m, 0) = m`, and at each `self` from
the `invariant_holds` before it. At the exit it is the equation the cast of 3.4 uses.

A nested loop continues the outer one by its label, and an `unbounded` loop may
still leave:

```
found: Option((row: u64, col: u64)) = loop rows (i: u64 = 0) {
    .Yes = i < n else { .No { .None } };
    loop (j: u64 = 0) {
        .Yes = j < m else { .No { rows(i = i + 1) } };    // continues the outer loop
        match cell(i, j) == 0 {
            .Yes { .Some(value = (row = i, col = j)) }    // leaves both
            .No { self(j = j + 1) }                       // next column
        }
    }
};

serve = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) {
    loop (ran: List(Event) = .Nil, host: Host(append(ran, done))) unbounded {
        .Some(value = command) = poll().got else { .None { self() } };   // the Host is found, and comes back
        match command {
            .Stop { }
            _ { self() }                                  // Command has more than two constructors
        }
    }
};
```

In `serve` the `Host` is a state: `poll` takes it and gives it back with
what it did in front, so it is not at every `self` what it was at the entry.
`ran` is found at each `self`, what the turns so far did. The loop is the
last expression of `serve`, so its value is the result `(host: Host(append(_,
done)))`: at the exit that value takes the `Host`, once, and its `_` is
what the last `poll` did in front of `ran`.

**How it ends.** A `loop` that says `unbounded` owes nothing. A `function`
with a body, or a `loop` that says nothing, that calls itself is accepted by
the first of these that holds:

1. **Structural.** The checker takes the first parameter, in order, for
   which every self call passes a piece (section 2.8). A parameter or state
   `fuel: Accessible(less, x)` is a parameter like any other, and
   `fuel.below(p)` is a piece of it. So a loop over a list is structural on
   the list, and a loop over any well-founded order is structural on its
   fuel.
2. **Inferred measure.** Otherwise the checker tries a fixed list, in this
   order, and takes the first one that goes down at every self call:
   `truncated_difference(natural(b), natural(a))` for each test `a < b` in the body with a side that
   leaves; `natural(x)` for each state or parameter of an unsigned type; `x`
   for each `Natural` one; `length(x)` for each `List` one. The fuel is then
   made by the translation below. The list is finite and each check is
   decided, so this is a hole like any other. A candidate whose decrease a
   limit of the checker kept from being decided is not ruled out (section
   3.1): where no candidate goes down and one stopped at a limit, the error
   is the LUS9002 of that one. It is tried for one function or one loop: a cycle of two or more forward-declared functions that no
   parameter proves writes its fuel.
3. **Error.** "Cannot prove that it ends" (LUS5005): what was tried, the
   counterexample of the best candidate, and the two ways out, a written
   `fuel` or `unbounded` on a loop. With `self(lower = mid, upper)` in
   place of `mid + 1` above, the counterexample is `lower = 0, upper = 1`.

The fuel the checker finds is erased, so which measure it found changes
nothing that runs. The measure on entry is also a bound on the number of
turns.

A written fuel is a state or a parameter. It starts from `every_natural_is_accessible` with the
measure, `fuel = every_natural_is_accessible(n = length(rest))` in a loop head and
`fuel: Accessible(NaturalLess, m) = every_natural_is_accessible()` in a parameter list (section 2.8), and
every `self` writes it:

```
loop (node, rest, fuel = every_natural_is_accessible(n = length(rest))) {
    ...
    self(node = next, rest = tail, fuel = fuel.below(shorter(tail)))
}
```

Write the fuel when the bound on the turns should be read in the source,
when the measure is not in the list above, when the proof that it goes down
is a lemma and not arithmetic, or when the order is not `NaturalLess` on `Natural`.

**`unbounded`** has no measure and owes nothing. It stands on a `loop` only,
after the state list. It is for a loop with no proof that it ends: a
server, or a loop that waits for a command to stop. It may still leave. It
makes the definition around it one that may not end (section 2.8).

**The translation.** `loop` adds nothing to the core. With `m` the measure
the checker found,

```
loop (x1: T1 = e1, ..., xn: Tn = en) { body }
```

is the function

```
function (x1: T1, ..., xn: Tn, fuel: Accessible(NaturalLess, m)) -> R {
    body
}
```

with `R` the result of the loop, applied to the start values and
`every_natural_is_accessible()`, where every `self(a1, ..., an)` in `body` is
`self(a1, ..., an, fuel = fuel.below(_))`. The body takes the fuel apart
before it runs, `.Accessible(below) = fuel;`, and `fuel.below` reads that `below`:
a call of the function computes only when its fuel is a constructor, as a
`match` does (section 2.8). A `function` whose measure the
checker found is the same translation, on an inner function that the
declared one calls with `every_natural_is_accessible()`, so its callers see the declared
parameters. An `unbounded` loop is the same without `fuel`, and it is the
one recursion the core takes on trust not to be structural. A token the
body captures is one more parameter of that function. One that the value of
the loop takes is a field of `R`. Any other is given back beside `R`, as it
was taken.

### 2.15 Constants and keys

`constant e` says the checker computes `e`, and nothing more. `constant T`, with `T`
a type, is the type of a `T` the checker computed. A key, `name: constant T`, is
given such a value at every call, and the definition is compiled once per
value. A function whose result is `constant U` runs in the checker at every call.
`ghost` does not change: it says what is not in the program, and an erased value
may depend on the input (section 1.1).

**Grammar.** `constant` is a prefix of an expression, last in the order of
prefixes, tighter than an operator and looser than an application (section
2.1): `constant { f(x) + y }` covers the sum. Before a type it is the type of its
computed values, and before any other expression it computes it. The two never
meet, since a type is never computed: a term of class `ghost` is the checker's
already (below). `constant Type` is `Type`. The type `constant T` stands at the head
of the type of a binder, where it makes the binder a key or, in a function the
checker runs, a binder of that function; and at the head of a result, where it
makes the function one the checker runs. Anywhere else it is an error
(LUS2018), as a mark is only at the head (section 1.2).

**One modality.** `constant e` has the type `constant T` when `e` has the type `T`,
and a value form of `T` fits `constant T` too. A value of `constant T` stands
wherever a `T` is expected, and the code receives its value form: a key is
compared, `n == 0`, as any `u64` is. A `T` never stands where a `constant T` is
expected unless the checker computes it: a term that mentions a variable of the
program there is LUS2030. So what the checker computed may reach the program
that runs, and what the program computes never reaches the checker.

**Value forms, and what is closed.** A **value form** is a literal, a float
literal, `from_bits` of an integer literal or the field `x` of it (section
2.11), a vector literal of integer literals (below), a string, a
constructor or a tuple applied to value forms with its erased fields dropped,
an array literal `[a, b]` or `[e; n]` of value forms, which is the value form
of an `Array(T, n)` and its only one (section 2.10), a
lambda (it captures erased variables only, section 2.5), the name of a
function, a type (`Type`, a `type`, a function type, a tuple type), a declared
value in the program, the name of a cell of static memory, `.pointer` of a constant
(below), or the address of a field or of an element at a closed index inside
one of those three: `UART0`, a `Pointer(u64)`, is an address constant the linker
resolves, as in C. `BLOCK.status.pointer`, `cell.left.pointer`, `pair.right.pointer` and
`table[3].pointer` are such addresses: a symbol and a constant offset. A closed
index is a number the checker knows, inside the array, as `index` owes
(section 2.10). The address is then `at_cell(table.pointer, 3)`
itself: no call of `index` is made, nothing is bound and nothing runs. Two
mentions of one such address are one address by computation.

A vector literal whose items are all closed is a value form, a vector
constant, as a float literal is one. Its value form is read as it is written:
`splat(sign, width, lanes, x).v`, and `insert(sign, width, lanes, v, i, x,
inside).result` with `v` a value form of the same keys, where the keys are
constructors, each `x` is an integer literal of the lane type, `i` is a
`u64` literal below the count and `inside` is any proof. A literal of
integer literals is that term (section 2.10), and a call the program writes
of that form is the same term. A literal whose items are closed but not all
literals computes to it: `constant`, a key and a top-level definition of a
vector type take it, so `ones: u32x4 = [1, 1, 1, 1];` is a constant, and in
code that runs `[n + 1, 2, 3, 4]`, with `n` a key, is a closed computation
(below). On closed operands `splat` and `insert` are no externs with no
equation: each gives a value form, as `from_bits` does. Code that runs
receives a vector constant as one constant vector, and `.pointer` of a constant
of a vector type is the address of that vector in read-only static data. A
literal with an item that is not closed is the calls of `splat` and
`insert`, which run where they are written (section 2.10), so `v: u32x4 =
[x, 20, 30, 40];` writes no `const`.

A lambda is code. Two lambdas made from one lambda of the source are one
value when what they captured is one; their bodies are not run to compare
them, since a call in a body that is no term gives a new value at each run
(section 1.3). So a call of a function the checker runs, at value forms,
whose value holds a lambda whose body runs an action, is its own value
form: it stands for what it computes, and is read as that. The machine of
an async function at its keys, `identifier(T = u64)`, is one (section 2.5).

A term is **closed** when it mentions no variable of the program: a parameter,
a loop state, or a name bound by a binding or a pattern, held at `linear` or `free`. A
variable held at `ghost` is not one, so a record of lambdas built from erased
arguments only is closed, and its lambdas are code addresses. A token has no
value form, so a term that mentions one is not closed. Top-level names are not
variables. A binding is transparent (section 2.7), so a name bound to a closed
term is closed, and a pattern on a closed value form binds closed names; a name
bound to a call that is no term is a new value, and is not closed, and neither
is a field read off it. A key is not a variable of the program, and neither is
any other binder of type `constant T`, nor a binder the type of its function
calls through (rule 6 of 1.3): each call gives it what may stand in that type.

A block is read once, as typing reads it (section 2.7). Each name is in scope
from its binding on: the name of a new value as a variable, and any other name
as its value. What is closed in the rest of the block, and the type and the
class of the rest of the block, are read with the names so.

`constant e` normalizes `e`. When the normal form is a value form, that is the
value of `constant e`, of the type of `e`. A value form that is an array
literal is of that type by its items, each of the element type: its length
is the length of the value `e` computes, and where only 3.1 decides that
length, `e` holds the cast that proves it (section 3.4), so `[5, 6]` given
to `table: constant Array(u32, n)` under `Equal(n, 2)` is its value form.
Otherwise it is an error that names the head that stopped
it (LUS2029): "stuck at `input`, a parameter", "stuck at `puts`, an extern with
no equation", "stuck at `spin`, which may not end", and an operation whose
operands do not meet what it owes, "stuck at `machine_integer_sum`, whose result does not
fit", "stuck at `machine_integer_quotient`, whose divisor is zero". That is the one error: the
hole of the operation, which would show the same fault with the same numbers,
is not reported beside it. The evaluation has a limit
of 10,000,000 steps, and a `constant` cut short there is a limit of the compiler,
not of the language (LUS9005). The checker and the kernel that checks it
again (LUS7001) count the same steps. One step is each of these:

- a function or a loop called on its arguments, a global unfolded, a `match`
  that takes a branch, a projection;
- a call of an `external` that has an equation there: an operation of
  `machine.lus` or of `floats.lus` on its literals, `splat` and `insert` of
  `simd.lus` that give a value form, `checker_heap`,
  `close_checker_heap`, an
  allocator, `deallocate`, `index`, `slice`, `move_array`, and a read or a write
  of a cell. An allocation of empty cells builds no value, so it is that one
  step;
- each cell of an array that `[a, b, c]` or `[e; n]` builds, and each cell of
  an array that a read or a write moves: the array read or written whole, or
  the element at an index when it is an array. In an array of arrays each
  cell of each element counts too. Each cell that `move_array` moves is one
  step, whatever it holds: its content moves as it is, and is not read;
- the cell of a local made, and the same cell ended.

Nothing else is a step: building a constructor or a tuple, binding a value,
reading a variable, a call of a tracked function, which runs nothing, and a
field of a token or of what a tracked function gives, which is a token. A
call that is no term runs where it is written, in the order of its block,
whatever its binder, a binder at `ghost` too, so its steps are counted there. The
checker's memory (below) is bounded as well: a `constant` that asks for more is
cut short the same way.

**In code that runs.** A value of `constant T` that code that runs receives is
materialized, and the code receives the value form:

- Class `free`: an immediate at each mention. A record of `free` fields is its fields
  as immediates, and a function is its code address. A `constant` of more than a
  few words, a table, is copied at each mention. To read it in place the
  program takes its address, `table.pointer` (below).
- Class `linear`: a fresh value at each mention, used once as any value of class `linear`
  is. It is always a constructor with no token inside, because a token has no
  value form. A constructor of a `tracked type` is a token, with fields or with
  none: an empty `Stack` holds the `.Nil` of `Holds` (`chain.lus`), so it is no
  constant, under `constant` or as a key (LUS2035). The program calls
  `chain.empty()` where it needs one.
- Class `ghost`: nothing in the program, but the value is closed, so a type stuck
  on it has a layout, and a `match` on it in code that runs is decided.

A materialized value is copied into every place it stands, so it holds no token
and no address of the checker's memory (below). One that does is LUS2035. So a
key is never a token. Inside what the checker runs nothing is materialized, and
a value of `constant T` is used at its class like any value.

**The address of a constant.** `.pointer` of a constant is the address of its value
in read-only static data: `table.pointer` with `table = constant crc_table(poly =
3988292384);` is a `Pointer(Array(u64, 256))`. A constant is a top-level definition
that is a value in the program, a key, or a local of type `constant T`. The
address comes with its `Frozen`: the fact `Frozen(table.pointer, .Initialized(table))`
holds wherever the address is made, so the value is read through the address
and never written or freed (section 4.6). The address of a key or of a local
constant carries the type of the constant beside the value, and the value is
checked against it: the value form of an array is a list literal, whose own
type is a `List`, and it fits `Array(T, n)` when its length is `n` (section
2.10). The value goes into static data once, and
every value form is emitted there. Two constants with equal values may share
an address: nothing follows from the addresses of two constants being equal or
apart. `.pointer` of a constant is a value form, and it
makes no cell in the frame: a constant is no local with an address (section
2.10).

The address of a field of a constant, `pair.right.pointer`, and of an element of
it at a closed index, `table[3].pointer`, is made with the `Frozen` of the
constant too, and is read through it (section 4.6). A top-level definition
whose value is the address of a constant, or an address inside one, `entry
= table[3].ref;`, gives that `Frozen` at each mention in a body: a mention
is its value form, so the address is made there.

An element of a constant, `table[i]`, is read in place, in code that runs:
it is the cell at `i` of the value in static data, read through the `Frozen`
of the constant as `p = table.pointer; p[i]` reads it, and no copy of the table
is made. `i` owes `NaturalLess(natural(i), n)` as any index does, and the cell is full:
the value of a constant is a value form, and a key is in hand (section 2.10).
The program writes no `.pointer` for it.

`constant Pointer(T)` is an address the checker knows: a symbol and a constant offset,
never a number, since the linker and the loader choose the number. Only static
memory has such an address: a declared value, the name of a cell of static
memory (section 2.2), `.pointer` of a constant. As a key it compiles the body once
per address.

Such an address is a value form, so a constant or a cell of static memory
may hold one: `places: Array(Pointer(u64), 2) = [counter, table[3].pointer];` is a
table of two address constants, which the linker resolves (section 5).

No rule gives the `Frozen` of an address that the program loads from such a
table when it runs: the address read is a new value, and no `.pointer` made it
there. The `Frozen` is made where `.pointer` is made, and is carried as any fact
is: the program keeps, beside the table, an erased function from an index to
the `Frozen` of its entry.

```lus
(Pointer, Frozen) = std.memory;

low: u64 = 10;
high: u64 = 20;
bounds: Array(Pointer(u64), 2) = [low.pointer, high.pointer];

// The entry of `bounds` at `i`, and the `Frozen` its `.pointer` made.
Bound = function (i: Natural) -> Type {
    (
        at: Pointer(u64),
        same: Equal(.Initialized(at), content_at(contents([low.pointer, high.pointer]), i)),
        value: u64,
        frozen: Frozen(at, .Initialized(value)),
    )
};

bound_frozen = ghost function (i: Natural, below: i < 2) -> Bound(i) {
    match i {
        .Zero { (at = low.pointer, value = low) }
        .Successor(j) {
            match j {
                .Zero { (at = high.pointer, value = high) }
                .Successor(_) { absurd() }
            }
        }
    }
};

bound = function (index: u64, inside: natural(index) < 2) -> u64 {
    entry = bounds.pointer;
    at = entry[index];                                       // a load from static data
    found: ghost Bound(index) = bound_frozen(index, inside);  // erased: `found.frozen` is in scope
    at.dereference                                                 // a load through that `Frozen`
};
```

The name of a cell of static memory, and a declared value of type `Pointer(T)`,
is the address already: `counter` is the address of the cell, and no step
is written to get it. The name is a constant whose value is that address,
as `first = counter;` is. So `.pointer` of it is `.pointer` of a constant:
`counter.pointer` and `first.pointer` are a `Pointer(Pointer(u64))`, the address of a word
of read-only static data that holds the address of the cell, with its
`Frozen`. Neither is the address of the cell.

**A closed computation.** A maximal subterm of code that runs, of class `linear` or
`free` in a position that runs, that is closed and is not a value form is a
**closed computation**. Without `constant` it is an error at that subterm
(LUS2028): "`crc_step(crc = 255)` depends on nothing: write `constant crc_step(crc
= 255)` for the checker to compute it, or give it an input". A value form is
never this error, so `x: u64 = 4096`, `origin = .Point(x = 0, y = 0)` and
`f = function (n) { .Successor(n) }` write no `constant`. A call that reaches an `external`
with no equation, or a definition that may not end, is not a closed
computation: nothing could compute it, so it runs as written. A call that is
no term (rule 6 of 1.3) is never a closed computation either: it writes no
`constant`, and LUS2028 does not ask it to. `chain.empty()` takes nothing of the
program and gives a `Stack`, and it is written as it is.

"Maximal" means the `constant` goes on the largest closed term: `crc_step(crc =
255) + crc_step(crc = 1)` takes one `const` on the sum. A variable of the
program between two closed computations separates them, and the fix is a
binding. Several constants from one `constant` are a tuple, bound with its type so
that the tuple has one (section 2.13), and a pattern:

```
limit: u64 = 4096;                             // a value form: an immediate
limit: u64 = constant { 4000 + 96 };              // the checker adds: an immediate 4096
limit: u64 = 4000 + 96;                        // error: depends on nothing (LUS2028)
k = constant { crc_step(crc = 255) + crc_step(crc = 1) };
total = next + k;
both: constant (mask: u64, seed: u64) = constant (mask = low_bits(bits = 12), seed = crc_step(crc = 255));
(mask, seed) = both;
```

**What adds nothing.** `constant` inside `constant`, `constant` on a value form, and
`constant` on a term of class `ghost`, a proof or a `Natural`, are errors, as a mark that
changes nothing is (section 1.2, LUS2018). A term of class `ghost` is the checker's
by its class and never writes `constant`. `constant` says something about a type of
class `ghost` in two places: on a key, and at the head of a result, where it makes
the function one the checker runs. A function the checker runs that has
nothing to give is written `-> constant Unit`.

**Keys.** A binder `name: constant T` of a function that runs is a **key**. At a
call it is written as any binder is: by name, or left out where it is `= _`
or has a default, and found (section 2.3). The term found or written has to be closed, and the checker
computes it as `constant` computes: its value form is the key's value. A closed
term that is stuck is an error at the call (LUS2029, naming the head), since no
copy of the body could be compiled for it. So a key of class `linear` is a
constructor with no token inside, as a `constant` of class `linear` is. A term that
mentions a variable of the program of the caller is an error at the call
(LUS2030): "`n` is a key: give it a constant", and for an instance, "`decidable_order` is a
key: give it an instance, `decidable_order = point.of_decidable_order`", with
the instances of that type in scope listed. At the call a key is erased: nothing is passed, and the value
is chosen.

Inside the body a key is a closed value, and a call through it is a term
(rule 6 of 1.3). So what a key is given holds no action its type does not
show: no code address, at a place whose type takes and gives nothing used
once, whose code is an action, as one that binds a local with an address
is. The place is the key itself, a field of a record, at the type the
field is declared with, or an element of a tuple, and what stands there is
a name or a lambda (LUS4021): "the key `j` is given an action that its
type does not show". An action at a place whose type takes or gives a value
used once is given freely, since a call through it is no term by its type:
`A: constant Allocator` holds `allocate`, which takes the state of the
allocator, and the machine of an async function holds its `step`, which
takes the `Host`. A place of class `ghost` runs nothing, and holds any
value. A key of the caller given on holds what its own caller gave it.

The definition is compiled once per value of its keys, together with its `Type`
binders. Inside the body a key is a closed value of its type. It stands as an
immediate. A `match` on a key of an inductive type is decided per instance and
compiles to the branch taken. A key of `u64` is compared, `n == 0`, and the
`Decision` is closed. A `constant`, or a key's argument at a call, that is stuck only
at keys of the definition is computed in each copy, once the keys have their
values; one that is still stuck there is LUS2029 at that copy. A type stuck on
a key has a layout. `T: Type` and a binder of a family of types are keys
without the word. A key of class `free`, `n: constant u64`, is Rust's `const N:
usize`. A key of class `ghost` is a value the layout of a binder in the program may
depend on. A key of class `linear` is allowed, and is a fresh value at each mention.
An instance of a trait, `ord: constant Ord(T)`, is a key whose fields are code
addresses, so every call through it is direct (section 4.7). A default on a key
is closed by its rule (section 2.3) and is allowed. `ghost` on a key is an error
(LUS2018): a key is erased at the call already.

**What is chosen at compile time belongs to a definition.** A key, a result
written `constant U`, and a `Type` binder or a binder of a family of types of a
function that runs are chosen where the function is compiled, and a
definition is what is compiled once per choice. Each stands on the first
binders a definition at the top level or a declared function opens, or on its
result. On a lambda or a local function, or on a function a definition gives
back, it is an error (LUS2018): such a function is written at the top level.
A result `constant U` on a local function a block binds by its name is the
one exception: that function is a definition at the top level (below).
One that stands where nothing runs, in an erased position or as a value held
at `ghost`, is never compiled and chooses nothing: there it is no error.
The function the checker makes of a body whose measure it infers (sections
2.8 and 2.14) is that definition again: the body is its call, given every
binder of the definition unchanged, and each of its own calls passes them on
unchanged (LUS6004), so it chooses what the definition chose.
A result `constant U` is written only on the type of such a definition, since a
function value is never run by the checker: on any other function type it is
LUS2018 where it is written. A function type with a key or a `Type` or family
binder may be written, but no value of it is in the
program: a value of it is held at `ghost`, or is a key or a field of a key, and
every call through it is then direct (section 4.7), as through
`A: constant Allocator`. A binder or a result in the program of a type that
holds such a function type, itself or in a field at any depth, is LUS2018.
A type of class `ghost` or `tracked` has no value in the program, so no field
inside one is read: a fact such as `Filled(items)` holds no function. A
call through a function value has no definition to copy, so nothing could
choose. In a function the checker runs, a binder written `constant T` is a
binder of that function and no key.

A definition has one body per distinct value of its keys reached from `main`,
as per `Type` argument, and that is code size: a key that takes many values is
an input, not a key. A self call, or a call inside the cycle of forward
declarations, passes every key unchanged, as it passes `T` (LUS6004). A
computation over a key's value is a `constant`, not a recursion. The body of
a function the checker runs is compiled nowhere, so a call in it chooses
nothing: such a function has no key, and a call of itself gives a binder
written `constant T` any value of the run, `self(n = n / 2)`, as a call of
another function from its body gives a key what the run holds.

```
scan = function (input: u64, n: constant u64) -> u64 {
    step = constant crc_step(crc = 255);   // an immediate
    next = crc_step(crc = input);       // runs
    base = crc_step(crc = n);           // error: closed, since n is a key; write constant (LUS2028)
    bad = constant crc_step(crc = input);  // error: stuck at input (LUS2029)
    ...
};

scan(input = x, n = 8);                 // scan compiled for n = 8
```

**Constants that change.** A local of type `constant T`, `n = constant 4;` or `n:
const u64 = 4;`, is a constant: it has no cell in code that runs, and each
mention is its value as it is there. `mutable n = e;` writes it in the checker. `e`
has to be closed, and the write has to stand on a path the checker decides: not
in a branch of a `match` on a value of the program, and not in the body of a
loop that runs, where the value after it would depend on the input (LUS2034). A
key is written the same way. A local bound to a value form with no `constant`,
`count = 0;`, is a local like any other.

```
n: constant u64 = 4;
scan(input = x, n = n);                 // scan compiled for n = 4
mutable n = constant { n + n };
scan(input = x, n = n);                 // and for n = 8
```

**The checker's memory.** Under `constant`, and in a function the checker runs,
the checker runs code as the program would: a call that is no term (rule 6 of
1.3) is run there, in the order of its block, and still stands in no type. For
that the checker has memory of its own: cells, addresses and their tokens, with
the layouts of the target (section 5). The allocators of `memory.lus`, `allocate`,
`allocate_array`, `resize_array`, `deallocate` and `deallocate_array`, the functions of a
read and a write, `move_array`, `index` and `slice` have equations there, as
the externs of `machine.lus` have on literals, so `ArrayList`, and an allocator
written in Luminus, run there unchanged. The cell of an `alloca` is the cell
of a local there as in any code (section 4.2): as many empty cells as its
count, written cell by cell, and ended at the `}` of its block. The address of a field,
and the address `index` or `slice` gives, is a place inside a cell of the
checker's memory, and a read or a write through it reaches that place. An
allocation there never fails: one past the bound of the memory cuts the
evaluation short (LUS9005). A cell ends where the program ends it, the cell of
a local at the `}` of its scope and an allocation at its `deallocate`, and what it
held no longer counts against the bound. A cell there holds a value, not
bytes: `retype`, and every view of a cell as its bytes, which is one, have no
equation there, and a `constant` that reaches one is stuck at it.
`memory.checker_heap` is a function the checker runs that gives the `Heap` of
the checker's `malloc`, and `memory.close_checker_heap` takes it back
(section 4.2). Tokens
move and are counted as in any code, and a materialized value holds no token,
so every allocation made there is freed before the value leaves. An `external`
with no equation is stuck there, and so is a term that asks for the number of
an address of the checker's memory, `address` or `expose`, which the program
that runs never has. An address of the checker's memory, and a token of it, are
allowed in what the checker runs and nowhere else (LUS2035).

**Functions the checker runs.** A function whose result type is `constant U` runs
in the checker at every call, as a `consteval` function of C++ does. A call
writes no `constant`. Each binder of such a function declared `linear` or `free` is a
`constant`, or its declaration is LUS2033: "`f` runs in the checker: write `x:
const u64`". Such a binder is no key: the function is not compiled once per
value, and a call writes the binder by name as it writes any other. Every
argument is then closed, and a binder may be an address of
the checker's memory or a token of it, which never reach code that runs. Its
body runs with the checker's memory. The body is no code that runs, so nothing
in it is a closed computation, and no call in it writes `constant` (LUS2028). A
call stands on a path the checker
decides, as a write to a constant does (LUS2034), and its result is
materialized where code that runs uses it:

```
crc_table = function (poly: constant u64) -> constant Array(u64, 256) { ... };

table = crc_table(poly = 3988292384);   // runs in the checker: a constant
entry = table.pointer;                      // the address of the table in static data
```

`constant e` still calls any function in the checker, once, where the program
asks. A function with a `constant` result is one that only the checker runs,
and it is a definition at the top level, a declared function, or a local
function a block binds by its name:

```
run = function (x: u64) -> u64 {
    bump = function (n: constant u64, small: n < 100) -> constant u64 { n + 1 };
    k = bump(n = 7);                    // runs in the checker: 8
    xor(a = x, b = k).result
};
```

Such a local function is a definition at the top level, made where the block
binds it. It names no local of the scope, as a definition at the top level
names none, since the checker runs it apart from the scope: a local it names
is LUS2018, and what it needs it takes as a binder. Its holes are decided at
its end, with what its binders say, and the name stands for the definition
in the rest of the block, as a name a block binds from a module does: no
term holds it. A lambda with a `constant` result and a function a definition
gives back with one are errors (LUS2018), as is a local function with one
that is no binding of a name. A function whose result is a type is the
checker's already (section 2.5), and its body may use the checker's memory
the same way.

**`memory.static`** is a function the checker runs. `memory.static(value = e)`
makes a cell of static memory that holds `e` when the program starts, and gives
its address, a `constant Pointer(T)`. `value` is a `constant T`: the checker computes it,
and it holds no token. The call stands as the value of a definition at the top
level and nowhere else (section 2.2), and it is no term: each definition is a
cell of its own, and its name is a new address that only its type speaks of.
The access to the cell is not in the result: section 4.2 says where it is in
scope. A call that is not the whole value of a definition at the top level is
LUS2029, "stuck at `static`", and so is a mention of `memory.static` that is
not called.

**The top level.** A definition at the top level follows the rules of this
section with no variable of the program in scope, and section 2.2 states them.

**What the checker evaluates.**

- An extern of `machine.lus` that an operator stands for, applied to literals,
  reduces to the value its equation names: `4000 + 96` is `4096` with the proof
  `.Reflexivity`, `3 < 4` is `.Yes`, and so for the others. A checked form reduces to
  `.Ok` of the value when it fits and to `.Error` when it does not, and the
  `.Error` carries the refutation in its type, so the checker has no rule of
  its own for it. A wrapping form and a conversion reduce the same way:
  `checked_convert` reduces to `.Some` of the value where it fits the target,
  and to `.None` where it does not. These are among the names the checker
  treats specially (section 2.11). An extern of `floats.lus` that gives a
  float or an integer, on float literals, and `from_integer` on an integer
  literal, reduces the same way, with `.Reflexivity` for its equation, and a float
  it gives is the float literal of its bits: `negation` of 1.0 is
  `from_bits(bits = 13830554455654793216, precision = .Double).x`.
  `bits_of` of a float literal is its bits. `from_bits` of an integer
  literal is a float literal and stays as it is written. A test or a
  comparison of floats on float literals reduces to `.Yes` or `.No`, as `3 <
  4` does: a test that holds gives `.Yes(.Reflexivity)`, its proposition being an
  equation of `class_of` or of `sign_bit` that computes, and every other
  answer holds the proof the checker decided from the bits, by `class_of`,
  `sign_bit` and `order_key`, which the kernel decides again. So `less(a =
  0.3, b = 0.1 + 0.2)` is `.Yes`, `equal` of -0.0 and +0.0 is `.Yes`, and a
  comparison with a NaN literal is `.No`. Equality changes with them: the `natural` of a sum of two
  literals and the literal of the sum are equal by computation, not by the
  equation of the call.
- The allocators, the functions of a read and a write, `move_array`, `index`,
  `slice` run in the checker's memory, and so does the cell of a local, of an
  `alloca` too, as above.
- Any other declared function has no equation and never reduces. A `constant` that
  reaches it is stuck at it, and a closed call of it in code that runs runs.
  Whether a call reduces is read off signatures and never off a body.
- A definition that may not end never reduces (section 2.8). A `constant` that
  reaches one is stuck at it, and a closed call of it runs.
- Everything else reduces as the checker reduces erased code, bodies of
  functions that run included: `loop`, `match` on a `Decision`, tuples, field paths.
- A `match` on a proof of a type declared `ghost` that has one constructor takes
  its branch whether the proof reduces or not: nothing of the proof runs (rule
  5 of 1.3). The fuel of a loop is such a proof (section 2.8), so a loop turns
  as many times as its test says, and never as many as a proof unfolds.

**What stays.** In a type or a proof every variable counts 0 (rule 1 of 1.3),
and `constant` is not looked at there either. A mention of a `constant` value in a
position that runs is not a use there of a variable of class `ghost`, so a
definition that mentions one is not made erased by it (section 1.2). Nothing
changes about `linear` and `free` in code that is not closed.

## 3. Proofs

A proposition is an inductive type. A proof is a value of it, in an erased
position. Proofs come from five places:

- library lemmas: total definitions, checked like any other code. The prelude
  proves every lemma it states;
- a decision that runs: a function returning `Decision(P)`, whose `.Yes` branch
  brings an erased proof of `P` into scope and whose `.No` branch brings an
  erased refutation. In the program `Decision` is one tag;
- a `match`: the refinement and the hypothesis of each branch (section 2.6);
- a declaration whose type is a proposition: an assumption about the machine,
  such as the bound of an integer type. These, the facts the declared
  functions give, and `choice` of the classical module where a program
  imports it (section 3.9), are the only unproved statements in a program;
- a hole `_`, for what the checker decides: linear arithmetic over the integers
  and over parts, `Empty` from the hypotheses and `Full` (section 3.1),
  equalities (3.2), `NoSize` (3.3), `Valid` (3.5), the depth of a type (3.6),
  `Splits` (3.7), `Objective` (3.8) and `NoMask` (4.8), and a function type
  to one of those,
  decided under its parameters, which are hypotheses like the rest of the
  scope (section 2.3). Such a hole is the lambda of its type whose body is a
  hole, as `function (h) { _ }` is: the parameters are names in scope at the
  inner hole. A function type to `Empty`, `Not(P)` or a name that computes to
  one, is decided as it stands (section 3.1).

**The `decided` term.** In the core a hole the checker decided is a `decided`
term: a goal, a list of hypotheses and the evidence of the decision. It holds
what it reads and nothing else of the scope.

- **The hypotheses** it holds are the ones its evidence reads, in the order
  3.1 gives the hypotheses of a hole. A certificate of 3.1 reads the
  hypotheses that stated a fact or a difference that one of its steps or
  ends names. The checker decides the goal under every hypothesis in scope,
  keeps those the certificate names, reads the problem again from them alone
  and holds the certificate of that reading. Evidence of more than one
  certificate, or of a depth (3.6), holds the hypotheses that any of them
  names, and each certificate is of its goal under that whole list. A
  judgment that is read off a type, 3.5, 3.7, 3.8 and `NoMask` of 4.8,
  holds the facts of its own form that are in scope. A fact of the form of
  `NoSize`, `Splits`, `Objective` or `NoMask` is `J(X)`, or a function type
  that ends in one: `each: function (n: Natural) -> Splits(F(n))` says
  `Splits(F(k))` for every `k`. It is read at the instance that matching its
  result against the part of the type that is asked finds, with its
  parameters as the unknowns, and it holds there when that instance
  converts to the part. Every part of the type is asked, the type itself
  first: a fact that holds at a part decides that part before the rules
  look at it. So `kept: Objective(ArrayList(T = u64))` decides
  `Objective(ArrayList(T = u64))`, and that type where it stands inside another,
  without reading the fields of `ArrayList`.
- **The evidence** is a certificate of 3.1, one of the readings of a type
  named above, or a term: a proof written with the lemmas of the library
  over the goal's own terms, and computation where the data is closed.
  Whoever checks a term types it against the goal under the locals, as any
  term is typed.
- **The locals.** The term is closed. Its goal is a function type over
  locals of the scope, and the term stands applied to those locals. They are
  the locals that the goal or a hypothesis it holds mentions, and the locals
  that the type of one of these mentions, and so on. They keep the order of
  the scope. A local is mentioned when the term, computed, still names it. A
  local that a branch defined (section 2.6) is read as its definition and is
  no binder. A proof bound in a block is no binder either: a hypothesis that
  is one is its value under the type its binding declares, `let h: P = v;
  h` in the term, so whoever checks it reads `P` as the checker did and not
  the type `v` alone has. A hole whose goal and hypotheses mention no local
  is the term alone, applied to nothing.
- **Who checks it** reads a certificate of 3.1 once, over the binders of
  the goal, the type of each hypothesis under the same binders, and the
  certificate against those. It finds the goal a type once too, over its
  own binders; a goal that is a type only with what the site refined is
  found so at the site. The term is closed, so wherever it stands
  applied, to the locals of its site or to what a substitution made of
  them, as in the type of a call, it proves its goal at those arguments. A
  certificate that holds only with what a branch around the site refined is
  read at the arguments, with the definitions of the site, and so is every
  other evidence: a judgment read off the goal (3.3, 3.5 to 3.8, `Full`) is
  decided again where it stands. Nothing else of the scope is read, and a
  term that holds more than its evidence reads is checked the same way. The checker holds more in one case: when
  the second reading passes the budget of the compiler, the term keeps the
  first certificate with every hypothesis it was read from.

So what a function stores for a hole depends on what the hole proves, and not
on how long the function is.

Carrying a proof next to a value is a tuple with a `ghost` field: `(got: T, same:
Equal(got, stored))`. It erases to just the value.

Transport is `cast`: `match equal { .Reflexivity { value } }` on an erased `Equal`, allowed
by rule 5 of 1.3, compiling to `value`.

### 3.1 Decided arithmetic

A hole `_` in an erased position (section 2.3) whose expected type is `Equal(a,
b)` over `Natural`, `NaturalLessOrEqual(a, b)`, `NaturalLess(a, b)` or `Empty` is decided by the checker
instead of being read as a proof: `mid_ok: mid < length(items) = _;`.
So is the same over `Integer`, with its orders, and over `Part`: `Equal(p, q)`,
`PartLessOrEqual(p, q)` and `PartLess(p, q)`. `Not(P)` is a goal of function type, `P`
to `Empty`, as any goal of function type is (section 3): `P` is a hypothesis,
read where 3.1 reads its form and left unread where it does not, as any
hypothesis in scope is, and the goal is `Empty` (below, "Numbering"). A `Lexicographic`
over these (section 2.8) is decided as its two cases, and its proof is a term:
`.LexicographicFirst` with the decided hole of the first measure going down, or
`.LexicographicSecond` with the decided holes of the first measure staying and of the
second going down. Each hole holds its own hypotheses, and the constructor
is checked as any term is. `Full(content)` is
decided by the steps of the contents (below).

A proposition is read by its head as written, before it is computed.
`NaturalLessOrEqual(a, b)`, `IntegerLessOrEqual(x, y)` and `IntegerLess(x, y)` have a body in the prelude, and `PartLessOrEqual(p, q)`
and `PartLess(p, q)` one in `memory.lus`, and it is not unfolded: each is a goal
form where its call stands. `NaturalLessOrEqual` computes by recursion on its
numbers (section 1.3), to `Unit`, `Empty` or the order of the predecessors,
and none of those says the order of other numbers, so its call is read.
`NaturalLess(a, b)` is read at its call too, as `NaturalLessOrEqual(.Successor(a), b)`:
at two closed numbers the step that unfolds it computes to `Unit` or `Empty`
(section 2.11), which no rule reads. Only when the head as
written is no goal form is the proposition computed, and the result read if
its head is one. It is computed one call at a time, and read as soon as its
head is a goal form: a call of a definition whose body is `PartLessOrEqual(p, q)`
is read as that order, and not as the body of `PartLessOrEqual`.

There are two sorts of unknown. An unknown of the first, the integer sort,
stands for a natural number and carries `x >= 0`. A term of type `Integer` may be
below zero, and no unknown is: it is read as a difference of two unknowns, or
as one unknown less a constant (below). An unknown of the second, the rational
sort, stands for a rational, and a `Part` is one that is above zero.

- **Terms.** `Natural` literals, `.Zero`, `.Successor`, `natural_sum`, `truncated_difference` (truncated),
  `half`, `natural_product` by a literal, and `natural_total_quotient` and `natural_total_remainder` by a literal are interpreted,
  and `power_of_two(w)` at a closed `w` is a closed number. A literal here is a term
  that computes to a closed number: `power_of_two(3)` is one. A call all of whose
  arguments compute to closed numbers is read as the number it computes to,
  before any other rule: `natural_total_quotient(7, 2)` is `3` and no quotient, and
  `floored_quotient(5, 0)` is the number the function of the prelude gives. A call
  of closed arguments that does not compute to a number falls to the other
  rules, as a call of arguments that are not closed does. The
  rules by a literal and by zero below are for a call whose other argument is
  not closed. `natural(x)` and `integer(x)` of a literal are that literal (section
  2.11), and a name that a binding or a pattern on a known value made a
  number is that number (sections 2.6 and 2.7): no unknown stands for it. `natural_product` by a literal is
  the term of its other argument times the literal. `natural_total_quotient(a, k)` and `natural_total_remainder(a,
  k)` by a literal `k` above zero are read through one quotient (below). By
  zero, `natural_total_quotient(a, 0)` is `0` and `a` is not read, and `natural_total_remainder(a, 0)` is the term of
  `a`. The rule of `natural_product` has no case on zero: `natural_product(a, 0)` reads `a` and its
  term is `0`. So `natural_product(a, 0)` and `natural_total_quotient(a, 0)` are both `0`, and the unknowns
  of `a` are numbered by the first and not by the second. `integer_product(x, 0)`
  and `integer_total_quotient(x, 0)` differ the same way. `natural_operation(operation, a, b)` at a closed `operation` is read as the function `operation` names
  (section 2.11): `natural_operation(.Sum, a, b)` is `natural_sum(a, b)`. Any other term of type
  `Natural` is read through its definition where conversion reduces it, and is
  an atom where it is stuck (below): `natural(count)`, `length(items)`, a `match` that waits on a
  scrutinee that is no constructor, a `natural_product` of two terms that are not literals, a `natural_total_quotient` or a `natural_total_remainder` by a term that is not a literal, a `natural_operation`
  whose `operation` is not closed, a `bitwise`. `Integer` is read as `Natural` is, and its
  terms may be below zero: its literals, the negative ones included,
  `.NonNegative(n)`, `.Negative(p)`, `signed_difference`, `integer_negation`, `integer_sum` and `integer_difference`,
  which is not truncated, are interpreted, and so are `integer_product`, `integer_total_quotient`, `integer_total_remainder`,
  `floored_quotient` and `modulo` by a literal. `magnitude` is no such function:
  `magnitude(x)` is an atom of type `Natural`, and `magnitude_same` of the
  prelude, `function (x: Integer, least: IntegerLessOrEqual(0, x)) -> Equal(Integer.NonNegative(magnitude(x)),
  x)`, gives its value where `x` is at or above zero. A program that reasons
  about the count of a shift of a signed integer, `shift(b)` of section 2.11,
  has the lemma in scope. `integer_product` by a literal is the term
  of its other argument times the literal, of either sign or zero. `integer_total_quotient`
  rounds
  towards zero and `integer_total_remainder` has the sign of its first argument; `floored_quotient`
  and `modulo` round down (section 2.11). Each pair is read through one
  quotient (below): `integer_total_quotient(x, k)` and `integer_total_remainder(x, k)` by a literal `k` that
  is not zero, `floored_quotient(x, m)` and `modulo(x, m)` by a literal `m` above
  zero. By zero, `integer_total_quotient(x, 0)` is `0` and `x` is not read, `integer_total_remainder(x, 0)`
  is the term of `x`, and `floored_quotient(x, 0)` and `modulo(x, 0)` have no
  rule: they are read through their definition where `x` is a constructor,
  and are atoms where it is not, the first of type `Integer` and the second of
  type `Natural`. `integer_operation(operation, x, y)` at a
  closed `operation` is read as the function `operation` names, as `natural_operation` is. `integer(x)` of
  an `x` of a signed type of `w` bits is one unknown less `power_of_two(w - 1)`
  (below). `integer(x)` of an `x` of an unsigned type of `w` bits is the term of
  `natural(x)`, the same unknown with the same bound: `integer_natural` in `machine.lus`
  is the assumption behind that reading. The first asks that the sign and the
  width are closed. The second asks that the sign is closed: where the width
  is not, it is still the term of `natural(x)`, one unknown, with the bound of
  a width that is not closed (below). Any
  other term of type `Integer` is read the same way, an atom where it is stuck,
  and an atom of type
  `Integer` is the difference of two unknowns (below): an `integer(x)` whose sign is
  not closed, an `integer(x)` of a signed type whose width is not closed, an
  `integer_product` of two terms that are not literals, an
  `integer_operation` whose `operation` is not closed. `size(T)` and `align(T)` at a closed `T` are
  the closed numbers the layouts of section 5 give, the numbers they
  compute to in conversion, and atoms where `T` is
  not closed (section 2.10). A type is closed when it names no local as
  it is written: in an argument, in the element or the length of an array,
  or in the type of a field of a tuple type. So `(low: u8, high: u64)` is
  closed inside any function, and `Pointer(T)` is not where `T` is a parameter.
  Every closed type that section 5 gives a layout is read: a record, a
  tuple, a type of the tag shape or the niche shape, and what is nested in
  them.
  Whoever checks a certificate computes the same
  layout from the same section: `size(u64)` is `8` in every reading of a
  problem. A `size(Array(T, n))` whose `T` has a closed size `k` is `k`
  times the term of `n`, as the layout of an array is (section 5):
  `size(Array(Byte, size(T)))` is `size(T)`. Any other `size(Array(T, n))`
  that is not closed is one unknown `s`, and two guarded facts say that it is
  above zero exactly when `n` and `size(T)` are (below, "The problem"). A `size(Array(T, n))` that is met twice is one
  unknown, and its facts are stated once. Of `Part`, a term that
  computes to a spelling over closed numbers is the fraction it spells, and
  `part_sum`, `part_half`, and `part_product` with a literal on one side are
  interpreted where their call stands, before they unfold. A `part_product` of two parts that are not literals is one
  unknown. Any other term of type `Part` is an atom, as the part of a token
  that differs by case is (section 4.6). A fact over parts is
  multiplied by the least common multiple of its denominators before it is
  stated (below).

  A term is read by its head as written, before it is computed: a call of a
  function named here is read by the rule of that function, whatever body the
  function has. Where no rule fits the head, the call is read through its
  definition wherever conversion reduces it, and this holds of a function
  named here as of any other. Conversion reduces a call where what its body
  takes apart is a constructor or a closed value: the call is then what one
  step of computation gives, and that is read again, by its head. So
  `floored_quotient(.NonNegative(y), 0)` is `.NonNegative(natural_total_quotient(y, 0))`, which is `0`,
  `floored_quotient(.NonNegative(y), .Successor(m))` is `.NonNegative(natural_total_quotient(y, .Successor(m)))`,
  `length(.Prepend(x, l))` is one more than `length(l)`, and `natural_product(.Successor(a),
  b)` is `add(b, mul(a, b))`. A call is an atom only where it is stuck: its
  body waits on an argument that is no constructor, as `floored_quotient(x, 0)` and
  `length(items)` of variables do. The one exception is `bitwise`, which is
  never computed: it is an atom wherever its arguments are not all closed
  numbers (3.2). Reading the head of a call of `bitwise` at a closed width
  keeps it as written too, while one of its two numbers is not closed:
  conversion unfolds it only where it compares it with a term of another
  head, as it does a call of `to_bytes` (3.5). An atom is the call as it was
  written. The arguments of an
  atom are not read: no unknown is made for what stands inside a call that
  is not interpreted.

  Two atoms of one type are the same unknown when they convert, as two calls
  of one function do when their arguments convert. Two `truncated_difference`, two `half` and
  two products of parts are the same unknown when their arguments convert,
  each with the one in its place. Two quotients are the same unknown when they
  are of one kind, by the same number, and what they divide converts. What is
  written does not count: two spellings of one value are one unknown.
- **Hypotheses.** Every erased variable in scope whose type has one of the goal
  forms; every such field that a pattern matched with `_` or left out (section
  2.6); the erased fields of a record in scope, a tuple or a type of one
  constructor, whatever index the constructor refines (section 2.10); the
  equations that operators leave behind (section 2.12); the fact a statement `e;` leaves
  (section 2.7); the facts the checker states of the tokens in scope (section
  4.6); and the hypotheses of each branch: its `Equal(e, .C(fields))` and the
  index equations that unification left open (section 2.6).

  The `Equal(e, .C(fields))` of a branch is not read, by 3.1 nor by 3.2, where
  the body has the scrutinee as the constructor: where the scrutinee is a
  name the branch refines that no binding gave a value, or a binding whose
  value computes to the constructor (section 2.6). There it is
  `Equal(.C(fields), .C(fields))`, an equation of a value with itself, which
  decides nothing.

  Every hypothesis in scope is read, however many there are: a hole sets
  no bound on them. The compiler has two limits here, limits of the
  compiler and not of the language. It reads the fields of a record at most
  three deep, since a type may hold itself at other indices and a path into
  it would have no end. That limit bites where a field it did not read is
  of a goal form, or is a record whose fields could be, at any depth: a
  record met again inside itself counts as one that could. And it reads no
  value that computes deeper than the checker goes (LUS9002): the closure
  of 3.2 leaves such a value out, and the reading modulo evaluation
  (below) does not make such a call equal to a value. A limit never answers
  that a goal does not hold. A goal proved from what was read holds, since
  a proof from fewer facts is a proof. A goal not proved where a limit bit
  is not decided: the error is LUS9002, with a note for each limit, and no
  counterexample, which might break what the limit kept from the reading
  (section 8).

  The steps of the contents (below) are hypotheses too. For each `content_at`
  and each `length` of a content that the goal or a hypothesis of the scope
  holds and that a step brings to another term, `Equal(read, normal)` between
  what is written and what the steps give is a hypothesis, with the chain of
  lemmas as its proof. They are read after the hypotheses of the scope and
  before the two groups below, in the order the steps found them: the goal
  first, then the hypotheses in the order of the scope, each from left to
  right. A read that a hypothesis already ties to a constructor, as the
  `same` of a read at an index does, gets none.

  An `Equal` and a `Not(Equal)` between terms that are not numbers state no fact.
  What they say of numbers is stated by hypotheses the checker makes, each
  with its proof. They are read after the hypotheses of the scope and the
  equations of the steps, in two
  groups. The first is of the values that differ: for each `Not(Equal(a, b))` in
  scope between two values of an integer type, which is what the `.No` branch
  of `==` gives, `Not(Equal(natural(a), natural(b)))` on an unsigned type and
  `Not(Equal(integer(a), integer(b)))` on a signed one, in the order of the scope.
  `integer_injective` in `machine.lus` is the assumption behind them, and `equal_naturals_give_equal_unsigned`,
  proved from it, the lemma a fact on an unsigned type cites.
  The same group has the values that do not differ: for each
  `Not(Not(Equal(a, b)))` in scope between two values of an integer type, which
  is what the `.No` branch of `!=` gives, `Equal(natural(a), natural(b))` on an
  unsigned type and `Equal(integer(a), integer(b))` on a signed one, in the order of
  the scope. Its proof is `not_differing_unsigned_are_equal_naturals` or `not_differing_values_are_equal_integers` of
  `machine.lus`, which decide the two numbers equal and rest on no
  assumption.
  The same group has the values that are literals: for each `Equal(a, b)` in
  scope between two values of an integer type where exactly one side is a
  literal, which is what the `.Yes` branch of `x == 5` gives, `Equal(natural(a),
  natural(b))` on an unsigned type and `Equal(integer(a), integer(b))` on a signed one,
  with `congruence` of the hypothesis as its proof. A literal is no atom, so the
  second group says nothing of it.
  The second is of the atoms that are equal. The problem is read once with
  what comes before. Then, for each two atoms of that reading of one type, of
  type `Natural` or of type `Integer`, that the closure of 3.2 proves equal from the
  `Equal` hypotheses in scope, `Equal(s, t)` between the two is a hypothesis, with
  `s` the atom of the lower number: with `Equal(a, b)` between two `u64` in
  scope, `Equal(natural(a), natural(b))` is one. An `integer(x)` of a signed type counts as
  an atom of type `Integer` here. The pairs are taken in the order of the number
  of `s`, then of `t`. The two atoms stay two unknowns, and the hypothesis is
  the two facts of an `Equal`.

  The same group then has the atoms that are values. For them the closure is
  read modulo evaluation. A call whose arguments the closure proves equal to
  terms written with a constructor or a literal is equal to the call on
  those terms, by congruence. Where the call on them computes to a closed
  value, the closure makes the call equal to that value. A closed value is
  written with constructors and literals and names no local, and only the
  call has to be closed: `length([x, 2])` is `2`. An argument is replaced
  only at a position where 3.2 takes congruence, and a field `e.f` is a call
  of one argument. What a call is made equal to is read again, so with `a`
  equal to `[1, 2]` and `b` to `[3]`, `append(a, b)` is `[1, 2, 3]` and
  `length(append(a, b))` is `3`. Then, for each atom of that reading, of
  type `Natural` or of type `Integer`, that the closure proves equal to a closed
  value, `Equal(atom, k)` is a hypothesis, with `k` the first such value the
  closure holds, in the order it met them. Its proof is the chain of the
  closure: `congruence` at each argument replaced, and `refl` of a call where the
  call is its value by computation. They come after the pairs, in the order
  of the number of the atom: with `Equal(p.items, [1, 2, 3, 4])` in scope,
  `Equal(length(p.items), 4)` is one. Last come the atoms that are a call
  this section reads by a literal, `natural_product`, `natural_total_quotient` and `natural_total_remainder`, and `integer_product`,
  `integer_total_quotient`, `integer_total_remainder`, `floored_quotient` and `modulo`, of which the closure
  proves an argument equal to a closed number and not the other. The call
  on that number is a term of the problem, and `Equal(atom, call)` is a
  hypothesis, with the chain of the closure as its proof, in the order of
  the number of the atom: with `Equal(natural(dim), 128)` in scope,
  `Equal(natural_product(natural(i), natural(dim)), natural_product(natural(i), 128))` is one. For it the
  closure reads also each `Equal` in scope between an argument of such a call
  and a closed number, which it leaves to arithmetic otherwise. Only this group reads the closure modulo
  evaluation: a goal of 3.2 is brought to normal form before the closure
  reads it.

  The problem is then read again with the hypotheses of this group, and
  that reading is the problem.

  A hypothesis the checker makes is a term under the names in scope at the
  hole. The parameters of a hole of a function type are among those names,
  since the hole stands under them (section 3), and the `P` of a goal
  `Not(P)` is not. So an atom that names that `P` stands in no made
  hypothesis, and is compared with no other atom, and a `P` that is an
  `Equal(a, b)` makes no difference.
- **Built in.** The bound of its type for every atom `natural(x)` and every
  `integer(x)` of a signed type, where the width `w` is closed, at 8, 16, 32 and
  64 bits: `NaturalLess(natural(x), power_of_two(w))` for an unsigned type of `w` bits, and the
  range from `-power_of_two(w - 1)` to below `power_of_two(w - 1)` for a signed one. Each is
  one fact of the problem, `2^w - 1 - u >= 0`, with `u` the unknown of
  `natural(x)` or the unknown of `integer(x)`: the low bound is the `u >= 0` the
  unknown carries. Where the width `w` is not closed the bound is the
  same with the number of bits not known, an atom: `NaturalLess(natural(x),
  power_of_two(bits(w)))` for an unsigned type, the fact `p - 1 - u >= 0`
  with `p` the term of `power_of_two(bits(w))`; and for a signed type, whose
  `integer(x)` is then an atom of type `Integer`, `u - v`, the two facts
  `u - v + h >= 0` and `h - 1 - (u - v) >= 0`, with `h` the term of
  `power_of_two(truncated_difference(bits(w), 1))`. Each of these terms is read as any term is,
  so it is the unknown of an atom it converts with, and a program that
  writes `power_of_two(bits(width))` reads that one.
  `integer_range_low` and `integer_range_high` in `machine.lus` are the assumptions
  behind them, at every width, and `unsigned_value_is_below_power_of_two`, proved from them, the lemma of an unsigned
  type. That a part is above
  zero is a strict fact of the problem, stated for every `Part` atom and for
  every product of two parts that is one unknown, and it has a number as any
  fact has (below).
- **When.** A hole of the program whose expected type holds no unknown where
  it stands is decided there, under the hypotheses in scope there. The proof
  of its length that a list given for an array carries (section 2.10) is no
  unknown of that type: where it is still open, it is decided first, where
  it stands, when its own type holds no unknown. Any other
  is decided last, after unification has fixed the expected type, so a hole
  can stand for a field or an argument whose type depends on its neighbours.
  A goal the search for a token asks is decided
  where its statement stands, with the hypotheses in scope there (section 4.6).
  Such a goal may need a fact whose proof holds a hole of the program, the
  `_` of a lemma bound one line before. That hole is decided then, where the
  goal needs it, when its expected type holds no unknown: it is decided under
  the hypotheses in scope where it stands, so the answer is the one it has
  last. So is a hole of the program in an address the search compares, such
  as the proof given to a call that a `match` in the address is on (section
  4.6). When it fails, the error is its own, at the `_`. The measure of a
  recursion the checker is still searching (section 2.14) is no unknown that
  holds either back: only the fuel, its `below` and the equation of the fuel
  name it, and they state nothing a goal reads. A hole in a `type`
  written in a block is decided at the end of that `type`: what it reads is
  a parameter of the former, which is closed (section 2.4).

`Empty` has no atoms, so every hypothesis is set aside from it, and what is
decided is that the hypotheses contradict each other. `absurd()` asks it
(section 2.6). The certificate refutes the hypotheses alone, and the
counterexample is a model of them.

The first sort is linear integer arithmetic with division by a constant, and
the second is linear arithmetic over the rationals. Both are decidable, and the
procedure is complete on both. A hole of these types has two outcomes and no
third: the goal holds, or the error is a counterexample, an assignment of
numbers to the atoms that satisfies the hypotheses and breaks the goal
(LUS3001). There is no timeout and no heuristic. A goal outside the fragment (a
product of two `Natural` variables, a fact about `List`) is rejected for that
reason and proved by a lemma. A product of two parts is inside it: it is one
unknown.

The procedure always ends. `truncated_difference` is truncated, so each `truncated_difference` in play is two
cases, and in the worst case the work doubles with each one. Two things keep it
small, and neither loses a proof. A `truncated_difference` is split only when the goal is not
decided without it. And the problem is cut into components: two statements
are in one when they share an unknown, directly or through other
statements, and each component is decided alone. The goal holds when the
component of the negated goal has no solution, or when another component
has none, since hypotheses that contradict each other prove anything.
`half(n)` costs one unknown `h` with `2h <= n
<= 2h + 1`, and no case. `natural_minimum(a, b)` and `natural_maximum(a, b)`
are each read where their call stands, as one unknown `m`: `a` is read, then
`b`, then `m` is named, with two guarded facts. For the smaller, `m` is `a`
where `b - a >= 0` and `b` where `a - b - 1 >= 0`; for the larger, `m` is `a`
where `a - b >= 0` and `b` where `b - a - 1 >= 0`. A call whose two arguments
convert with those of an earlier call of the same function is that call's
unknown, and `natural_maximum(a, b)` is the unknown of the larger of the
first two bounds of a `depth` that are `a` and `b` (section 3.6). Each is two
cases where a guard is not decided, as a `truncated_difference` is. A fact with no name is a hypothesis like the others,
so it is never free: a `Not(Equal)` or a truncated `truncated_difference` in it is a case split in
whichever group it lands. The repair for a slow goal is a lemma. The language
sets no limit on the work. The compiler has a budget of work, and a hole that
passes it is refused as a limit of the compiler (LUS9003): it is no third
outcome of the procedure, and says nothing about the program.

Atoms are opaque, so with `Equal(items, .Prepend(item, tail))` in scope a
counterexample may give `length(items)` and `length(tail)` numbers that no
list has: `length(items)` is stuck on `items`, which is no constructor. The goal is then true
and outside the fragment: the missing fact is a lemma, and once it is in scope
as a hypothesis the hole closes.

The error lists the hypotheses it read by name, and one with no name by where
it comes from: "the proof of `i < n` bound by `_` at line 12", "the hypothesis
of the branch `.Successor(n)` at line 30".

**The certificate.** The procedure does not build a term of `NaturalLessOrEqual` and `Equal`:
closed `Natural` values are binary and a unary derivation about `2^64` cannot be
written down. It builds a **certificate**, and a separate small checker
verifies it. A certificate is a tree of steps over a problem: the hypotheses
and the negated goal, and for `Empty` the hypotheses alone. There are six
steps, four over integers and two over rationals, and three ways to end a
branch. Checking a certificate is multiplying and adding big integers and exact
fractions, and that is the trusted part. The search that finds it is not
trusted.

**The problem.** A goal and its hypotheses are read as a problem: unknowns,
facts, differences and guarded facts.

An unknown has a number, from zero, and one of two sorts. An unknown of the
integer sort stands for a natural number. An unknown of the rational sort
stands for a rational, of either sign. A `Part` atom is an unknown of the
rational sort. So is a `part_product` of two parts that are not literals: the
problem says nothing of what it is a product of, and its two arguments are
not read. They give no unknown and no fact. They are compared, and two
products of the same two parts, in either order, are one unknown:
`part_product(p, q)` and `part_product(q, p)` are one.

A term is a constant and a coefficient for each unknown it names. The constant
and the coefficients are whole numbers, in both sorts. A written term names
each unknown once, in the order of their numbers, and gives none the
coefficient zero. Two terms are the same when they have the same constant and
the same coefficient for every unknown.

A fact is a term `t` and means `t >= 0`. A fact may be strict, and then it
means `t > 0`. A fact names unknowns of one sort only. A strict fact names no
unknown of the integer sort: over integers `a < b` is the fact `b - a - 1 >=
0`. A fact with no unknown may be strict.

Over `Natural`, `NaturalLessOrEqual(a, b)` is `b - a >= 0` and `NaturalLess(a, b)` is `b - a - 1 >= 0`.
`Not(NaturalLessOrEqual(a, b))` is `a - b - 1 >= 0` and `Not(NaturalLess(a, b))` is `a - b >= 0`. The
orders of `Integer` are read the same: `IntegerLessOrEqual(x, y)` is `y - x >= 0`, `IntegerLess(x,
y)` is `y - x - 1 >= 0`, `Not(IntegerLessOrEqual(x, y))` is `x - y - 1 >= 0` and
`Not(IntegerLess(x, y))` is `x - y >= 0`. `Equal(a, b)` over `Natural` and over `Integer` is
two facts, `a - b >= 0` and then `b - a >= 0`. `Not(Not(P))`, both `Not`
written as calls, is read as `P`, over `Natural`, over `Integer` and over `Part`:
each proposition read here is decidable, so the two say the same.

A fact over parts is brought to whole coefficients before it is stated. It is
multiplied by the least common multiple of the denominators of its coefficients
and its constant, and by nothing else. `PartLessOrEqual(p, 1/2)` is `1 - 2p >= 0`.
`PartLess(part_half(p), q)` is `2q - p > 0`. `Not(PartLessOrEqual(p, q))` is `p - q > 0`,
and `Not(PartLess(p, q))` is `p - q >= 0`. An `Equal` between parts is two facts
that are not strict, `t >= 0` and `-t >= 0`.

A difference is a term `t` and means `t != 0`. It names unknowns of one sort
only, and exists in both sorts. `Not(Equal(a, b))` is the difference `a - b`, over
`Natural`, over `Integer` and over `Part`. A difference over parts is brought to whole
coefficients as a fact is.

A guarded fact is a guard `g` and a list of terms, and means: when `g >= 0`,
every term of the list is at least zero. It exists over integers only: no term
of it names an unknown of the rational sort. A truncated `truncated_difference(a, b)` is an
unknown `d` with two guarded facts, `d = a - b` when `a >= b` and `d = 0` when
`a < b`. A `size(Array(T, n))` that computes to no number is an unknown `s` with two
guarded facts, with `e` the term of `size(T)` and `n` the term of the length:
the first has the guard `s - 1` and the terms `n - 1` and `e - 1`, so an
array of some size has a cell and its cell has a size; the second has the
guard `n - 1` and the term `s - e`, so an array of one cell or more is at
least as large as one cell.

A hypothesis of function type, `function (g: G) -> R`, is a guarded fact
when all of this holds:

- it has exactly one parameter;
- `G` is `NaturalLess(a, b)` or `NaturalLessOrEqual(a, b)` over `Natural`, or `IntegerLess` or `IntegerLessOrEqual` over
  `Integer`;
- `R` is `NaturalLess`, `NaturalLessOrEqual` or `Equal` over `Natural` or over `Integer`, and says nothing of
  `g`.

The guard is `G` said as "at least zero": `b - a - 1` for `NaturalLess(a, b)` and
`b - a` for `NaturalLessOrEqual(a, b)`. The terms are the facts of `R`, none strict, as a
hypothesis `R` would state them: `d - c` for `NaturalLessOrEqual(c, d)`, `d - c - 1` for
`NaturalLess(c, d)`, and `c - d` then `d - c` for `Equal(c, d)`. Nothing of `Part` is
read so: a guarded fact names no unknown of the rational sort. A function
type to `Empty` is a negation, and never a guarded fact: `Empty` is no fact
form. A function type of any other form states nothing and makes no
unknown. The fact that two ranges of one array do not meet is such a
hypothesis (section 4.6).

**An integer of either sign.** An atom of type `Integer` is two unknowns of the
integer sort, `u` and then `v`, with consecutive numbers, and its term is `u -
v`. `v` is made with `u`, and no other term names it. The problem states no
fact of the two, so `u - v` is any integer and no more is said. An atom that is
met again is the same two unknowns.

`.NonNegative(n)` is the term of `n`, and `.Negative(p)` is `-(p + 1)` over the term of
`p`: `-1` less the term of `p`. Both hold whether or not `n` and `p` are
closed, and neither makes an unknown of its own.

`integer(x)` of an `x` of a signed type of `w` bits is one unknown `u`, and its
term is `u - 2^(w - 1)`: `u` is `integer(x) + 2^(w - 1)`. The `u >= 0` it carries
is the low bound of the type, and the fact `2^w - 1 - u >= 0` is the high one.
An atom of type `Natural`, an atom of type `Integer` and an `integer(x)` of a signed type
are never one unknown.

`integer(x)` of an `x` of an unsigned type is at least zero, so it is the one
unknown of `natural(x)` at any width, and has the bound of `natural(x)`: a
number where the width is closed, and the atom `power_of_two(bits(w))` where
it is not.

**Quotients.** A division by a literal is an unknown for the quotient, and
facts that hold it between two multiples. It is made only where what is
divided is not closed: with a closed number on both sides the call is a
number, and by zero no quotient is made (above). What is divided is read
first. The
facts are stated when the quotient is made, in the order written here, and
once: a quotient that is met again is the same unknown and states nothing.

- `natural_total_quotient(a, k)`, with `k` above zero, is one unknown `q` with two facts, `a - k*q
  >= 0` and `k*q - a + k - 1 >= 0`. The term of `div(a, k)` is `q`, and the
  term of `natural_total_remainder(a, k)` is `a - k*q`. A `natural_total_quotient` and a `natural_total_remainder` of the same `a` by the
  same `k` share one `q`.
- `floored_quotient(x, m)`, with `m` above zero, is two unknowns `u` and `v`, made as
  those of an atom of type `Integer` are, and `q` is `u - v`. It has the same two
  facts, `x - m*q >= 0` and `m*q - x + m - 1 >= 0`. The term of `floored_quotient(x,
  m)` is `q`, and the term of `int_mod(x, m)`, which is of type `Natural`, is `x -
  m*q`. The two share one `q`, as `div` and `rem` do.
- `integer_total_quotient(x, k)`, with `k` not zero and `n` the distance of `k` from zero, is
  two unknowns `u` and `v` again, and `q` is `u - v`, the quotient of `x` by
  `n`. It has two guarded facts. The first has the guard `x` and the terms `x -
  n*q` and `n*q - x + n - 1`, in that order: at or above zero the quotient is
  rounded down. The second has the guard `-x - 1` and the terms `n*q - x` and
  `x - n*q + n - 1`: below zero it is rounded up. The term of `integer_total_quotient(x, k)`
  is `q` when `k` is above zero and `-q` when it is below. The term of
  `integer_total_remainder(x, k)` is `x - n*q` for both. An `integer_total_quotient` and an `integer_total_remainder` of the
  same `x` share one `q` when their literals are at the same distance from
  zero, so `k` and `-k` share it.

A quotient of one kind is never the unknown of another: `natural_total_quotient(a, 2)` and
`half(a)` are two unknowns.

Every unknown of the integer sort carries `x >= 0`. It is not a fact of the
problem and has no number. An unknown of the rational sort carries nothing.
That a part is above zero is a strict fact of the problem, `p > 0`, stated for
every `Part` atom and every product, and it has a number like any other fact.

**Problems that are refused.** A problem is refused before any step when:

- a term names an unknown the problem does not have;
- a term is not written as above: an unknown named twice, unknowns out of the
  order of their numbers, or a coefficient zero;
- the rational sort is given to an unknown the problem does not have, or a
  fact the problem does not have is marked strict;
- a fact or a difference names unknowns of both sorts;
- a strict fact names an unknown of the integer sort;
- the guard or a term of a guarded fact names an unknown of the rational sort.

A refused problem has no proof and no counterexample. It is a fault of the
compiler.

**Numbering.** Unknowns are numbered from zero in the order the reading first
meets them. The hypotheses are read in the order of the scope, then the ones
the checker makes of them (above), and the negated goal last. A hole of a
function type stands under its parameters (section 3), so they are the last
hypotheses of the scope. `Not(P)` is a goal of function type that stands as it
is written: `P` is read after all the others, and nothing after it. The two sides of a proposition are read left, then
right. The
arguments of an interpreted call are read left to right, and the unknown the
call makes comes after theirs. A call that was met before makes no unknown,
and its arguments are still read. The arguments of an atom are not read, and
a `natural_product` by the literal zero reads its other argument as any `natural_product` by a literal
does: `truncated_difference(a, b)` gives the unknowns of `a`, those of
`b`, then `d`, `natural_total_quotient(a, k)` those of `a`, then `q`, and `size(Array(T, n))`
those of `size(T)`, those of `n`, then `s`. The two unknowns of an
integer of either sign are numbered together, `u` and then `v`. Facts are
numbered from zero in the order they are stated, strict or not, in one list.
Differences are numbered from zero in their own list, and guarded facts in
theirs. A hypothesis that is a guarded fact is read where it stands among
the hypotheses: the two sides of `G` first, then the two sides of `R`. What
a `truncated_difference`, a quotient or an integer of either sign met there states comes
first, and the guarded fact then takes the next number of its list. A
certificate uses it by *Use*, with a fact in hand that is its guard, as it
uses the guarded facts of a `truncated_difference`. The facts of a `half` and of a quotient are stated when its unknown is
made, so they come before the facts of the proposition that is being read. The
guarded facts of a `truncated_difference`, of an `integer_total_quotient` and of a `size(Array(T, n))` are
stated at that same point, in their list. The bounds are stated last, after the negated goal, in one pass in
the order of the unknowns: `2^w - 1 - u >= 0` for an atom `natural(x)` and for an
`integer(x)` of a signed type, and `p > 0` for a `Part` atom and for a product.
At a width that is not closed the bound of an atom `natural(x)` is the one fact
`p - 1 - u >= 0`, and that of an atom `integer(x)` of a signed type, `u - v`, the
two facts `u - v + h >= 0` and then `h - 1 - (u - v) >= 0`, each in the place
of its unknown. The term `p` or `h` is read there, so an atom it is not one of
before is a new unknown, numbered after every unknown the pass started with,
and has no bound.

A step names a fact in one of three ways: a fact of the problem by its number;
the `x >= 0` of an unknown of the integer sort by the number of the unknown; a
derived fact by its number. Derived facts are numbered from zero along a
branch, from the root down. A step that derives `n` facts gives them the next
`n` numbers, in order. Each side of a split starts with the facts derived above
the split and with one more, which has the same number on both sides. What one
side derives is not in scope on the other.

**Facts in hand.** A fact in hand is a term, strict or not, and a sort.

- A fact of the problem is of the rational sort when it is strict or names an
  unknown of the rational sort. Otherwise it is of the integer sort. So a fact
  with no unknown is of the integer sort when it is not strict, and of the
  rational sort when it is. It is strict when the problem says so.
- The `x >= 0` of an unknown of the integer sort is the term `x`, not strict,
  of the integer sort. An unknown of the rational sort has none, and a step
  that names one is refused.
- A derived fact has the sort of the step that derived it.

A fact of the integer sort has whole coefficients and a whole constant, and is
never strict. A derived fact of the rational sort may have fractions as
coefficients and as constant.

A step over integers reads a fact of the integer sort and no other. A step over
rationals reads a fact of the rational sort, and a fact of the problem that has
no unknown. A step that names a fact that is not in scope, or one it does not
read, is refused, even where it multiplies that fact by zero.

**Steps over integers.**

- *Add.* It names facts, each with a natural number. It derives one fact of the
  integer sort: the sum of the terms, each times its number. With no fact named
  it derives `0 >= 0`.
- *Divide.* It names one fact and a natural number `d`. `d` is above zero and
  divides every coefficient of the fact. It derives one fact of the integer
  sort: each coefficient divided by `d`, and the constant divided by `d` and
  rounded towards minus infinity. A fact with no unknown is divided by any `d`
  above zero.
- *Split.* It gives a term `t` and a whole number `c`. `t` names no unknown of
  the rational sort. It has two sides. The low side starts with the fact `c - t
  >= 0`, the high side with the fact `t - c - 1 >= 0`, both of the integer
  sort. The certificate holds when both sides hold.
- *Use.* It names a guarded fact of the problem and one fact in hand, of the
  integer sort. The fact in hand is the guard itself, the same term. It derives
  each term of the guarded fact, in order, as a fact of the integer sort.

**Steps over rationals.**

- *Add over rationals.* It names facts, each with a rational that is not below
  zero. It derives one fact of the rational sort. Its constant is the sum of
  the constants, each times its multiplier, and its coefficient for an unknown
  is the sum of the coefficients, each times its multiplier, exact. An unknown
  whose coefficient comes to zero is not in the fact. Nothing is scaled back to
  whole numbers. The fact is strict when one of the facts with a multiplier
  above zero is strict. A fact with multiplier zero adds nothing and no
  strictness. With no fact named it derives `0 >= 0`.
- *Split over rationals.* It gives a term `t` and a rational `c`. `t` names no
  unknown of the integer sort. The low side starts with the fact `c - t >= 0`,
  not strict. The high side starts with the fact `t - c > 0`, strict. Both are
  of the rational sort. Nothing is added to `c`.

The term of a split, of either sort, is written as a term of the problem is. A
split whose term is not so written, or names an unknown the problem does not
have, refuses the certificate.

No step over rationals rounds. *Divide* reads no fact of the rational sort, so
a certificate that rounds an inequality with a rational unknown in it is
refused.

**Ends.** A branch ends in one of three ways. An end reads any fact in scope,
of the sort it asks, and an end that names a fact that is not in scope is
refused, as a step is.

- *At a constant below zero.* It names one fact in hand, of either sort, strict
  or not. The fact has no unknown and its constant is below zero.
- *At `0 < 0`.* It names one fact in hand of the rational sort. The fact is
  strict, has no unknown, and its constant is zero or below.
- *At a difference.* It names a difference `t` of the problem and two facts in
  hand, each of either sort, strict or not. The term of the first is `t` and
  the term of the second is `-t`. The two are named in that order. Only the two
  terms are compared: the two facts need not be of one sort, nor of the sort of
  the difference.

The root of a certificate is at depth 0, and each step is one deeper than the
step it stands under. A certificate is nested at most 10,000 steps deep: a step
at depth 10,001 is the first that is refused, as a limit of the compiler.

**A difference over rationals.** `t != 0` over rationals holds when `t` is
below zero or above zero. The procedure reads a difference only when the values
it found make `t` zero. It then decides the problem twice, once with `-t > 0`
and once with `t > 0`. A solution of either is a counterexample. When neither
has one, the certificate is a split over rationals on `-t` at zero. Its high
side holds `-t > 0` and is the first refutation. Its low side holds `t >= 0`
and is a split over rationals on `t` at zero. The high side of that one holds
`t > 0` and is the second refutation. Its low side holds `-t >= 0`, and ends at
the difference, with `t >= 0` and `-t >= 0` in hand. A certificate may also end
at a difference with no split, where both facts are in hand already.

**A counterexample** gives each unknown of the integer sort a natural number
and each unknown of the rational sort a rational. A rational is shown as `m/n`
in lowest terms, and as `m` when `n` is one. An atom of type `Integer` is shown as
the integer `u - v` of its two unknowns, and an `integer(x)` of a signed type of
`w` bits as `u - 2^(w - 1)`.

In the core the filled hole is a `decided` term (section 3): the goal, the
hypotheses its certificate names and the certificate. The hypotheses it holds
are among those of the scope, the equations of the steps of the contents and
the ones the checker made of them, in that order, all terms under the locals
the term is closed over. The problem of the certificate is the reading of
those hypotheses, numbered as above, with no hypothesis the term does not
hold. The `P` of a goal `Not(P)` is not among them: who checks the term reads
it off the goal, after the ones it holds. The
certificate speaks of the atoms as unknown
numbers, so it stays valid whatever the atoms turn out to be later. Two
`decided` terms with the same goal are the same term, whatever they used and
wherever each was decided: conversion compares the goals of the two, and
nothing else of them. So `nth(items, index, _)` written twice is one value,
and so is the bound a read at an index decides and the `_` of a lemma that
asks the same fact one line before. It produces no code, like every other
proof.

**The reading is compared.** A certificate names unknowns, facts,
differences and guarded facts by number, so it means something only over the
problem it was found for. The `decided` term holds that problem beside each
certificate: the number of unknowns, the unknowns of the rational sort, the
facts with the strict ones marked, the differences and the guarded facts, as
the checker read them. Who checks the term reads the problem again, from the
goal and the hypotheses the term holds and from nothing else, and runs the
certificate on its own reading. The problem the term holds proves nothing
and is never run on: it is compared with that reading, before any step. The
two are the same when they have the same facts in the same order, strict in
the same places, the same differences, the same guarded facts, the same
number of unknowns and the same unknowns of the rational sort. When they
differ the term is refused, whether or not the certificate would hold on
either one, and the refusal is its own (LUS7001, "reads another problem"):
it names the first statement that differs, a fact, a difference or a guarded
fact by its number, what it was read from, the hypothesis of that number,
the goal or the bounds, and how many unknowns each reading has. Where every
statement is the same it names the first unknown that differs. So two
readers that number the unknowns apart are told at the first difference,
and no certificate holds by naming only the unknowns they agree on.

**Contents.** The content of an array is the list of the contents of its cells
(section 2.10), and what a read needs is the content at an index. Before a goal
is decided, and before a read is checked, the checker brings every `content_at`
and every `length` of a content to a constructor where it can, by these steps.
Each asks 3.1 for its condition and uses the decided proof:

- `content_at(update(c, i, v), j)` is `v` when 3.1 decides `Equal(i, j)` and
  `NaturalLess(j, length(c))`, and `content_at(c, j)` when it decides `Not(Equal(i, j))`;
- `content_at(append(l, r), i)` is `content_at(l, i)` when 3.1 decides `NaturalLess(i,
  length(l))`, and `content_at(r, sub(i, length(l)))` when it decides
  `NaturalLessOrEqual(length(l), i)`;
- `content_at([e; n], i)` is `e` when 3.1 decides `NaturalLess(i, n)`;
- `content_at(take(n, c), i)` is `content_at(c, i)` when 3.1 decides `NaturalLess(i,
  n)`, and `content_at(drop(n, c), i)` is `content_at(c, add(n, i))`;
- `content_at(contents(items), i)` is `.Initialized(nth(items, i, p))` when 3.1
  decides `p: NaturalLess(i, length(items))`;
- `length(update(c, i, v))` is `length(c)`, `length(append(l, r))` is
  `natural_sum(length(l), length(r))`, `length([e; n])` is `n`,
  `length(contents(items))` is `length(items)`, `length(take(n, c))` is `n`
  when 3.1 decides `NaturalLessOrEqual(n, length(c))` and `truncated_difference(length(c), truncated_difference(length(c), n))`
  where it does not, `length(drop(n, c))` is `truncated_difference(length(c), n)`,
  `length(set_nth(items, i, v))` is `length(items)`, and `length(a)` of an
  erased `Array(T, n)` is `n` (section 2.10).

The length of a list given for an array is a goal of these steps, and the
list carries its decided proof, erased (section 2.10).

When 3.1 decides neither `Equal(i, j)` nor its negation, the goal is checked
twice, once under each, as 3.1 splits a `truncated_difference`. It holds when both sides hold,
or give the constructor it needs. Otherwise the error shows the side that fails
and its counterexample (LUS4008). A goal that needs more than eight such splits
is refused as a limit of the compiler, not of the language (LUS9006): the error
shows the goal and each pair of indices that was not decided.

**`Full`.** `Full(content)` of the prelude says that a content is full:

```
public Filled = function (T: Type = _, value: T) -> ghost Type { FilledRep(layout(T), rep(value)) };

public Full = ghost type (T: Type = _, content: Content(T)) {
    public Full(value: T = _, filled: Filled(value)): Self(.Initialized(value)),
};
```

It is a goal form, and a read asks it with no word (section 2.10). It holds
when the closure of 3.2 over the content, after the steps above, holds a term
`.Initialized(v)`, and `Filled(v)` holds; then `v` is what the read gives. Where
the steps split on an equality of indices and each side holds `.Initialized` of a
value of its own, it holds when `Filled` holds of each: the proof is the
`match` of the split, with `.Full` of the value of the side in each branch,
and the read gives a value of which the equation it states is all that is
known. Where no step reaches a constructor, the content `content_at(cells, i)` is full when
`cells` is a list of cells of a type `Array(U, n)`, `Filled` of it holds, and
3.1 decides `NaturalLess(i, length(cells))`: an array in hand at an index that is not
known (section 2.10). The proof is `content_of_filled_cells_is_full` of the prelude, which takes the
proof of `Filled`, `held(cells)` for a value in hand, as `FilledCells(cells)`,
which it computes to. Any other content that is `.Uninitialized`, or that is stuck
on something no step reaches, is not full, and the read is LUS4005. A content
that is the `match` of a scrutinee over what the branches left (section 2.6)
is full under a `match` on that scrutinee again.

**`Filled`.** `Filled(value)`, with `value: T`, says that every cell of every
array in `value` is full, at any depth. It is the second field of `.Full`, so
`Full` is deep: `.Initialized(cells)` of an array whose cells are not known is not
full. It is a definition over the value seen through the layout of `T`
(section 2.10): `FilledRep` of an array is `.Initialized` of a filled value at each
cell, of a record each field with bytes, of a type of several constructors
the record of the one the value is, and of a scalar `Unit`. A hole of that
type is decided by looking at `T` and then at the value (LUS4005 when it
fails), as `Valid` is, and the checker writes the proof its
reading amounts to, with the lemmas of the prelude:

- at a type that holds no array, every value is filled. A type holds an array
  when it is an `Array`, or a field in the program of a tuple type or of a
  constructor of a `type` holds one, or it is `Unaligned` of such a type. An
  address holds none, whatever it points to, and neither does a function
  type. The proof is `value_without_array_is_filled(value, .Reflexivity)`: `has_array(layout(T))`
  computes to `.No`. Where the layout of `T` does not compute, the reading
  goes on below;
- at an `Array(U, n)`, the value is the list of the contents of its cells, and
  it is filled when each is `.Initialized(x)` with `x` filled at `U`. The list is
  read as it is written: a list written out cell by cell; `contents(l)`,
  whose cells are full, with each value of `l` filled at `U`, which every
  value is where `U` holds no array; `append(a, b)`, both; `replicate(k, c)`,
  the cell `c`; `take(k, a)` and `drop(k, a)`, the list `a`; `update(a, i,
  c)`, the list `a` and the cell `c`. A cell `.Uninitialized` fails it;
- `nth(items, i, in_bounds)`, the element of a list at an index that may not
  be known, is filled when every value of `items` is, read as `contents(items)`
  is read. It is the value a read of `c[i]` reaches, with `c` an array of
  arrays and `i` not known;
- at a tuple type and at a `type` whose layout computes, a value written
  out is read field by field, each field in the program at its type. Where
  the layout is stuck (section 2.10), `Filled` does not compute, and only a
  fact gives it;
- at `Unaligned(U)`, `pack(x)` is read at `U`;
- a fact in scope answers for what is not written: `Filled(v)` of that value,
  or of that list of cells, and `function (value: T) -> Filled(value)` of
  every value of `T`;
- a value in hand is filled (section 2.10): the proof is `held(value)`, a
  declaration of the prelude that only the checker writes, and the kernel
  takes it of a value in hand alone;
- a type whose layout is not known, a type variable among them, may hold an
  array: nothing is decided of it without such a fact.

Each form of a list of cells is a lemma, proved in the prelude over
`FilledCells(U, cells)`, which `Filled` of an `Array(U, n)` computes to:
`prepend_keeps_cells_filled`, `append_keeps_cells_filled`, `contents_of_solid_type_are_filled` with `Solid(U)`,
`replicate_of_filled_is_filled`, `take_keeps_cells_filled`, `drop_keeps_cells_filled` and `update_with_filled_keeps_cells_filled`, and
`element_of_filled_contents_is_filled` of an element, from `FilledCells(U, contents(items))`. A
value written out is the tuple of the proofs of its fields with bytes. The
proof is a term, and the kernel types it against the goal.

```
public Solid = function (T: Type) -> ghost Type { function (value: ghost T) -> Filled(value) };
```

`Solid(T)` is that fact of every value of `T`. It is a definition: a hole of
that type is the hole of `Filled` under its binder, decided when `T` holds no
array. The binder is erased, so the fact takes no value: it holds at a type
of class `linear` as at one of class `free`. A generic function that reads a `T` whole takes `solid: Solid(T)`, and
a call at a type that is known leaves it to the checker: `get` of `array_list.lus`
and of `arc.lus`. A state that is an erased array which a loop fills carries
`filled: Filled(items)`, and the hole of each turn reads the `update` the
write left.

`content_at` and `update` are total: out of range, `content_at` is `.Uninitialized`
and `update` changes nothing. No proof stands inside them, so the congruence of
3.2 applies at every position. The bound of an index is owed by the path
(section 2.10), not by these functions. Each step is a lemma of the prelude,
`update_writes_its_index`, `append_keeps_left_contents` and the others, so what the
checker builds is a term the core checks, and the trusted base gains
`array_length` alone.

`get` in `array_list.lus`, whose signature is in section 2.3, is one read:

```
any_bound = element_ignores_bound_proof(held.items, index, in_bounds, _);
(got = vector.buffer[index])
```

`vector.buffer[index]` is read through the access to the buffer that `held` holds
(section 2.10), whose content is `append(contents(held.items), [.Uninitialized;
sub(natural(held.cap), natural(held.len))])`. The read owes `NaturalLess(natural(index),
natural(held.cap))`, which 3.1 decides from `in_bounds`, `length_ok` and `capacity_ok`. The
`append` step goes left and the `contents` step gives `.Initialized(nth(held.items,
natural(index), p))` with the decided `p`: the content is full, and `got` is that
element. `same` asks it with `in_bounds` in the place of `p`, and `any_bound`,
the instance of the lemma that says `nth` does not depend on its bound, closes
it by 3.2: its `_` is decided to the same `p`.

### 3.2 Decided equality

A hole whose expected type is `Equal(a, b)`, at any type, is decided by congruence
closure over the `Equal` hypotheses in scope. They come from where the ones of 3.1
do: erased variables, the facts `_` kept, erased fields of records in scope,
equations left by operators, the facts the checker states of the tokens in
scope, and the hypothesis `Equal(e, .C(fields))` of each branch (section 2.6),
where 3.1 reads it.
A lemma is no hypothesis: what it states is one only where the program calls
it, and the closure instantiates no lemma on the terms of the goal.

- Both sides and every hypothesis are first brought to normal form by
  computation. Computation includes the externs of `machine.lus` on literals
  (section 2.15), and the steps of the contents of 3.1. The closure itself does
  not compute. A value whose normal form is deeper than the checker goes is
  left out, a limit of 3.1: a goal not proved where one was left out is
  LUS9002, with no difference shown.
- The two sides are then compared as conversion compares them (section 2.3).
  When they are the same, `.Reflexivity` proves the goal and no hypothesis is read:
  what `.Reflexivity` proves where the program writes it, the hole finds. The closure
  is for what that comparison does not identify.
- `a` and `b` are equal when the hypotheses say so up to symmetry, transitivity
  and congruence: equal functions applied to equal arguments.
- Two `Natural` arguments in the same position count as equal when 3.1 decides
  `Equal(x, y)`, and so for two `Integer` and for two `Part`. It is asked, it never
  asks back.
- Congruence is taken at every argument position the type of the result
  does not mention. An argument whose binder is a proposition is skipped:
  `nth(items, i, p)` and `nth(items, j, q)` are equal where `i` and `j`
  are. Where the type of a later parameter mentions a position whose two
  arguments differ, the later argument of one call is cast to its type at
  the arguments of the other, along their equation (section 1.5), and is
  compared there with the argument of the other: `measure(xs)` and
  `measure(ys)`, with `xs: Array(u64, n)` and `ys: Array(u64, m)`, are equal
  where `Equal(n, m)` is and the cast of `xs` along it is equal to `ys`. The
  closure does not compute, so that cast is one the hypotheses or the goal
  name, and a cast of a cast is a term of its own. The proof is `congruence` of
  the function over the tuple of the arguments that differ, whose equality
  computes field by field (section 1.5).
- A field of a value that does not compute, `e.f`, is the function that takes
  the field applied to `e`, where the type of the field does not depend on the
  value: congruence is taken there, by `congruence` at `function (x) { x.f }`, so
  `e.f` and `d.f` are equal when `e` and `d` are. A field whose type depends on
  the value is one term, as an argument something depends on is.
- A hypothesis `Equal(e, (a, b))` between a value and a tuple written out says
  `Equal(e.f, a)` for each field `f` whose type does not depend on the value, by
  the same `congruence`. It is what a result taken apart leaves in scope: `(to =
  back) = with_address(..)` makes `back` the field `to` of the call.
- A goal between `contents(x)` and a list whose cells are all `.Initialized` is
  decided as the goal between `x` and the list of their values, as
  unification reads the two (section 2.3): the list of cells is `contents`
  of that list by computation, and `congruence` at `contents` proves the step.
- No congruence is taken under a call that is no term (rule 6 of 1.3): its
  result is a new value, and two such calls with equal arguments are not equal.
- The constructors of a `type` are injective, but `.Class` of a quotient,
  whose equality is that of its values' classes (section 1.5). A hypothesis `Equal(.C(a), .C(b))`
  between two values of one constructor says `Equal(a, b)` for each field whose
  type does not depend on the other fields, and the same again of a field
  that is itself written with a constructor: from `Equal(.Some(a), .Some(b))`
  the closure has `Equal(a, b)`. One side is written with the constructor, and
  the other is written with it or computes to it, as `first_or(.Prepend(entry,
  rest), .None)` computes to `.Some(entry.at)`. It is `cong` at the function
  that takes the field out. 3.1 reads the equation of a field too.
- The constructors of a `type` are disjoint. A hypothesis between two
  values of two constructors, `Equal(.Prepend(head, tail), .Nil)`, is a
  **contradiction**: it gives `Empty`, by the `match` with no branch on it
  (section 2.6). A contradiction in scope decides every goal of 3.1 and of
  3.2 there.
- The closure reads a hypothesis that two values differ, `Not(Equal(c, d))`
  at a type 3.1 does not read. A goal `Not(Equal(a, b))` is decided under its
  parameter: with `Equal(a, b)` among the hypotheses, it holds where the
  closure then makes the two sides of such a hypothesis equal. So from
  `Not(Equal(p, q))` and `Equal(r, q)` it has `Not(Equal(p, r))`. The proof is a
  term the core checks: the function of the equation that applies the
  hypothesis to the chain of the closure between `c` and `d`.
- A hypothesis `Not(Equal(c, d))` whose two sides the closure makes equal is a
  contradiction too. It decides every goal of 3.2 in scope: an equality,
  and a `Not` of one. A goal of 3.1 is decided by it only where the
  program brings the `Empty` into scope, `none: Empty = _;`.
- Both hold of what the closure makes equal: where the hypotheses say
  `Equal(e, .Some(a))` and `Equal(e, .Some(b))`, the two values written with a
  constructor are equal, and their equation is read as a hypothesis is.
  This is read again until it gives no new equation. The compiler takes
  apart at most 64 equations between constructors for one reading, a limit
  of the compiler and not of the language: a goal not proved where it bit
  is LUS9002 with a note, as at a limit of 3.1, and never a difference.
- Both hold of every `type`, one with an index too: they are how `Equal`
  computes (section 1.5). `Natural` and `Integer` are read by 3.1, which knows
  their constructors as numbers. A function
  call is not injective: `Equal(f(a), f(b))` says nothing of `a` and `b`.
- What the constructors say of a hypothesis of the scope is a fact of the
  scope, with its proof: a `decided` term of 3.1 that reads it holds it as
  it holds any hypothesis, so who checks the term reads the same problem.
  A parameter of a goal that is a function type is read as it stands, and
  its constructors say nothing more: no fact of the scope names a parameter.
- The chain proves the goal at the type the goal is stated at. The closure
  makes two terms equal whatever type a hypothesis states it at, and an
  erased array is also a `List(Content(T))` (section 2.10): a hypothesis
  between two arrays at that type proves nothing at `Array(T, n)`, and the
  goal is not decided by it. `equal_contents_give_equal_arrays` of the prelude goes from one to the
  other.
- A call of `bitwise` is read as it is written, and is not computed: it is
  the atom that 3.1 reads it as. Two of them are equal when their arguments
  are.

A contradiction decides goals and nothing else. A branch whose hypotheses
are contradictory still gives a value of its type, and the program writes
it: `match h { }` where `h` is the hypothesis between two constructors, and
`none: Empty = _; match none { }` where the contradiction comes from several
hypotheses. An empty branch body is not accepted.

The outcome is a proof or an error, with no heuristic, and the error shows the
two normal forms and the first place where they differ (LUS3002). The procedure
emits a term, a chain of `transitivity`, `symmetry` and `congruence` that the core checks, so it
adds nothing to the trusted base. Its arithmetic leaves are the `decided` terms
of 3.1.

A lemma is used by bringing the instance into scope: `grown =
length_of_append_is_sum_of_lengths(held.items, .Prepend(item, .Nil));` in `push` of `vec.lus`. The
program says which facts matter and the checker chains them. No rule about
`List` is built in. The one exception is the steps of the contents of 3.1: they
rewrite `content_at` and `length` over the lists that are the contents of
cells, which the checker makes itself, and each of them is a lemma of the
prelude, so the chain stays a term the core checks.

**The same address.** The search for a token compares the address a request
names with the address of each candidate (section 4.6). Two addresses are **the
same** when `Equal(p, q)` is decided here. Inside an array it is decided with 3.1:
`at_cell(at, i)` and `at_cell(at, j)` are the same when 3.1 decides `Equal(i, j)`,
and so for the `from` of an `at_offset`. Its count stands in the type of the
address, `Pointer(Array(T, count))`, so two ranges are compared at one count.
Where two ranges start at one place of one array, as their written addresses
say, their counts are the same when 3.1 decides `Equal` of the two, as the
lengths of two array types are (section 3.4). A range held at one count is then
the range at the other: the token is cast along the tuple of the count and of
the proof that the list of its content has that length, so the list stays as
it is. The two addresses are compared at one of the two counts, with the range
written by `at_offset` read at the other. So a program names the cells after
the cell at `k` either `truncated_difference(n, k + 1)` or as the cut leaves
them, `truncated_difference(truncated_difference(n, k), 1)`, and a mend takes such a range as a
piece of its cut. An address inside a range of a
range is brought to an address inside the array by the three laws of addresses
of `memory.lus` (section 2.10), which the checker states where it cuts. Two
addresses are **apart** when
the closure holds `Not(Equal(p, q))`, which the facts the checker states of the
tokens in scope give (section 4.6): `apart` of two accesses is stated where
the question names the address of each, in itself or through a hypothesis;
or when they are inside two fields of one record, read along their paths
from one address before any cell of an array, which are two cells; or when
they are two cells of one array at
indices 3.1 decides different, or two ranges of one array that 3.1 decides do
not overlap; or when they are the names of two cells of static memory (section
2.2), or addresses inside two of them, which the checker states of the two
names with no token asked; or when one is inside a cell of static memory and
the other is the address of a constant or inside one, since read-only static
data is no cell; or when one is written as `x.pointer` of a local with an address
(section 2.10), or as an address inside it, and the other is inside a cell of
static memory or a constant, since the cell of a local lives in the frame and
static data is no frame. A candidate proved at the address asked answers. Where none is
proved the same, a candidate whose address is not proved apart is LUS4008,
with the counterexample of 3.1: "I do not know that `p` is `q`: `p = 16`, `q
= 24`". Nothing is guessed either way.

### 3.3 No size

**A tag.** A `type` needs a tag when it has more than one constructor whose
result types unify: nothing but a tag then tells two of its values apart.
Whether two result types unify is asked as in 2.6, with the fields of both
constructors as variables. An equation left open counts as "may unify", so the
type needs a tag, and an error that rests on it shows the equation. `Option`
needs one: `.None` and `.Some` have the same result type. `Equal`, `Accessible` and
`Unit` have one constructor and need none, and neither does a type whose
indices leave one constructor at each instance, as `Holds` of `chain.lus`.
Such a type is laid out as one with a tag, less the tag: one layout for
every index (section 5).

The tag is what rule 2 of 1.3 asks: a `type` that is used once and needs a tag
is in the program, so `Option(Access(at, value))` is of class `linear`. A `type`
that is not used once and has no field in the program is of class `ghost`, whatever
its constructors: `Option(NaturalLess(a, b))` has no tag, and a `free type` over it has
one, as `Decision` and `Maybe` have.

**No size.** A type has no size when its layout, read with the classes of
the locals in scope, has no byte (section 2.10, section 5). That comes to:

- a type of class `tracked` or `ghost` has no size: a token, a fact, specification
  data, `Heap`, `Host`, `Region`, an `Access`. So a type variable `P: tracked
  Type` or `P: ghost Type` has none, and that sort is how a generic declaration
  states it of its content: the content of an invariant is a `P: tracked Type`
  (section 4.8), and a family of such types is a `function (n: Natural) -> tracked
  Type`;
- a declared type of class `free` or `linear` has the size the backend's table gives
  it: `u64` has eight bytes, and a `Pointer(T)` one word, whatever it points to.
  An `Array(T, n)` of a closed `n` has no size when `n` is 0 or `T` has none,
  and neither has an `Unaligned(T)` of a `T` with none;
- a tuple type has no size when every field in the program has none;
- a `type` of class `free` or `linear` has no size when every field in the program of
  every constructor has none and it needs no tag, or every constructor but
  one is never built, since it is then laid out as that one (section 5):
  `Result((gate: Gate), Exited)` has none. A `linear type` with one constructor
  and no field has no size. `Decision` and `Maybe` have one: their
  tag;
- a function type that runs has a size: a code address;
- a type whose layout is not known has one: a type variable whose sort is
  `Type`, `linear Type` or `free Type`, an array of a length that is no number, a
  type that holds itself in a field in the program, and `Text`, whose bytes
  are held behind a `Pointer` (section 2.2).

Class and size are two questions. The class says whether a value is in the
program and whether it is used once, and the size how many bytes it takes. A
type that is not in the program has no size: `Unit` is a `ghost type`. A type in
the program may have none: `Tok = linear type { Tok }` is of class `linear` and has
none. `u64` is `free` and has eight bytes,
and `stored: ghost u64` has none at that binder, since a binder held at `ghost` has no
bits. `Byte` is `free` and has one byte (section 2.10).

No size is what rule 5 of 1.3 and the rule that building, taking apart and
passing a value with no size produces nothing (section 5) read. A program
states it with `NoSize(T)` of the prelude:

```
public NoSize = function (T: Type) -> ghost Type { size_of(layout(T)) == 0 };
```

A hole of that type is proved by `.Reflexivity` where the size of `T` computes to
`ghost`, and by a fact in scope that says it, `NoSize(T)` or a function that gives
one, at the arguments a first-order match of its result against the goal
finds (LUS3003 otherwise, with the reason the type has a size). Conversion
knows no class of a local, so `NoSize(P)` of a type variable is not proved by
computation, whatever its sort: a generic declaration states no size by the
sort. To pin a layout at the declaration, state it: `tok_flat: NoSize(Tok) =
_;`.

### 3.4 Equal types

When a value of type `A` is used where `B` is expected, and the two are the
same type former applied to arguments that differ, the checker tries to prove
each pair of differing arguments equal by 3.1 and 3.2, and inserts the `cast`.
It does so only when both types are fully known, after the other arguments of
the call have been checked, and never for an argument of type `Type`, but for
one: where the two types at that argument are again one former that
unification takes apart, a `type`, `Pointer` or `Array`, the pairs that differ are
the arguments of that former, and the rule is read on them. On
failure the error is the ordinary type mismatch, followed by the equation it
could not prove.

The cast goes one argument at a time, left to right. With `A` as `F(a1, ...,
an)` and `B` as `F(b1, ..., bn)`, the step for position `i` has the family
`function (x) { F(b1, ..., x, ..., an) }`: the arguments before `i` already
replaced, the ones after not yet. For a pair inside a `Type` argument the
family has the outer formers around it: `function (x) { Pointer(Array(T, x)) }`.
Each family has to be a type by itself. When
the type of a later argument depends on position `i` it is not, and the checker
tries nothing else: the error is the ordinary mismatch, and the program writes
the `cast` with its `Family`. `F` is a `type`, a declared former, or a stuck
call of a type former. Tuple types and function types are compared as they are.

A family the checker writes names nothing of the scope that a lambda does
not capture (section 2.5). Where it would, the checker takes those values
out: the family takes first a tuple of them, `function (held: H, x: T(held))
{ .. }`, and the checker writes `cast_with` of the prelude, which gives the
family the tuple, in place of `cast`. A value is a variable with the fields
taken from it, `vector.items`, not the whole variable. The tuple also takes
each other value the family names whose type names one it takes, so the
family is typed where the tuple stands for them, and a decided hole of the
family that reads one, whole. A value the scope knows to be one taken, by a
`match` around it or a binding, is written as that one. The function of a
`congruence` that a move of 4.6 writes, and each `congruence` and `cast` of a proof the
checker writes for a hole or a request, is closed the same way, with
`congruence_with`. Both are erased: nothing of them runs.
`Pointer`, `Array` and `MachineInteger` are formers the checker knows, and each is
injective: unification takes `Pointer(A)` against `Pointer(B)` apart into one equation,
and `Array(T, m)` against `Array(U, n)` and `MachineInteger(s, w)` against `MachineInteger(t,
v)` into two, as it does a `type`.

```
// joined: Pointer(Array(T, count + extra)), and same: count + extra == capacity in scope
buffer: Pointer(Array(T, capacity)) = joined;
```

The binding wants a `Pointer(Array(T, capacity))`, whose length reads `capacity` by
`natural` (section 2.12). Unification takes `Pointer` and
`Array` apart, and the two lengths then differ: `natural(capacity)` against
`natural_sum(natural(count), natural(extra))`. That is arithmetic with `same` in scope, and
the checker inserts the cast. Where no hypothesis is needed there is no cast: `count +
{ capacity - count }` converts to `capacity`, as the `-` holds its bound (section 1.5).
Nothing runs either way: a `cast`
compiles to its argument (section 5). `cast` is still written where the target
type is written nowhere.

How the type of a token in scope is compared with the type a request asks is
section 4.6: there the address is compared, and the rest is found.

`Pointer(S)` of a some-type `S` against `Pointer(F(p))` of its full type is no cast:
`F(p)` is no argument of `Pointer(S)`, and no equation stands between them. Where
an access to the cell or the shell of its cut states `.Initialized(value)` and `p`
are the parameters `value` packs, the address is viewed at `F(p)` instead
(section 2.10). Where no token states the content, it is the ordinary
mismatch.

### 3.5 `Valid`

`Valid(T, bytes)` of `bytes.lus` says that `bytes`, a list of `size(T)`
contents of `Byte`, is a value of `T`. It is what `from_bytes` asks, and what
an access to bytes owes to be an access to a cell of `T` (section 2.10). It is
a definition, a type of one constructor that holds the value and what makes
the bytes that value:

```
public Valid = ghost type (T: Type, bytes: List(Content(Byte))) {
    public Valid(
        value: T,
        whole: Equal(whole(layout(T)), .Yes),
        long: length(bytes) == size(T),
        filled: Filled(value),
        bounded: Bounded(value),
        read: Reads(layout(T), rep(value), bytes, 0),
    ),
};
public from_bytes = ghost function (T: Type = _, bytes: List(Content(Byte)) = _, valid: Valid(T, bytes)) -> T {
    valid.value
};
```

- `whole(layout)` is `.Yes` where the bytes of a value give all of it: no
  field is erased or tracked, no scalar is the address of code, no type of
  several constructors goes without a tag, and no array of a count that is
  not zero holds cells of no size, at any depth. A type of class `ghost` or
  `tracked` is laid out with a field no byte holds (section 2.10), so it is
  not whole either. At the niche shape every record is read: a
  constructor of a value taken takes no byte, but a field of it held at
  `ghost` or `tracked` is a part the bytes do not give. A type that keeps such a part has no `Valid`, whichever
  constructor the bytes would choose: no bytes give a proof, a token or a
  function, the empty list is no value of a type of class `ghost`, and one list
  of bytes is the value of an array of cells of no size whatever its cells
  hold.
- `long` is the length (below).
- `filled` is `Filled(value)` of section 3.1: the value has no empty cell. A
  value with an empty cell may have the bytes of another: at
  `Array(Array(u8, 1), 1)`, `[.Uninitialized]` and `[.Initialized([.Uninitialized])]` are both one
  byte `.Uninitialized`.
- `bounded` is `Bounded(value)`: at each address of the value, at any depth,
  the number is not zero and a cell of the type it points to ends below
  `2^64` there, which a `Pointer` says of its number (section 2.10). `Bounded`
  reads the value through its layout, as `Filled` does, and asks nothing at
  any other scalar.
- `read` is `Reads(layout(T), rep(value), bytes, 0)`: the bytes at the place
  of each scalar of the value are its bytes, its word in the view of 2.10.
  The bytes of an integer are `number(low_byte(..))` of its pattern, so they
  are numbers: a piece of an address is no byte of an integer, and an integer
  is read from the bytes of an address only by `bytes.value` of each byte. A
  `Byte` is itself, any full byte. An address is its eight pieces, in order.
  An array has `n` cells, each read at its place. A type of the tag shape
  has the bytes of the number of its constructor, `digits(choice(..),
  tag)`, in its first `tag` bytes, lowest byte first, and the record of that
  constructor at `start`. A type of the niche shape has, for the `j`-th
  constructor that is not `held`, `digits(low + j, width)` at `at`, and the
  record of `held` for that one. Every
  other byte is free, and may be `.Uninitialized`: the padding of a record, the
  padding after a tag, and what a constructor leaves of the bytes of the
  largest one. Every target the compiler has puts the lowest byte first.

`from_bytes` is the value the proof holds. Two proofs of one list of bytes
hold one value: the type keeps every part of it, the value is filled, and the
bytes fix each scalar. The law `from_to_bytes` says it of the bytes of a
filled value.

A hole of type `Valid(T, bytes)` is filled by the checker, as `Splits` is: it
writes the proof as a term, which the kernel checks as it checks any term
(LUS3005 when it fails). It reads the value off the bytes by the layout of
`T`, then proves each field:

- the value: `item` where the bytes are `to_bytes(item)` at the type of
  `item`. Otherwise each scalar is made from the bytes at its place: an
  integer `from_numbers(values)` of the numbers there, a `Byte` the byte, an
  address `address_as(of, T = T)` of the address `of` whose eight pieces are
  there, in order, at the type `T` the `Pointer` points to, and a type with a tag
  the constructor its tag names: at the niche shape a value taken names its
  constructor, and any other `held`, whose record is then read. A tuple, a record
  and an array are made from their fields and cells. The tag is read from
  closed numbers: bytes that are full and whose numbers are not known choose
  no constructor, but for a tag that is the number of a variable (below). No
  list of numbers is an address: a number becomes an address by
  `with_address` or `from_exposed` only;
- `whole` and `read` by computation, with the lemmas that read a scalar made
  here back: `numbers_read_as_integer`, `numbers_at_read_as_integer` and `pieces_of_retyped_address_are_same`;
- `long` by 3.1 (below);
- `filled` as a hole of `Filled` is (section 3.1);
- `bounded` by the bound of each address (below).

A tag of one byte that is `bytes.number(n = t)`, with `t` a `u8` of the
scope, is read one constructor at a time, from the first: the proof is a
`match` on `t == i` for the number `i` of each constructor, whose `.Yes`
takes the equation apart, so that the bytes there have a closed tag and are
read as above. Each `.No` knows one more number below `t`, by `tag_after` of
`bytes.lus`, and past the last constructor `tag_past` asks that the facts in
scope keep `t` below the count of the constructors, a goal of 3.1. So with
`below: t < 2` in scope, `[.Initialized(bytes.number(n = t)),
.Initialized(bytes.number(n = x))]` is a value of `type { A(x: u8), B(y: u8) }`,
and with no such fact it is not (LUS3005). A tag of more bytes, and a
niche, are read from closed numbers only.

At a function type no bytes are a value, and at a type whose layout is not
known, a type variable, the hole is not decided. A fact in scope that is the
goal is the proof.

**The bytes of a value.** `to_bytes` of `bytes.lus` is a definition over
the layout of the type and the value seen through it (section 2.10):

```
public to_bytes = function (T: Type = _, item: T) -> List(Content(Byte)) {
    fit(size(T), serialize(layout(T), rep(item), 0))
};
public length_of_bytes_is_size = function (T: Type = _, item: T) -> length(to_bytes(item)) == size(T) { .. };
```

`serialize(layout, value, at)` gives each part of a size as many bytes as
its size, cut by `fit(count, bytes)`, which takes the first `count` bytes and
puts `.Uninitialized` past their end. So `length_of_bytes_is_size` is `length_of_fit_is_count`, by `fit` alone.
A scalar gives its word: an integer `machine_integer_bytes(x)`, the bytes of its
pattern, the lowest first, each `number(low_byte(..))`, where `low_byte(n)`
is the `u8` whose number is `natural_total_remainder(n, 256)` (the law `natural_low_byte`); a `Byte`
itself; an address its eight pieces. An array gives the bytes of each cell,
and `size_of` of the element `.Uninitialized` for an empty cell. A record gives each
field at its offset and `.Uninitialized` before it and after the last. A type of the
tag shape gives the bytes of the number of the constructor, `digits(choice(..),
tag)`, in its first `tag` bytes, then the record of that constructor at
`start`, and `.Uninitialized` past it. A type of the niche shape gives the record of
`held`, or for the `j`-th other constructor `digits(low + j, width)` at `at`
and `.Uninitialized` around it. A field that is erased or tracked gives nothing, as in
its layout. The checker reads a call of `to_bytes` as it is written: it
unfolds it only where conversion compares it with a term of another head, as
`length_of_bytes_is_size` asks.

The bytes of a value of a whole type read back as that value, whatever the
value is:

```
public serialized_value_reads_back = function (layout: Layout, value: Rep(layout), laid: Equal(laid_apart(layout, value), .Yes))
    -> Reads(layout, value, fit(size_of(layout), serialize(layout, value, 0)), 0) { .. };
public external layout_apart: function (T: Type = _, value: T, whole: Equal(whole(layout(T)), .Yes))
    -> Equal(laid_apart(layout(T), rep(value)), .Yes);
public to_bytes_reads_back = function (T: Type = _, item: T, whole: Equal(whole(layout(T)), .Yes))
    -> Reads(layout(T), rep(item), to_bytes(item), 0) { .. };
```

`laid_apart(layout, value)` says that the parts of the layout lie apart: each
field inside its record and after the one before it, the tag before the
fields, and each word as long as the size of its scalar. It computes on a
closed layout and a value whose words compute, and `serialized_value_reads_back` is
proved by induction on the layout. `layout_apart` says it of the layout of
every whole type, which is what section 5 computes: it is the one law of the
reading. So at the type of `item`, the checker proves `read` by
`to_bytes_reads_back` and `long` by `length_of_bytes_is_size`, and owes `Filled(item)` and
`Bounded(item)`, which a value in hand has (section 2.10). A value of a type
that is not whole is refused there too: reading it back would build the
part no byte holds.

At another type the bytes are read by the rules above as far as they are
known: on `to_bytes(value)` byte by byte, by the layout of the type of
`value`. The bytes of a field of `value` that is an address are the eight
pieces of that address, and the bytes of its padding are `.Uninitialized`. A field
of `value` that is erased or tracked has no bytes, as in its layout. A
`value` that is a written tuple or constructor is read field by field. The
bytes of a `value` whose type has a tag are known where `value` computes to
a constructor: the tag is the bytes of its number, the fields are read by
the layout of that constructor, and every other byte is `.Uninitialized`. Where it
does not compute to one, no rule reads its bytes at another type, and the
bytes of a `value` of the niche shape are known where it computes to a
constructor. A byte that no rule reads fails the hole, and the error names
it.

**The bytes of an array.** A `value` of an `Array(U, n)` is the list of the
contents of its cells (section 2.10), and a cell may be `.Uninitialized`. So its
bytes are read cell by cell, as the list is written: a list written out,
`append` and `replicate`. A cell `.Initialized(x)` is the bytes of `x`, read as the
bytes of any value of `U` are. A cell `.Uninitialized` is `size(U)` bytes `.Uninitialized`.
Of a cell that is not written, and of every cell from the first part of the
list that is not written on, nothing is known: the bytes are not known to be
full, and they fail the hole wherever the type asks a full byte. So the
bytes of `contents(l)` are not read one by one: at an integer type they are
not known to be numbers. The same holds of an array in a field of a `value`
that is not written out, at any depth. So `to_bytes(cells)` with `cells: ghost
Array(u8, 4)` is no `u32`: `[.Uninitialized; 4]` is such an array. A value in hand
(section 2.10) holds no empty cell, so at its own type its bytes are a value
and `from_bytes` of them is that array. At another type the cells of an
array that is not written out are not read: no value is made of them.

**The bound of an address.** A `Pointer(T)` says that its number is not zero and
that a cell of `T` at that number ends below `2^64` (section 2.10).
`Bounded` asks it of each address the value holds:

- an address the program has in hand (section 2.10), a variable held in the
  program or a field of one, has it: `held_bounded` of `bytes.lus` gives
  `Bounded` of a value in hand, and the kernel checks that the value is one,
  as it checks `held` (section 3.1);
- `address_as(of, T = T)`, the address `of: Pointer(U)` read at `Pointer(T)`, has it
  where `of` has, for `U`, and `size(T)` is at most `size(U)`:
  `retyped_smaller_address_keeps_bound`. At a larger `T` it keeps the low bound of `of`, and
  `address(of) + size(T) < power_of_two(64)` is a goal of 3.1 with the
  hypotheses in scope, as the length is: `retyped_address_is_bounded`. What `placed` gives
  of an access in scope is such a hypothesis;
- an address that is not in hand has the two bounds as goals of 3.1,
  `0 < natural(address(of))` and the one above: a parameter of an erased
  function, or of a function whose result is erased, is in no hand.

Otherwise the hole fails (LUS3005). The error names the address and the type
it is read at. The rule is read at every `Pointer` of the type: a field, an
element, the `Pointer` under an `Unaligned`, the field of a constructor that a
tag names, and the address in the record `held` of a type of the niche
shape.

The bytes of a value that is not written out hold the address of a field that
no term names: `to_bytes(item)` with `item: (count: u64, next: Pointer(U))` and no
more known of `item`. Where `item` is in hand, so is the field, and it is read
at any type no larger than `U`. To read it at a larger type, the program
reads the field first and states the bound of that address.

Every `Pointer(T)` made from bytes goes through `Valid`: `from_bytes` takes it,
and the access to bytes becomes the access to a cell by `as_value`, which
takes it. So a `Pointer` read from a cell of bytes, a `Pointer` field read through a
union, and a `Pointer` in a record copied by its bytes owe the bound here.

The pieces may be those of an erased address that no bound holds of:
`at_cell(at, i)` and `at_offset(at, from, count = k)` name an address at any
`i` and `from` (section 2.10). Such an address is in no hand, and the bound
is asked of it. A `Pointer` in the program is read from a cell, through an access
whose content is those bytes, and the content of an access holds the pieces of
an address only where a `Pointer` in the program was stored: by a write, or by
`copy_bytes` from such a cell. That `Pointer` was made by one of the ways of 2.10,
`index` and `slice` among them, which owe the bound. An equation that brings
the content to the pieces of `at_cell(at, i)` at another `i` is an equation
between the two addresses, and then the bound of one is the bound of the
other.

**`Kept`.** `Kept(T, bytes, part)` of `bytes.lus` is what `as_value` owes
beside `Valid` (section 4.6): an access at `part` to `bytes` may become the
access to a cell of `T`. The move writes no byte: the cell keeps the bytes it
had, and they are to be the bytes of the value the cell then holds. At part 1
they may hold more than the value has: a full byte where the value has
`.Uninitialized` is a byte forgotten, as `forget` forgets a cell. Below part 1
another holder may keep `bytes`, and `agree` makes the two contents one, so
they are the bytes of the value exactly. It is a definition, a type of two
constructors:

```
public Kept = ghost type (T: Type, bytes: List(Content(Byte)), part: Part) {
    public Alone(whole: Equal(whole(layout(T)), .Yes), alone: part == 1),
    public Exact(value: T, whole: Equal(whole(layout(T)), .Yes), filled: Filled(value),
        same: Equal(to_bytes(value), bytes)),
};
```

Either way the layout of `T` is whole (above): the bytes of a type that keeps
a part no byte holds are not the bytes of one value. A hole of that type is
filled by the checker as a hole of `Valid` is (LUS3005 when it fails). Where
the part is `1` by conversion it writes `.Alone`; a part that is a variable is
below 1. Otherwise it writes `.Exact` of the value the bytes are read as, by
the rules of `Valid`. `same` holds by computation where the bytes are
`to_bytes(value)`, and otherwise by a lemma:

```
public Pads = function (layout: Layout, value: Rep(layout), bytes: List(Content(Byte)), at: Natural) -> ghost Type { .. };
public read_and_padded_bytes_are_to_bytes = function (T: Type = _, item: T, bytes: List(Content(Byte)),
    whole: Equal(whole(layout(T)), .Yes), long: length(bytes) == size(T),
    read: Reads(layout(T), rep(item), bytes, 0), pads: Pads(layout(T), rep(item), bytes, 0))
    -> Equal(to_bytes(item), bytes) { .. };
```

`Pads` says that every byte the layout leaves free for the value is
`.Uninitialized`: the padding of a record or a tuple, the padding after a tag, what a
constructor leaves of the bytes of the largest one, and the bytes of an empty
cell. It computes on bytes written out, as `Reads` does, and
`read_and_padded_bytes_are_to_bytes` is proved from `read_and_padded_bytes_are_serialize`, by induction on the layout,
and `layout_apart`. So below part 1 a full byte where the type has padding is
refused, and at every part a piece of an address is no byte of an integer,
since `Valid` reads an integer from numbers only.

A program that wants the number of an address held as bytes reads the `Pointer`
and takes `address` of it, or reads each `Byte` and takes `bytes.value`:
neither is an instruction more than the load.

**An empty cell over bytes.** `as_uninitialized` owes no `Valid`. It owes
`whole: Equal(whole(layout(T)), .Yes)`: bytes keep no erased field, so they are
all of an empty cell of `T` only where the layout of `T` keeps every part.
The hole computes `whole` on a closed type, and at a type that is not closed
it is a premise of the function. At `(a: Atom, y: u8)`, with `Atom` of class
`ghost`, the layout is not whole, and the one byte, the byte of `y`, is an empty
`u8` again and no empty record (LUS3002): a record made over it would hold a
field `a` of its own beside the shell at `at`, which still holds the field
`a`.

**The number of a piece.** For `k` below 8, `natural(bytes.value(bytes.piece(of,
k)))` is `rem(div(nat(address(of)), pow2(mul(8, k))), 256)`: byte `k` of the
number of the address, the lowest byte first, which is the order of every
target the compiler has (section 0). `freeze_bytes` leaves that number where
it was given a piece: the byte it leaves there is `bytes.number` of it
(section 2.10). The law `value_piece` states the first, and the result
`pieces` of `freeze_bytes` the second. The equation exposes nothing, as
`address` does not.

Below part 1, the numbers of a list that ends the bytes past a stretch whose
count is no number are read as `Valid` reads them, and `same` holds only
where the type leaves no byte free there.

**`Plain`.** `Plain(T)` of `bytes.lus` says that every list of `size(T)`
numbers is a value of `T`:

```
public Plain = function (T: Type) -> ghost Type {
    function (values: List(u8), long: length(numbers(values)) == size(T))
        -> Valid(T, contents(numbers(values)))
};
```

It is a definition, and no judgment of its own: a hole of that type is the
hole of `Valid` under the two binders, with `long` in scope for the length
(below), and the kernel checks its proof as it checks any. The bytes are
numbers that are not known, read in order from the first. So the hole is
decided when `T` asks no more of each byte than to be a number or free: an
integer type, `Byte`, an `Unaligned` of one, and an array, a tuple or a record
of those, with their padding. It fails at a `Pointer`, since a number is no
address; at a type with a tag, of either shape, since the tag is read from
closed numbers; at a function type; at a field that is erased or
tracked; and at a type whose layout is not known. The error is LUS3005, and
says what the type asks there. A type variable has no `Plain` by a hole: a
generic function takes it as a premise, and a fact of that type in scope is
passed by name. It is what a source of bits that the program does not control
owes: `device.read` takes it (section 4.2).

At an array, `Valid(Array(E, n), contents(numbers(values)))`, the proof is
`array_of_plain_is_plain(E, n, sized, each)(values, long)`, with `array_of_plain_is_plain` proved in
`bytes.lus` by recursion over `n`: `each` is the proof at `E`, this same hole
under the two binders of `Plain(E)`, and `sized`, `NaturalLess(0, size(E))`, and
`long` are goals of 3.1, so no cell is written out, whatever `n` is. An array
of cells of no size has no cell, and is written out.

**The length.** The hole owes `Equal(length(bytes), size(T))` first, a goal of
3.1 with the hypotheses in scope: a list that is short or long fails there,
and so does one whose length 3.1 does not decide. The length is read off the
form of the list first, by the table of 2.10, so the content of an array is as
long as the array. The proof holds the same goal, with the lemmas of that
table as hypotheses: `length_of_append_is_sum_of_lengths`, `length_of_replicate_is_count` and
`contents_keep_length` of each part of the list. The error is LUS3005, with what
LUS3001 shows of the equation. A type that no bytes are a value of, and one
whose layout is not known, fail before the length is asked: there is no size
to compare with. `to_bytes(value)` at the type of `value` owes none:
`length_of_bytes_is_size` is its length.

Then the bytes are read as a written list, `append`, `replicate` and
`to_bytes(v)` give them. The bytes before the first stretch whose count is no
number have a place, and are read at it. Past that stretch no byte has one,
and no scalar is made there, but where the stretch is
`contents(numbers(values))` and ends the list: its numbers are read in order,
an integer `from_numbers` of `take(k, drop(i, values))`, by the lemma
`numbers_at_read_as_integer`, and a `Byte` `number_at(values, i)`, by `number_at_reads_as_byte`,
each with `i` below the length of `values` by 3.1. A byte of padding takes
any byte, so a type with padding is read so too.

### 3.6 Depth

`depth` is declared in the prelude:

```
public external depth: function (P: Type) -> Natural;
```

`depth(P)` is the largest bound of a `Mask` that the type `P` reaches (section
4.8). The checker computes it by looking at `P`:

- `Mask(thread, .At(b))` reaches `b`. A `Mask` at `.Top` is above every
  level, and a `Mask` whose bound does not reduce to `.At(b)` is not
  computed: each reaches `depth` of itself, an atom (below), so no level is
  decided above it;
- a `type` and a tuple type reach what the types of their fields reach, and
  nothing of their parameters but through a field. An applied declared former
  reaches what its parameters that are types reach, and a parameter that is a
  family of types what the family reaches under its binders. So an `At(P, v)`
  reaches what `P` reaches, and so do a `Pending(P, thread)` and a
  `Released(P, thread)`, tuples that hold one (section 4.10);
- a `type` that holds itself reaches, at `Self` with all the same parameters,
  nothing more than it already reaches, and at other parameters what it
  reaches there, read where the field stands: with `Step(back: Trade(P, Q,
  n), other: Self(9))`, `Far(3)` reaches 3 and then 9. A reach that does
  not end, as with `other: Self(.Successor(n))`, stops at a limit of the
  compiler, and the hole is not decided (LUS9002);
- a `type` met again at the same parameters, anywhere in the type, after
  it was read to its end reaches nothing it did not reach there: its bounds
  come where it was first read. Parameters that name a binder inside the
  type, a field before it or a binder of a function type, name another
  value at each place, and the `type` is read again there, but where it was
  read to its end at parameters that differ only in which such binders they
  name, the outermost first at both: there it reaches nothing more. A bound
  of that first reading that names such a binder is never below a level
  (below), and every other bound is the same at both places;
- a `match` that does not reduce reaches what each of its branches reaches.
  Met again inside a branch, on all the same terms, it adds nothing, as
  `Self` does. Met again on a variable that one of its branches bound, a
  piece of what it takes apart, with its other terms the same, it adds
  nothing either: a definition that calls itself on a piece gives there what
  it gives on the whole, by induction. A definition by recursion on more
  than one value, called again on pieces of each, adds nothing either: a
  term that is a variable a branch bound, in the place of one that reduces
  no further, is a piece too, as a definition by recursion on two numbers
  calls itself on the predecessors of both. Its other terms may differ too, where
  each reduces on neither side and no fact in scope has answered a part of
  the type: read on terms that do not reduce, its branches read the same
  whichever they are. `FilledRep` calls itself so, on a piece of the layout
  and on `value.head`. On any other terms it is read again, and a reach that
  does not end stops at the limit, as a `type`'s does. A call of a
  definition that does not reduce is not read: it is an atom (below);
- a function type that is erased or tracked reaches what the types of its
  binders and its result reach;
- a `Trade(Give, Get, bound)` reaches what `Give` and `Get` reach, and
  `bound`. Its kept part is not in its type: `trade.make` owes that the kept
  part reaches no `Mask` of a bound above `bound` (section 4.9);
- an `Invariant` reaches nothing, whatever its level: it is a fact, and what
  its content reaches is behind its level;
- a `proposition` reaches nothing, whatever it is made of: a proof of it is
  erased and is no token, and a `match` on it gives no field that is not a
  `proposition` (rule 4 of 1.3), so it gives no `Mask`. So `n <
  18446744073709551616` reaches nothing, though `<` on naturals calls itself
  on a piece of `n` alone;
- any other type reaches nothing, and the depth of a type that reaches no
  `Mask` is `ghost`.

`NaturalLess(depth(P), level)` is a goal form: it is what the level of an invariant
owes, a level above the depth of its content. A hole of that type is decided as
one `NaturalLess(bound, level)` for each bound that `P` reaches, each by 3.1, and `NaturalLess(0,
level)` when it reaches none. The bounds come in the order of the type: the
fields in order, and the constructors in order. A bound that is a binder
inside the type, the field `k` of `m: Mask(t, .At(k))`, is never below a
level.
Wherever else `depth(P)` stands in a goal of 3.1, it is computed: it is `ghost`
when `P` reaches no bound, that bound when it reaches one, and the larger of
the bounds when it reaches several. The larger of the first `k` bounds is one
unknown, named by those bounds, which two guarded facts tie to the larger of
the first `k - 1` and to the `k`-th, as `natural_maximum` is read (section
3.1): two calls of `depth` that reach the same bounds, and a `natural_maximum`
of the same two, are one unknown. A part of `P` that nothing
computes is one more bound, `depth` of that part, an atom, as in the goal
form: with `at: Pointer(T)`, `depth(Allocation(at, by = heap, part = part))` is `depth(T)`. A
bound that is a binder inside `P` leaves `depth(P)` an atom.
On
a type variable `depth(P)` is an atom of 3.1,
and so is `depth(R(value))` on an application of a variable, and `depth` of a
call of a definition that does not reduce, unless a fact in scope bounds
it: `NaturalLessOrEqual(depth(P), depth(Q))`, `NaturalLess(depth(P), .Successor(depth(Q)))`, or a function
type that ends in one. Where `P` is that part at an instance that matching
finds, as for a fact of 3.7, the part reaches what `Q` reaches there. A fact
whose bound is not a `depth(Q)` is a fact of 3.1 and bounds no part. The
decided term of the hole holds each fact that bounded a part. So the law
`shallow` of an allocator, `NaturalLess(depth(Owned(instance, at, part)),
.Successor(depth(T)))`, bounds the token of a cell by its type where the token is
`A.Owned(…)` and nothing computes it (section 4.7). So a generic
declaration takes the fact as a parameter, `deep: NaturalLess(depth(P), level)`, and a
call decides it at its `P`. `create` owes it of a content that is a family over
the name of its invariant, `deep: function (name: Name) -> NaturalLess(depth(P(name)),
level)`: a hole of that type is decided under `name` (section 4.8). When it
fails the error is LUS3006, with the `Mask` that is reached and where.

### 3.7 `Splits`

`Splits(T)` of the prelude says that an access to a cell of `T` may be split by
part: every token that a content of type `T` holds, at any depth, has a part.

```
public external Splits: function (T: Type) -> ghost Type;
```

It is what a split by part asks (section 4.6), so an access of a part below 1
never holds a token with no part, at any depth. A hole of that type is decided
by looking at `T`:

- an `Allocation`, a `Stake`, a `Seen` and a `Shell` have a part: each splits, and
  so does the token of an allocator, `A.Owned(instance, at, part)` with `A`
  an `Allocator`, whose `split` and `join` are in its record (section 4.7). A `Shell` holds the erased fields and the padding of a record,
  and no token;
- an `Access` to a cell of `U` has a part, and its content is split with it:
  it splits when `U` does;
- any other declared type of class `tracked` has no part and does not split: a
  `Host`, a `Prophecy`, an `Own`, a `Trade`, a `Cell`, a `SequentialCell`, a `Turn`;
- a declared type of class `free`, `linear` or `ghost` holds no token and splits. An
  `Array(T, n)` splits when `T` does;
- a `type` and a tuple type split when the type of every field of every
  constructor does, `Self` counting as one that does. A `Device` has a part
  and no field (section 4.2), so it splits. `Self` is the former at
  all the same parameters, the value parameters included: any other
  application of the former is read by the rules;
- a function type holds no token and splits;
- a `match` that does not reduce splits when each of its branches does,
  one met again read as in section 3.6;
- a type variable `T: free Type` or `T: ghost Type` splits, and so does an
  application of a variable whose type ends in `free Type` or `ghost Type`. On any other type
  variable `Splits(T)` is not decided, so a generic declaration takes the fact
  as a parameter, `splits: Splits(T)`, and a call decides it at its `T`.

When it fails the error is LUS4019, with the token that has no part: "the
content holds a `Prophecy`".

### 3.8 `Objective`

`Objective(P)` of the prelude says that the type `P` is **objective**: a `P`
does not depend on what a thread has seen (section 4.10). So what one thread
holds of it, any other thread holds as it is.

```
public external Objective: function (P: Type) -> ghost Type;
```

It is what `create` and `close` owe of the content of an invariant that any
thread opens (section 4.8), and what moves a token between two threads with no
memory order (section 4.10). A hole of that type is decided by looking at `P`,
as `depth(P)` is computed. No class is objective by itself: `Decision(In(v))` is of
class `free`, and its `.Yes` holds a fact of one thread. A sort is: the
first rule below.

- a type whose sort is `proposition` is objective, held as it is or at
  `ghost`, with no look inside it and no fact: a variable of `proposition
  Type`, a relation of an instance applied, `order.Less(a, b)`, a call that
  does not reduce of a definition declared `-> proposition Type`, and a
  `proposition type`. What a proposition holds was asked of it where it was
  declared (rule 4 of 1.3), and no fact of a thread is one (section 4.10);
- an `At(Q, v)` is objective, whatever `Q` is;
- an `Invariant`, a `Permanent`, a `Stake`, an `Own`, an `Allocation`, a `Cell`, a
  `SequentialCell`, a `Wrote` and a `Prophecy` are objective. A `Prophecy` says what
  the steps to come resolve it with, and a `SequentialCell` what the last write of
  its cell wrote: neither is of what one thread has seen;
- an `Access`, a `Frozen`, an `In`, a `Seen`, a `Turn` and a `Mask` are
  not: each says what its thread has seen;
- an `Acquires` and a `Releases` are not: each is of one thread. So a
  `Pending` and a `Released`, tuples that hold one, are not either;
- any other declared type of class `tracked` is not objective: a `Host`, a
  `Trade`;
- any other declared type of class `ghost` or `free` is objective: an `Exposed`, an
  integer type, a `Pointer`. It is a fact of no thread,
  or bytes;
- a declared type of class `linear` is objective when this list says so. A
  `Thread(R)` is: `join` is where its result becomes the joiner's. An
  `Array(T, n)` is objective when `T` is;
- a `type` and a tuple type of any class are objective when the type of every
  field of every constructor is, the erased fields included, `Self` counting
  as one that is. `Self` is the former at all the same parameters, as in
  section 3.7: any other application of the former is read by the rules. A
  `ArrayList` is not: it holds the `Access` to its buffer. A `Device` is: its
  constructor has no field (section 4.2);
- a sort is objective: a `Type` as a field holds no token;
- what an index of a type names does not count: `Objective` is decided on
  fields, never on the terms a type is applied to. `Equal(seen, seen)` is
  objective with `seen: In(v)`: a proof of a fact holds no resource, and a
  thread that has no `seen` in scope cannot name it (section 2.5);
- a function type holds no token and is objective: a lambda captures nothing
  that is not objective (section 2.5);
- a `match` that does not reduce is objective when each of its branches is,
  one met again read as in section 3.6;
- on a type variable of any sort, `T: free Type` included, on an application of
  a variable or of a projection, `algebra.Valid(value)`, and on a call of a
  definition that does not reduce, `Objective(P)` is not decided by looking.
  A hole of that type reads the facts `Objective` in scope, the erased
  variables and fields of that type: each says it of one type, and the hole
  asks them at every part of `P`, `P` itself included, before it looks at
  that part (section 3). So a generic declaration takes the fact as a
  parameter, `objective: Objective(P)`, and a call decides it at its `P`.

A type that is not objective is made so under a stamp: `At(Q, v)` is `Q` as a
thread that has seen `v` holds it (section 4.10). When the hole fails, the
error names the token that is not objective, and where it stands in `P`: "the
content holds an `Access`: put it under `At`".

**`Capturable`.** `Capturable(P)` of the prelude says that `P` is objective
held at `ghost`, as what a lambda captures is (section 2.5):

```
public external Capturable: function (P: Type) -> ghost Type;
```

It is decided as `Objective(P)` is, with one difference: a declared type of
class `tracked` counts as objective, since held at `ghost` a token is no resource
and gives no fact. A fact of class `ghost` that is of one thread, an `In`, is
still not: held at `ghost` it is still a fact. So `(n: u64, access: Access(at,
v))` is `Capturable` and not `Objective`, and `(n: u64, seen: In(v))` is
neither. A hole of that type is decided by looking at `P`; for a part it does
not decide, a fact `Capturable` in scope answers, and so does a fact
`Objective`, which says more. It is the fact a capture asks of a part it does
not decide (section 2.5), so a generic declaration whose lambdas capture a
value of a type it does not know takes it. What crosses to another thread
asks `Objective`.

### 3.9 The classical module

A proof of the core decides by cases on values it has: a `Decision` is a
test that runs, and `trichotomy` tells which of three claims holds (section
4.7). `classical.lus` of `std/` adds choice, and excluded middle proved from
it. No file of `std/` imports it, so a proof that does not import it,
directly or through a module it imports, rests on no classical assumption.

```
public Nonempty = proposition type (T: Type, objective: Objective(T) = _) {
    public Nonempty(value: T),
};

public external choice: ghost function (T: Type = _, objective: Objective(T) = _, nonempty: Nonempty(T)) -> T;

public excluded_middle = function (P: proposition Type) -> Or(P, Not(P)) { ... };
```

- `Nonempty(T)` is the proposition that `T` has a value. It holds a value of
  `T`, so it asks that `T` be objective (rule 4 of 1.3), decided at the `T`
  of each use. No fact of one thread is objective (section 3.8), so `choice`
  never gives a thread a fact of a view it has not seen.
- `choice` is the one `external` of the module: a value of every type that
  has one. Its `nonempty` is a proof, so two calls at one `T` are one value,
  whatever proofs they are given (section 1.5).
- `choice` is an erased function, so what it gives stands in erased
  positions only (section 1.2), and a `match` on it in code that runs is
  LUS4003 (rule 5 of 1.3). It has no equation: a `constant` that reaches it
  is stuck there (LUS2029), and so is a key (section 2.15). So it gives no
  value to the program, costs nothing when the program runs, and no layout
  depends on it.
- `excluded_middle` is proved from `choice` with no other assumption, by
  Diaconescu's argument as Lean proves it, a choice among propositions. A
  proposition chosen that is `Unit` or of which `P` holds, and one chosen
  that is `Empty` or of which `P` holds, are as they were asked, or `P`
  holds. Where they are as they were asked, `P` would make the two
  predicates one, since two propositions are equal where each implies the
  other and two functions where they are at every argument (section 1.5),
  so the two choices would be one, and `Unit == Empty` is a refutation.
- `excluded_middle` gives a proof: a `match` on the `Or` gives a proof (rule
  4 of 1.3). It decides no data, and a `Decision` still comes from a test
  that runs.

```lus
classical = std.classical;

// A claim that is not refuted holds.
not_refuted_holds = function (P: proposition Type, not_refuted: Not(Not(P))) -> P {
    match classical.excluded_middle(P) {
        .Left(proof) { proof }
        .Right(refutation) { match not_refuted(refutation) { } }
    }
};

pick = function (nonempty: classical.Nonempty(u64)) -> u64 {
    chosen: ghost u64 = classical.choice(nonempty);
    chosen     // error: an erased value where code runs (LUS4001)
};
```

## 4. Resources

### 4.1 Private constructors

`ArrayList`, `Stack` and `Thread(R)` are resources, and `Host`, `Access` and
`Allocation` are tokens. Two things make either. Its type is used once: it is
of class `linear`, in the program, or of class `tracked`, a token (section 1.1).
It is so by declaration (`Thread`, `Host`, `Access`) or by a field
(`ArrayList` holds the access and the `Allocation` of its buffer, and `Stack` the
tokens of its nodes). And no constructor is reachable: either the type is
declared with `external` and has no constructors, or its constructor is not
exported. Every value of such a type therefore comes out of a function, and
lands in a binder that the function's type controls.

A value of class `free` or `ghost` is no resource: it is copied, or it is not
counted.

A resource made of copyable data declares its class, `linear type`, and keeps its
constructor private. A token that a module makes is a `tracked type` with a
private constructor (section 2.4). The search never builds a value of either
(section 4.6): the module writes the constructor where it makes one.

### 4.2 The tokens of the library

A token is a value of a type of class `tracked` (section 1.1): it is
counted, and it is not in the program. A call never writes one: the checker
finds it (section 4.6). `Access` is in section 2.10. This section has the
other tokens that the library declares for memory, for effects, for hardware
and for threads. Those of invariants, of ghost state and of atomics are in
sections 4.8 to 4.10.

**`Host`.** `Host` is the right to do anything observable. It is a token
declared in `effects.lus`, and its index is the **trace**: the events done
so far, newest first. `main` takes it with nothing done, and gives it back
at the trace its body leaves, or gives the `Exited` of `exit` (below), or
either in a `Result`:

```
main = function (host: Host(.Nil)) -> (host: Host(_)) { ... };
main = function (host: Host(.Nil)) -> Exited { ... };
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { ... };
```

`main` has one of these types and no other (LUS6005). The `_` is a field of
the result with no name (section 2.3): what `main` did, which the checker
finds. A result `(host: Host(_))` is a tuple of class `tracked`, so the body
has no value, and the `Host` is found at each exit (section 2.5); in a
`Result` it is `.Ok(value = { })`.
`main` is the one of the root module, the file named on the
command line (section 5), and nothing calls it, itself included: a call of it
would get a second `Mask(invariant.first, .Top)` and a second access to each
cell of static memory (below). Nothing names it either but its definition: a
call, a `self` inside it, and its name as a value or in a type are LUS2041.

**Effects.** An effect is a function that takes the `Host` at a trace and
gives it back at that trace with what it did in front. So the order of two
effects is in their types: the second takes the `Host` that the first gave.
A declared function that runs and takes no token is a function of its
arguments (rule 6 of 1.3). `effects.lus` declares the events, the `Host`
and what takes it:

```
public Event = ghost type {
    public Read(descriptor: i32, bytes: List(u8)),
    public Wrote(descriptor: i32, bytes: List(u8)),
    public Put(text: Text),
    public Spawned,
    public Joined(did: List(Self)),
};

public external Host: function (done: List(Event)) -> tracked Type;

public external puts: function (
    done: List(Event),
    host: Host(done),
    text: Pointer(Text),
    bytes: ghost Text,
    part: Part,
    read: Access(text, bytes, part = part),
) -> (host: Host(.Prepend(.Put(bytes), done)), read);

public external fork_host: tracked function (done: List(Event), host: Host(done))
    -> (host: Host(.Prepend(.Spawned, done)), child: Host(.Nil));
public external join_host: tracked function (done: List(Event), did: List(Event), host: Host(done), child: Host(did))
    -> (host: Host(.Prepend(.Joined(did), done)));

public Exited = tracked type { };
public external exit: function (done: List(Event), host: Host(done), status: u64) -> Exited;

public open_heap = tracked function (done: List(Event), host: Host(done)) -> (host, heap: Heap) {
    (heap = .Heap)
};
public close_heap = tracked function (done: List(Event), host: Host(done), heap: Heap) -> (host) {
    .Heap = heap;
};
```

`Put` is a line `puts` wrote, `Read` and `Wrote` the bytes a call moved
through a descriptor, `Spawned` the start of a thread or a task, and
`Joined` its join, with what it did.
A call names `text` or `status` and nothing else: `puts(text = "hello");`.
The `Host` is found, `done` is found from it, and the `Host` comes back with
no name (section 2.7). `puts` writes its event in its type. `exit`,
`open_heap` and `close_heap` add none. `puts` reads the string through an
access of any part, which it gives back. For a string literal the `Frozen`
of the literal answers (section 4.6).

**A `Host` for each thread and each task.** `fork_host` gives a `Host` of
its own to a thread or a task that starts, at `.Nil`, and writes `.Spawned`
on the `Host` of the one that starts it. `join_host` takes the child's
`Host` back at what the child did, `did`, and writes `.Joined(did)`. Every
event of `did` happened between the `.Spawned` and the `.Joined(did)` that
bracket it, and two `Host`s between those points are not ordered: on one
thread this says less than what happened, never something false. A child
`Host` is a token, so it is joined: the trace of a child is never lost.
`threads.spawn` and `threads.join` write the same two events (below), and
so do the drivers of `driver.lus` for a task (section 4.11). The two say
what `.Spawned` and `.Joined` mean, and are `public`, so a runtime written in
the language uses them too.

A body that holds two `Host`s, its own and one it runs others on, sets one
aside: `set_aside(host)` gives an `Aside(done)`, `take_back` gives the
`Host` back with what was done on it in front, and `put_back` puts it
aside again with that. `Aside`'s constructor is private to `effects.lus`,
so the `Host` inside is found nowhere else (section 4.6), and the search
for a `Host` sees one (LUS4020). The three are tracked and no code.

**The trace of a function.** A function with effects takes `done:
List(Event), host: Host(done)` and gives `host: Host(append(_, done))`:

```lus
(Event, Host, puts) = std.effects;

greet = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) {
    puts(text = "hello");
    puts(text = "world");
};

main = function (host: Host(.Nil)) -> (host: Host(_)) {
    greet();
    greet();
};
```

`done` is implicit: a call finds it from the `Host` in scope. The `_` is a
field of the result with no name (section 2.3): what the body did, which the
checker finds at each exit. It is no part of the function's type, so a
caller knows that the trace it gets back is its own with something in
front, and not what. A function whose caller has to know its events writes
them, as `puts` does: `-> (host: Host(.Prepend(.Put("b"), .Prepend(.Put("a"),
done))))`, which conversion checks against what the body did.

**What a body did.** Where a result or a state of a loop asks
`Host(append(did, done))` with `did` not written, and the `Host` in scope is
`Host(held)`, `did` is what `held` has in front of `done`. Each `.Prepend` is
taken off in turn. An `append` whose front is stuck, what a callee did, is
kept whole, as one layer. A `match` stuck on its scrutinee, left by a
`match` of the program, is a `match` in `did`. On a path that gives an
`Exited`, `did` is the `match` with no branch on the `Exited` (section 2.6).
The checker proves `Equal(held, append(did, done))` with the lemmas of the
prelude, `append_with_empty_left_is_itself`, `prepend_same` with `append_prepend_front`,
`equal_tails_give_equal_appends`, `append_is_associative`, `symmetry` and `transitivity`, and casts the `Host` along
that proof (section 3.4). It never reduces `append` over a trace the program
holds: that trace may rest on a value read at run time, which the kernel
does not reduce over (rule 6 of 1.3). What is found is a field of the
body's own value. Nothing is inferred across functions.

**A long index is named.** Where a statement ends, each index of a token
it made that is built over the index before, `.Prepend(e, done)` of a trace or
`with_last(items, item)` of a `ArrayList`, is bound to an erased local with no name in
the program. A term written after it writes that local in the place of the
index, so a body of many effects writes each event once, and its size grows
as its statements do. Every reader reads the local as the index it stands
for, so nothing a program writes or proves changes.

**`Exited`.** `exit` ends the process with a status, and never returns. It
takes the `Host` at any trace and gives an `Exited`, which nothing else gives. `Exited`
has no constructor, and a `match` on one is an error (LUS2042), so nothing
is proved from it: the one thing done with one is to give it back. It is a
token, used once, so it is not dropped (LUS4001). A function that may stop
the program says so in its result, `Result(T, Exited)`, or `Exited` when
it never comes back, and its caller passes the `.Error` up with a binding
with exits (section 2.7), up to `main` if need be:

```lus
(Event, Host, Exited, exit) = std.effects;

first = function (found: Option(u64), done: List(Event), host: Host(done))
    -> Result((got: u64, host: Host(done)), Exited) {
    .Some(value = got) = found else { .None { .Error(reason = exit(status = 1)) } };
    .Ok(value = (got))
};

main = function (host: Host(.Nil)) -> Exited {
    .Ok(value = (got)) = first(found = .Some(value = 7)) else { .Error(reason) { reason } };
    exit(status = got)
};
```

So a signature that names no `Exited` never stops the program. A path that
gives an `Exited` never gets to its end, and leaves what it holds there
(section 2.6). `first` gives the `Host` back at the trace it took: the
path that does something never returns. No `.Error` of an `Exited` is ever built: `Result(T, Exited)`
has the layout of `T` (section 5).

A thread stops the program the same way. Its result says so: `R(state)` is
a `Result(T, Exited)`, which `join` gives to the thread that joins, and that
thread passes the `.Error` up as from any call. On the path that stops, `run` gives back neither
its `Host`, which `exit` took, nor its `Mask` and its `Blocking`: the path never gets to its
end, and the fields its tuple asks are owed to no one (section 2.6).

```
Summed = function (state: Half) -> Type { Result((total: u64, read: Access(state.values, state.items)), Exited) };

sum_half = function (state: Half, thread: ThreadId, done: List(Event), host: Host(done), root: Mask(thread, .Top), may: Blocking)
    -> (host: Host(append(_, done)), root, may, result: Summed(state)) {
    (values) = state;
    .Ok(value = (total)) = sum_of(values, count = 4) else {
        .Error(reason) { (result = .Error(reason)) }   // no `host`, no `root`, no `may`
    };
    (result = .Ok(value = (total)))
};
```

**`Heap`.** `Heap` is the state of `malloc`, the allocator of the library
(section 4.7). It is a token indexed by the instance of `malloc`, data of
`memory.lus`:

```
public external heap_instance: Name;
public Heap = tracked type (instance: Name = heap_instance) { public Heap };
```

The program has one `Heap`, so `malloc` has one instance, a constant
`Name`, the default of the index: `Heap` is `Heap(heap_instance)`, and a
call finds the instance from the `Heap` in scope, so a program that uses
`malloc` writes no name. No ghost state is made at it. A `Heap` says
nothing of memory, so one made from nothing proves nothing, and its
constructor is exported. `open_heap` gives
one for the `Host`, and `close_heap` takes one back. Both are tracked
functions with a body, so neither is code: `open_heap();` puts a `Heap` in
scope, with no name. Allocating and freeing take the `Heap` and give it
back, so a data-structure library depends on `Heap` and not on the `Host`.
The state of another allocator comes from what it is built on.

A value used once never comes from nothing. A declared or top-level value of
class `linear` or `tracked` is an error (section 2.2), and a function that gives
one gives a value that its caller uses once, whatever the function took.

**`Allocation`.** The right to free is a token apart from the access:

```
public Region = ghost type { Malloc, Libc };
public heap: Region = .Malloc;
public libc: Region = .Libc;
public external Allocation: function (T: Type = _, at: Pointer(T), by: Region = heap, part: Part = 1) -> tracked Type;
```

`Allocation(at, by = by, part = part)` is the right to free the allocation at `at`, which C
gave. `by` is the kind of that memory, a `Region`: erased data whose
constructors are not exported, so a program builds none. `heap` is memory
that `malloc` gave, which a `Heap` counts, and `libc` memory that another
function of C gave, which C's `free` takes back and no `Heap` counts. A
`Region` is no identity of an allocator: an allocator written in Luminus
declares the token of its own cells beside its record (section 4.7). An
`Allocation` has a part, as an access has. `Allocation(at)` is the whole
one, of `heap`, and only the whole one frees. So a value that holds an
`Allocation` is cut below 1 as one that holds an access is (section 2.10), and
what is shared is not freed until its parts are joined.

**Allocation.** An allocator gives and takes back cells by five operations,
the fields of `Allocator` (section 4.7). For `malloc` they are the externs
of `memory.lus` over `Heap(instance)`:

```
public external allocate: function (T: linear Type, instance: Name, state: Heap(instance), fits: Unit)
    -> (state, made: Option((at: Pointer(T), access: Access(at, .Uninitialized), allocation: Allocation(at))));

public external allocate_array: function (T: linear Type, instance: Name, state: Heap(instance), count: u64, fits: Unit)
    -> (
        state,
        made: Option((
            at: Pointer(Array(T, count)),
            access: Access(at, [.Uninitialized; count]),
            allocation: Allocation(at),
        )),
    );

public external resize_array: function (
    T: linear Type,
    n: Natural,
    instance: Name,
    state: Heap(instance),
    at: Pointer(Array(T, n)),
    cells: ghost Array(T, n),
    count: u64,
    spare: drop(count, cells) == [.Uninitialized; truncated_difference(n, count)],
    access: Access(at, cells),
    allocation: Allocation(at),
    fits: Unit,
) -> (
    state,
    made: Result(
        (
            to: Pointer(Array(T, count)),
            access: Access(to, append(take(count, cells), [.Uninitialized; truncated_difference(count, n)])),
            allocation: Allocation(to),
        ),
        (access: Access(at, cells), allocation: Allocation(at)),
    ),
);

public external deallocate: function (
    T: linear Type,
    instance: Name,
    state: Heap(instance),
    at: Pointer(T),
    access: Access(at, .Uninitialized),
    allocation: Allocation(at),
) -> (state);

public external deallocate_array: function (
    T: linear Type,
    n: Natural,
    instance: Name,
    state: Heap(instance),
    at: Pointer(Array(T, n)),
    access: Access(at, [.Uninitialized; n]),
    allocation: Allocation(at),
) -> (state);

public external move_array: function (
    T: linear Type,
    n: Natural,
    count: u64,
    same: count == n,
    cells: ghost Array(T, n),
    source: Pointer(Array(T, n)),
    target: Pointer(Array(T, n)),
    from: Access(source, cells),
    to: Access(target, [.Uninitialized; n]),
) -> (from: Access(source, [.Uninitialized; n]), to: Access(target, cells));
```

Each takes the `Heap` and gives it back as `state`, and a call names only
what is in the program: `memory.allocate(T = u64)`, `memory.deallocate(at = cell)`
(section 2.3). `instance` is found from the `Heap` in scope, and `fits`, the
premise of `malloc` on a type, is `Unit`, which a call finds. Both are
erased: they are there so that the five fill the record of `malloc` as they
are (section 4.7). The names are `allocate` and `deallocate`, and each
function of the family takes them as its stem: `allocate_array`,
`deallocate_array`, `deallocate_libc`. `free` is the word of a class (section
1.2).

- `allocate` is `malloc(size(T))`, with `T` known after monomorphization.
  `allocate_array` is `malloc` of `count` times `size(T)`, the product checked.
  `made` is `.None` for a null from `malloc`, and for a count whose size
  does not fit.
- A cell that was made is `.Uninitialized`, and comes with its whole access and its
  `Allocation`.
- `deallocate` takes the three back: the address, the whole access with the
  content `.Uninitialized`, and the whole `Allocation`. A content of class `free` is
  forgotten where `.Uninitialized` is asked (section 2.10), so a cell of copyable
  data is freed as it is, and a cell that holds a value used once is not
  freed (LUS4006). `deallocate_array` asks every cell of its array `.Uninitialized`.
- `resize_array` is `realloc`. It asks the cells it may drop `.Uninitialized`, and
  gives a block of `count` cells at an address `to`, with the prefix that
  was kept and the cells that were added `.Uninitialized`. When it cannot, the
  access and the `Allocation` of `at` come back as they were, and the caller
  decides.
- `move_array` is `memmove` of `count` cells into an array that is
  `.Uninitialized`. It leaves the source `.Uninitialized`.

After a `deallocate` no access to the cell and no `Allocation` of it is in scope. A
read through the address is LUS4018, and so is a second `deallocate`: the address
is a word nobody can use (section 2.10).

**Sizes as words.** `size(T)` and `align(T)` are numbers of the checker. An
allocator written in Luminus moves its top by the size of a cell, so it has
them as words of the program:

```
public external size_word: function (T: Type) -> (n: u64, same: n == size(T));
public external align_word: function (T: Type) -> (n: u64, same: n == align(T));
```

A type is closed at each instance, so the backend writes each as a constant
of the instance, from its table of layouts (section 5). A type whose layout
waits on a count that runs, `Array(T, natural(count))`, has no constant: its
size is the count times `size_word(T)`, the product checked.

**Leaks.** Nothing drops a value used once, so nothing leaks without a word.
An `Allocation` left at the `}` of its scope is the usage error of 1.1 (section
2.7). `memory.leak` gives one up by name:

```
public external leak: tracked function (T: Type, at: Pointer(T), by: Region, part: Part, allocation: Allocation(at, by = by, part = part));
```

It takes an `Allocation` of any region and of any part, and gives nothing. Nobody
holds the whole `Allocation` again, so the allocation is never freed. A `main`
that returns has freed every cell it allocated, or leaked it by name, and
`close_heap` has nothing to count. The two other ways around are visible in
the source: an `unbounded` loop that never leaves, and a path that gives an
`Exited`.

**The stack.** An array in the frame whose length arrives when the program
runs is C99's variable-length array:

```
public external alloca: function (T: linear Type, count: u64)
    -> (at: Pointer(Array(T, count)), access: Access(at, .Uninitialized));
```

A call of `alloca` in code that runs is the cell of a local with an address
(section 2.10) of type `Array(T, natural(count))`, whose length runs: the
checker writes the call as that cell, so no call of `alloca` runs. The cell
is bound in front of the statement the call stands in, as a call that is no
term is (section 2.7), and its scope is the rest of the block. What the call
gives is the address and the whole access of the cell, empty, which 2.10
reads as `[.Uninitialized; natural(count)]` where that is asked; the frame mark stays
with the cell. There is no `Allocation`: nothing frees it. It ends at the `}` of
that block, as the cell of a local does and under the same conditions: there
the access has to be whole and in scope (LUS4019), and the content `.Uninitialized`
or of class `free` (LUS4006). The end uses the access. The address may outlive
the cell, as any `Pointer` may. In a loop body the cell ends at the end of each
turn, before `self(...)`, as the cell of any block of the body does. The
block saves the stack pointer where the cell starts and restores it at its
`}` (section 5), so the frame does not grow from turn to turn.

**C's memory.** `libc` is the kind of memory that another function of C
gave, and that C's `free` takes back. Nothing allocates in it from Luminus, so it has a
`deallocate_libc` and no `Allocator`:

```
public libc: Region = .Libc;
public external deallocate_libc: function (T: linear Type, at: Pointer(T), access: Access(at, .Uninitialized), allocation: Allocation(at, by = libc));
```

An `external` that gives memory gives the access to it, and its `Allocation` says
whose it is:

```lus
(Pointer, Access, Allocation, libc) = std.memory;
(Text) = std.effects;

external strdup: function (text: Pointer(Text), bytes: ghost Text, read: Access(text, bytes, part = _))
    -> (read, made: Option((copy: Pointer(Text), access: Access(copy, bytes), allocation: Allocation(copy, by = libc))));
```

The copy is freed with `deallocate_libc`. Its `Allocation(copy, by = libc)` does not answer
a request for an `Allocation(copy)`, so `memory.deallocate(at = copy)` is LUS4018. A
`Pointer` is never null, so an `external` that may give a null address declares
`Option(Pointer(T))`, as `strdup` does in its tuple (section 5).

**Static memory.** The access to a cell of static memory (section 2.2) is in
scope in `main` from its first statement, whole, with the content the cell
starts with, and with no name: with `public counter = memory.static(value =
0, T = u64);` it is `Access(counter, 0)`. A function that reads or writes the cell
takes the access as it takes any other, `read: Access(counter, value, part =
_)`, and `main` or what `main` called passes it on. Where no access to the
cell is in scope, a read or a write of it is LUS4018. Two cells of static
memory are apart, and so are such a cell and the cell of a local (section
3.2), so a read of one where only the access to another is in scope is
LUS4018 too, and never LUS4008. A constant has no
access: it gives its `Frozen` wherever its address is made (section 2.15).

**Devices.** The right to use a register of the hardware is a token of
`device.lus`, a `tracked type` whose constructor is not exported (sections
2.4 and 4.1):

```
public Device = tracked type (T: Type = _, at: Pointer(T), part: Part = 1) { Device };

public external read: function (T: free Type, at: Pointer(T), part: Part, device: Device(at, part),
                           plain: Plain(T))
    -> (got: T, device);

public external write: function (T: free Type, at: Pointer(T), part: Part, device: Device(at, part), value: T)
    -> (device);

public split_device = tracked function (T: Type, at: Pointer(T), p: Part, q: Part,
    device: Device(at, part_sum(p, q))) -> (left: Device(at, p), right: Device(at, q)) {
    .Device = device;
    (left = .Device, right = .Device)
};
public join_device = tracked function (T: Type, at: Pointer(T), p: Part, q: Part,
    left: Device(at, p), right: Device(at, q)) -> (device: Device(at, part_sum(p, q))) {
    .Device = left;
    .Device = right;
    (device = .Device)
};

public cut_device = tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), part: Part,
    k: Natural, within: k <= n, device: Device(at, part))
    -> (left: Device(at_offset(at, 0, count = k), part),
        right: Device(at_offset(at, k, count = truncated_difference(n, k)), part)) {
    .Device = device;
    (left = .Device, right = .Device)
};
public mend_device = tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), k: Natural,
    within: k <= n, part: Part,
    left: Device(at_offset(at, 0, count = k), part),
    right: Device(at_offset(at, k, count = truncated_difference(n, k)), part)) -> (device: Device(at, part)) {
    .Device = left;
    .Device = right;
    (device = .Device)
};
public as_cell_device = tracked function (T: linear Type, at: Pointer(Array(T, 1)), part: Part,
    device: Device(at, part)) -> (device: Device(at_cell(at, 0), part)) {
    .Device = device;
    (device = .Device)
};
public as_array_device = tracked function (T: linear Type, at: Pointer(Array(T, 1)), part: Part,
    device: Device(at_cell(at, 0), part)) -> (device: Device(at, part)) {
    .Device = device;
    (device = .Device)
};
```

A `Device` has a part and no field: it says nothing of what the register
holds, since the hardware changes the cell. So it is objective (section
3.8) and it splits (section 3.7). Only `device.lus` makes one or takes one
apart, and the six moves above are its definitions: each takes the
`Device` it is given apart and makes the ones it gives, as `open_heap` and
`close_heap` of `effects.lus` make and take a `Heap`. The checker writes
their calls (section 4.6).

A declared value whose type is a `Pointer(T)`, `external UART0: Pointer(u64);`, is a
symbol (section 2.2). Its `Device` is `.Device` at `(T, UART0, 1)`, whole:
the checker makes it, and it is in scope in `main` from its first statement,
with no name. No program writes it: a value of class `tracked` at the top
level is LUS2031 (section 2.2), and the constructor is not exported.
`device.read` and `device.write` take any
part of it and give it back. They are volatile: each is a load or a store
that is kept as it is written (section 5). A value read has no fact: the
result says nothing of `got`, since the hardware changes the cell.
`device.read` is no function of its arguments, so it takes a token (rule 6
of 1.3).

The hardware gives any bits, so a register is read at a type of which every
list of `size(T)` numbers is a value: `plain: Plain(T)` of `bytes.lus`
(section 3.5). It is an integer type, `Byte`, an `Unaligned` of one, and an
array, a tuple or a record of those. A `Pointer`, a type with a tag, of either
shape, and a function type are none: `device.read` at one is LUS3005.
`plain` is erased, and a call leaves it to the checker. A function that reads
at a type variable takes `plain: Plain(T)` and passes it on, `device.read(at,
plain = plain)`. `device.write` asks nothing of `T`: it stores a value that
the program has, and the hardware reads its bytes as numbers.

No `Access` is at a declared value: `UART0.dereference` is LUS4018. A `Device` is
cut by field, by range and by part, as an access is (section 4.6): a block
of registers is one record, declared once, and the `Device` of one register
is cut from the `Device` of the block.

**`Blocking`.** `Blocking` of `effects.lus` is the right to block the
thread: to wait on another agent, a peer, a lock holder or another thread,
that may never act. A wait that the clock or the hardware ends, `sleep_until` or
the read of a regular file, does not ask it. It is a token with no bytes:

```
public external Blocking: tracked Type;
```

There is one for each thread. `main` holds the first thread's from its first
statement, beside its `Host(.Nil)` (below), and a thread that `spawn` makes
gets its own, which `run` takes as `may` (below). A function that takes none
waits on nobody. What waits on another asks it and gives it back:

- `join` and `finish` of `threads.lus`, which wait for a thread to end;
- `lock` of `mutex.lus`, which waits on the thread that holds the mutex;
- `wait_bell` of `driver.lus`, which waits on whoever rings a bell, and
  `block_on`, which waits for what the tasks it runs asked (section 4.11):

  ```
  public external wait_bell: function (done: List(Event), host: Host(done), may: Blocking, ev: Pointer(Bell), listen: Listen(ev))
      -> (host: Host(append(_, done)), may, listen, rung: Rung(ev));
  ```

- a call of `system.lus` that may wait on a peer: `connect_tcp` and
  `open_file` take `may: Blocking`; `read_bytes`, `write_bytes`,
  `receive_bytes`, `send_bytes` and `accept_connection` take `may:
  May(waits)`, which is `Blocking` only on a descriptor of mode `.Blocking`;
  `wait_readable` and `wait_writable` take `may: Forever(milliseconds)`,
  which is `Blocking` only for a wait with no bound, and `wait_until`
  takes `may: Blocking` (section 6).

A step of a task takes no `Blocking`: the thread's is the driver's, and what
a task waits on goes through a request the driver performs with its own
(section 4.11).

**What `main` holds.** Four kinds of token are in scope in `main` from its
first statement, with no name: the access to each cell of static memory, the
`Device` of each declared value, the `Mask` of the first thread,
`Mask(invariant.first, .Top)` (section 4.8), and the `Blocking` of the first
thread.

**What `main` may leave.** At the `}` of `main` any token at an address inside
a cell of static memory, the `Device`s, the `Mask` of the first thread at
`.Top` and its `Blocking` may be left in scope: the access to the cell, an access to a field or
to a range of it, and its `Shell`. Those cells do not end, and the mask and the `Blocking` end with the thread. A cell of static memory
holds there `.Uninitialized` or a content of class `free`, as a local's cell does at
its `}` (LUS4006), and a content not known to be `.Uninitialized` counts as full: a value of class `linear` or a token left in one, a `Thread`,
the promise of a task, an `Open`, would outlive the program unused. Everything else that
`main` took or made is given back or used. The `Host` is given back, and any
other token left there is the usage error of 1.1 (LUS4001).

**Threads.** A thread is made by `spawn` and ended by `join`, both of
`threads.lus`. Its handle is a resource:

```
public external Thread: function (R: Type) -> linear Type;

public external spawn: function (
    S: Type,
    R: function (state: S) -> Type,
    state: S,
    plain: NoMask(S),
    done: List(Event),
    host: Host(done),
    run: function (state: S, thread: ThreadId, done: List(Event), host: Host(done), root: Mask(thread, .Top), may: Blocking)
        -> (host: Host(append(_, done)), root, may, result: R(state)),
) -> (host: Host(.Prepend(.Spawned, done)), made: Result(Thread(R(state)), (back: S, same: Equal(back, state))));

public external join: function (R: Type, thread: Thread(R), done: List(Event), host: Host(done), may: Blocking)
    -> (may, did: List(Event), host: Host(.Prepend(.Joined(did), done)), result: R);
```

- `plain` says that the state mentions no `Mask` or `Opened` (section
  4.8). A hole decides it at a type it looks at; generic
  code takes it as a parameter.

- `spawn` takes the state by move, tokens included, and the function to run
  on it. `run` is a plain function value (section 2.5): what it needs of the
  program is its `state`. There is no variable of a thread: what a thread
  owns is in the state it is spawned with. What goes into the state goes by
  move: a value of class `linear`, an access cut by range or split by part, an
  `Allocation`. The new thread holds each token as the thread that made it did. So
  a token that is not objective (section 3.8), an access, a `Frozen` or a part
  of a `Seen`, goes to a thread through `spawn`.
- The result type is a family over the state, `R(state)`. So a token that
  comes back speaks of the address that went in: an access in the result is
  `Access(state.values, ...)`.
- `spawn` and `join` are effects (above), and write their events as
  `fork_host` and `join_host` do. `spawn` gives the `Host` back with
  `.Spawned` in front, whether a thread was made or not, and `made` says
  which. `join` gives it back with `.Joined(did)` in front, where `did` is
  what the thread did: the handle does not say it, so it is a field of the
  result that only the event names.
- `made` of `spawn` is the handle, `.Ok`, or the state back, `.Error`, when no
  thread could be made. The state comes back as `back`, with the fact that
  it is the state that was given, `same: Equal(back, state)`. So a token in it
  is at the address that the caller wrote: after `.Reflexivity = same;` an access
  in `back` is the access that went in, and the program goes on with it.
  `two_halves_sum_to_whole.lus` sums both halves of its array in `main` there.
- `start` of `threads.lus` is a definition over `spawn`: where no thread
  could be made it runs `run` on the state that came back, on the thread
  that asked, with that thread's identity, `Host`, `Mask` at `.Top` and
  `Blocking`, and casts its result along `same`. It gives a
  `Running(R(state))`, `.Started` with the handle or `.Done` with the result,
  and `finish` joins the one, with the caller's `Blocking`, or gives the
  other. So the work is done either way: `mutex_counter.lus`,
  `flag.lus` and `arc_shared.lus` go on there.
- The thread has a `Host` and a `Mask` at `.Top` of its own (section 4.8),
  which `run` takes and gives back, but on a path that stops the program
  (above). Its `Host` is the child `Host` of `fork_host`. It starts at a trace `run` does not know, and comes back
  with what the thread did in front of it. It has a `Blocking` of its own
  too, the right of `effects.lus` to wait on another thread, and `join`,
  which waits, asks the one of the thread that joins and gives it back. They end with the thread. A thread that
  allocates opens its own `Heap` from its `Host`. There is one `malloc`
  behind every `Heap`, so a cell that a thread allocated and gave back in
  its result, with its access and its `Allocation`, is freed under the `Heap` of
  the thread that joined it.
- `join` takes the handle and gives the result. What the result holds is then
  the joining thread's, as the thread that ended held it, a token that is not
  objective too. A `Thread(R)` is of class `linear`: it is joined, once, or held in
  a field that carries the obligation, and never dropped. There is no
  detached thread.
- The type of the state mentions no `Mask` and no `Opened` (section 4.8).
- Each `Host` is one sequence of effects, and between two there is no order
  until a `join`, a mutex or a channel gives one.

`spawn` and `join` are instructions of the backend's table, lowered per
state and result, over `pthread_create` and `pthread_join`. The block that
holds the state and the result of a thread is allocated by `spawn` with
`malloc` and freed by `join` (section 5).

```
count_zero = function (n: Natural, values: Pointer(Array(u64, n)), cells: ghost Array(u64, n),
                       read: Access(values, cells, part = _))
    -> (count: u64, at_most: count <= n, read) { ... };

Half = (values: Pointer(Array(u64, 500)), cells: ghost Array(u64, 500), read: Access(values, cells));

Counted = function (state: Half) -> Type {
    (count: u64, at_most: natural(count) <= 500, read: Access(state.values, state.cells))
};

count_half = function (state: Half, thread: ThreadId, done: List(Event), host: Host(done), root: Mask(thread, .Top), may: Blocking)
    -> (host: Host(append(_, done)), root, may, result: Counted(state)) {
    (values) = state;                  // `read` goes into scope with no name
    (count) = count_zero(values);      // `read` goes, and comes back
    (result = (count))                 // `at_most`, `read`, `host`, `root` and `may` are found
};

data: Array(u64, 1000) = [0; 1000];
(piece = left) = memory.slice(at = data.pointer, from = 0, count = 500);
(piece = right) = memory.slice(at = data.pointer, from = 500, count = 500);
.Ok(value = first) = threads.spawn(state = (values = left), run = count_half).made else {
    .Error(reason = (back, same)) { ... }
};                                     // the access to `data` is cut by range, and one range goes
.Ok(value = second) = threads.spawn(state = (values = right), run = count_half).made else {
    .Error(reason = (back, same)) { ... }
};
(count = a) = threads.join(thread = first).result;
(count = b) = threads.join(thread = second).result;   // the two ranges are back
total = a + b;                         // it fits: each is at most 500
mutable data[0] = 7;                       // the access to `data` is mended where it is asked
```

Without the two calls of `join` the handles are left (LUS4001), and the
access to `data` is not whole at its `}` (LUS4019).

**The checker's heap.** The `Heap` of the checker's memory (section 2.15)
comes from two functions of `memory.lus` that the checker runs:

```
public checker_heap = function () -> constant Heap { .Heap };
public close_checker_heap = function (heap: Heap) -> constant Unit { .Heap = heap; .Unit };
```

`checker_heap` gives the state of the checker's `malloc`, and
`close_checker_heap` takes it back. Both have a `constant` result, so both are
functions the checker runs (section 2.15), and the `Heap` they speak of never
reaches code that runs. The second has nothing to give: its result is `constant
Unit`, where `const` says only that the checker runs it.

### 4.3 Copyable data

Machine integers are plain data, and so is every type of class `free`: an
integer type, a function type that runs, a `Pointer(T)`, and a `type` whose
fields in the program are all `free` and that holds no token. A `ArrayList` declares
`count: u64, capacity: u64, buffer: Pointer(Array(T, natural(capacity)))`, so taking a `ArrayList` apart
yields three copyable words, beside the access and the `Allocation` of its
buffer, which are used once.

Specification data is of class `ghost`: `Natural`, whose fields are all of class
`ghost`, and `List`, declared `ghost type`. It exists in erased positions only.

A generic body copies a `T` only when its sort says so, `T: free Type`, and the
class of an applied type is computed after substitution (rule 2 of 1.3): a
value that comes out of `.Some` at `u64` is copied, with nothing written.

### 4.4 Returning a token with a result

Parameters are taken, and the result is what is given back (section 2.5). A
function that gives back more than one thing returns a tuple (section 2.13),
and a token it gives back is a field of that tuple. A bare parameter name
gives a parameter back as it was taken, and a field with a type gives a
token that changed. Nothing else gives a token back. The class of each field
says what the caller may do with it:

| Returned | Type |
|---|---|
| a resource that may fail: an address, its access and its `Allocation` | `allocation -> (state, made: Option((at: Pointer(T), access: Access(at, .Uninitialized), allocation: Allocation(at))))` |
| a copyable result, a fact about it, and the access that was read | `get -> (got: T, same: Equal(got, nth(held.items, natural(index), in_bounds)), read)` |
| an access that comes back changed | `fill -> (access: Access(buffer, [value; n]))` |
| a resource with a fact | `pop -> (state, got: u64, same: Equal(got, item), stack: Stack(rest, id))` |

A token that a function takes and does not name in its result does not come
back: `deallocate` keeps the access and the `Allocation`. At the call nothing of this
is written. The tokens are found going in, and what comes back is in scope
with no name (section 2.7).

### 4.5 Lambdas

A lambda that runs captures erased variables only, and no lambda captures a
fact that is not objective (section 2.5). So a function value is a code
address, holds nothing, is the same for every thread, and may be called any
number of times or none. What a function value needs of the program goes in as explicit state,
an argument that the function takes and gives back: a `fold` would pass the
accumulator to its function with each item, and an `unwrap_or_else` would
take `state: S` and `make: function (state: S) -> (state, value: T)` and
give the state back on both paths. A token is not captured either. A
function value that needs one has it as a binder of its type and gives it
back in its result, as `run` of `spawn` takes its `Host` (section 4.2). A
fallback that consumes a resource the other path does not use is not a
library function: it is a `match` at the use site, and both branches say
where the resource goes.

A function whose type has a binder or a result declared of a type known to
be used once is an action, and a call through a function value of such a
type is no term, wherever the value is held. A call through any other
function value that is not known is no term either, unless the value is
held at `ghost` (rule 6 of 1.3). Such a call is bound in front of its
statement, and its result is a new value. A function that makes one still reduces in a type
when it is given a known function that is no action.

### 4.6 Tokens

A token is a value of a type of class `tracked`: an `Access`, an `Allocation`, a
`Heap`, a `Host`, a `Stake`, a value of a `tracked type` of a module. What
an `Access` is, and what a read and a write ask of it, is section 2.10. This
section says how the checker finds a token, and what it does to the tokens
in scope to answer.

**A request.** A binder declared `tracked` is found (section 2.3): a call, a
constructor, a tuple value and a `self` leave it out. Its type, with the
arguments that the call fixes and the others not known yet, is a
**request**. The result of a function, a state of a loop with no start value
and the end of a branch ask the same way (sections 2.5, 2.14 and 2.6). A
found binder written by name, `access = mine`, is answered by that token and
by no other. One written as a constructor, `nodes = .Prepend`, is answered by
the value that the constructor builds, whose own `tracked` fields are
requests.

**Candidates.** The candidates of a request are:

- the `tracked` values in scope, named or not: a parameter, a variable that
  a pattern bound, a token that a statement left with no name (section 2.7);
- the `tracked` fields of a local that holds a record, at any depth, since
  a record is its fields (section 2.10), whatever index its constructor
  refines. A field is reached only where the constructor of the record is
  visible (section 2.9); a tuple is always open. With `done = loop (...) { ... };`, a
  token in the value of the loop is found as a field of `done`. So a loop
  that is not the last expression of its block gives a token it changed back
  through its binding;
- the `tracked` fields of a `tracked` value in scope whose type leaves
  exactly one constructor, where opening lets them out (below);
- the `tracked` fields of the contents of the accesses in scope, where
  opening lets them out (below).

**Facts that the search reads.** Four facts of the library speak of a token
that is gone or shared: a `Frozen`, an `Invariant`, a `Permanent` and an
`Exposed`. An implicit binder of one of these types that a call leaves out
is found by the search: among the erased variables and fields of that type
in scope, and among the facts that a statement left with no name (section
2.7). A `Frozen` and an `Exposed` are found by their address, and an
`Invariant` and a `Permanent` by their name. A fact is copied, so finding
one uses nothing. Where several facts answer, the search takes the first:
each of them says what is asked, so a fact is never LUS4020.

A proposition of a call is answered by a hypothesis in scope the same way
(section 2.3). One whose type holds no unknown is asked with the tokens of
its call. One whose type still holds an unknown is asked where its statement
ends, after every token: a token fixes what its request leaves open before
a hypothesis does.

**The search.** A candidate **answers** a request when it has the type
former of the request and each argument that the request fixes is proved the
same as its own: by conversion, and for an address, a `Natural`, an `Integer` or a
`Part` by 3.2 and 3.1. Any other fixed argument, a content among them, is
compared by conversion only. The arguments that the request leaves open are then
found by unification with the candidate. An argument is **open** when it is
a binder that the same call leaves out, or a `_` of the signature. The
search ends in one of three ways:

- exactly one candidate answers, or pieces that together cover what is
  asked, which the checker mends (below);
- no candidate answers: "there is no access to `b` here: `read_b` went to
  `spawn` at line 12, and comes back at the `join`" (LUS4018). The error
  says where the token went;
- several answer (LUS4020): the error lists them, and the call then names
  the one it means.

The search never guesses and never goes back: a request that was answered
stays answered. The order of the tokens in scope does not matter. A token
that is found is used, as an argument by name is: it is counted once
(section 1.1), and what the callee gives back comes into scope with no name
(section 2.7).

A request that no candidate answers is built where its type allows it
(below). Where the one constructor that would build it is not visible it is
LUS4022, and where its type allows no build it is LUS4018.

**The address is the input.** For an `Access` the address chooses the
candidate, and the content and the part are found from it. For each
candidate the checker asks whether its address is the same as the one asked
or apart from it (section 3.2), with 3.1 for the indices and the ranges in
them:

- A candidate whose address is proved the same answers, whatever is known of
  the other candidates.
- A candidate whose address is proved apart does not.
- Where no candidate is proved the same, one whose address is neither proved
  the same nor proved apart stops the search with the counterexample of 3.1,
  "I do not know that `p` is `q`: `p = 16`, `q = 24`" (LUS4008).
- A question about a candidate that a limit of 3.1 or 3.2 keeps from being
  decided leaves that candidate neither proved nor apart: a limit says
  nothing of the two addresses (section 8). Another candidate proved the
  same still answers, and only where none does is the limit the error
  (LUS9002).
- Where every candidate is proved apart, there is no access (LUS4018).

A request that fixes the content, as `access: Access(at, .Uninitialized)` of `deallocate`
does, compares it with the content of the candidate that the address chose:
by conversion, then by 3.2 where the statement stands. Where `.Uninitialized` is
asked, forgetting comes first, cell by cell (section 2.10). A failure is
LUS3002, with the two contents. The part is taken as "What a request takes"
says (below).

An `Allocation`, a `Frozen` and a `Device` are found by their address the same
way, and so are the `Cell`, the `Seen` and the `Turn` of an atomic cell
(section 4.10). Any other token is found by the arguments that its request
fixes: a `Stake` by its name, a `Heap` by its type alone.

Two tokens whose types are definitions over one former are told apart by the
arguments that differ. `Count(id, handles, out)` and `Handle(id, part)` of
`arc.lus` are both an `Own` of one algebra and one name (section 4.9), and
differ in the value. A request that fixes that value is answered by one of
them. A request that leaves it open is answered by both (LUS4020), and the call
names the one it means: `logical.join(left = count, right = handle)`.

**Where the search runs.** A request is answered where its statement stands,
in the order of the statements, with the hypotheses in scope there. So a
goal of 3.1 or of 3.2 that the search asks is decided at that point, and not
at the end of the definition, where the holes of the program are decided
(section 3.1). A request that mentions an unknown which is no open argument
of its call waits for the end of its statement, where unification has fixed
what the statement fixes. One that still mentions it there is "cannot infer"
(LUS2002). A call that is bound in front of its statement is a statement of
its own there (section 2.7): its requests are asked for the last time right
after it. In one call the requests that exactly one candidate answers are
taken first, and the others are asked again after them. A request of a
fixed part whose address chose one token, held at more, is one of the
first: it takes its part there, before a request of the call at a field
or at a cell of that token cuts it.

**What a request takes.** A token whose type has a part is taken by part:

- A request whose part is fixed takes exactly that part and leaves the rest.
  The part is fixed by a literal, `1` or `1/2`, or by a binder that the call
  writes or that another argument fixes. A write asks 1. The rest is the
  difference of two literals, the other part where what is held is a
  `part_sum` of the part asked, and `part_half(p)` where `part_half(p)` is
  asked of a `p`.
- A request whose part is open takes all that is held. The part is open when
  it is `part = _`, or a binder that only the token found fixes, as `part`
  of `read` is (section 2.10).
- Requests of an open part that one access answers, in one call, take a
  half of what is left each, in the order of the call, and the last takes
  what is left: two take a half each, and three take `1/2`, `1/4` and
  `1/4`.
- One access answers the requests at its address and those at a step below
  it, cut down (below). So a request of an open part at a field and one at
  the whole record, in one call, take a half each: the access is split, the
  request at the record takes one half whole, and the field is cut from the
  other, whatever the order of the binders. A request at a step below waits
  for the one above it. A piece in scope that is at the address of the
  request below, or above it and below the other, answers that request, and
  it takes no share of the token above.
- Parts of one address in scope are joined when more is asked than one of
  them has. Pieces cut from a part are a part too: they are mended into it
  first (below), and then joined. The end of the cell of a local asks
  part 1 the same way (section 2.10).
- An access is split by part only when every token that its content holds
  has a part: the split asks `Splits(T)` (section 3.7). An access inside
  the content is split with it, so it has to split too: an `Access` to a
  cell of `U` splits when `U` does. So an access of a part below 1 never
  holds a `Prophecy`, at any depth. A request that would split an access
  whose type does not split is LUS4019.

A token whose type has no part is taken whole.

```
count_zero = function (n: Natural, values: Pointer(Array(u64, n)), cells: ghost Array(u64, n),
                       read: Access(values, cells, part = _))
    -> (count: u64, at_most: count <= n, read) { ... };

same_cells = function (n: Natural, a: Pointer(Array(u64, n)), b: Pointer(Array(u64, n)),
                       x: ghost Array(u64, n), y: ghost Array(u64, n),
                       left: Access(a, x, part = _), right: Access(b, y, part = _))
    -> (equal: Decision(Equal(x, y)), left, right) { ... };

keep_half = function (n: Natural, values: Pointer(Array(u64, n)), cells: ghost Array(u64, n),
                      half: Access(values, cells, part = 1/2)) { ... };

// data: a local array, with its whole access in scope
count_zero(values = data.pointer);             // takes all that is held, and gives it back
same_cells(a = data.pointer, b = data.pointer);    // one access answers twice: a half each, and both come back
keep_half(values = data.pointer);              // takes a half and keeps it
x = data[0];                               // the half that is left reads
mutable data[0] = 1;                           // error: `data` needs part 1 (LUS4019)
```

**Cutting and mending.** The checker cuts a token that covers what is asked,
and mends the pieces that together cover it. It does so where a request
needs it, and nothing is written. It cuts and mends only where 3.1 proves
the token cut or mended covers the cells asked: a mend that would not cover
them answers nothing, so a request for cells past the end of what is held,
or for a count that nothing in scope bounds, asks no move and is refused as
it stands (LUS4018), with the piece at the address asked and its count:

- **By field.** An access to a record whose constructor is visible is one
  access for each field in the program, at the same part, and the shell of
  the record (section 2.10). A request at the address of a field cuts the
  access to the record, and a request at the address of the record mends it
  from its shell and its fields. An access to a variant whose content
  states a visible constructor is cut the same way, into the fields of that
  constructor, and mended to it (section 2.10). A request that asks such an
  access `.Uninitialized` cuts it, forgets the fields of class `free`, and mends it
  to `.Uninitialized` where every field in the program is then empty.
- **By range and by cell.** An access to an array is cut at an index into
  the accesses to two ranges, and the access to one cell of it is taken as
  an access to a cell (section 2.10). The address of a range is
  `at_offset(at, from, count = k)` and that of a cell is `at_cell(at, i)`,
  so 3.1 decides which piece a request falls in: the range that holds the
  cell asked, or the ranges that together are the range asked. Where it
  cuts, the checker states the laws of addresses (section 2.10), so a piece
  of a piece is at an address inside the array. The content of a piece, and
  of the array that pieces are mended into, is spelled as section 2.10
  says, whatever cuts were made: the checker calls the lemmas of the prelude
  that say so.
- **By part.** An access of part `p` is **split** into two accesses at the
  same address, with the same content, whose parts sum to `p`, when its
  type splits (above). Two parts of one address are **joined** into one,
  whose part is their sum. An `Allocation`, a `Stake`, a `Device` and a `Seen`
  are split and joined the same way.

An address is one path: a root and its steps, a field, a cell, a range
and the bytes of a cell. A request is answered by the token at a step above
its address, cut down one step at a time, or by the tokens at the steps
below, mended. So a request at a field of a cell of an array cuts the array
at the cell first and then the cell by field, and a request at the array
mends the record in the cell first and then the array.

A step inside a cell asks its content as `.Initialized` of a value: a read or a
write at an index of the array in the cell asks `.Initialized(cells)`, and a cut
by field reads the fields of the value. The cut of an array gives the cell
at `i` the content `content_at(cells, i)` (section 2.10), which is no
constructor where nothing reduces it. The checker then **opens** the
content, and nothing is written: it decides `Full` of it (section 3.1), by
a fact `Full` of that content in scope, by the steps of the contents with
`Filled` of the value they reach, or as a cell of an array in hand, and takes the proof apart with `full_content_is_initialized_filled_value` of
the prelude:

```
public full_content_is_initialized_filled_value = function (T: Type = _, content: Content(T) = _, full: Full(content))
    -> (value: ghost T = _, filled: Filled(value), same: Equal(content, .Initialized(value))) { .. };
```

The three are bound in front of the statement with no name, and the access
is cast along `same` to `.Initialized(value)`. So `rows[1][3]`, with `rows: Array(
Array(u64, 4), 2)` a parameter, reads the row in place, and `filled` is in
scope for the read inside it. A mend that finds the cell still holding
`.Initialized(value)` gives the content back as it was cut, along `same`. A
content that no step brings to `.Initialized` and that is not known to be full
is LUS4005: "`values[1]` is not known to be full".

A `Device` is cut by field too. The `Device` of a record whose constructor
is visible is one `Device` for each field in the program, at the address of
the field and at the same part. A `Device` has no content, so the cut leaves
no shell, and nothing stands for a field that is erased or that is a token.
A request at the address of a field cuts the `Device` of the record, and a
request at the address of the record mends it from the `Device`s of its
fields in the program: all of them, at one part, which is the part of the
`Device` the mend gives. A record with no field in the program is not cut:
its mend would make a `Device` from nothing. Each piece is a `Device`, so
`main` may leave it (section 4.2). A `Device` is cut by range and by cell as
an access is, at the same addresses, with no content to spell: by
`cut_device`, `mend_device`, `as_cell_device` and `as_array_device` of
`device.lus`, which are `cut`, `mend`, `as_cell` and `as_array` with the
content left out (section 4.2). The laws of addresses are stated where it
cuts, as for an access, and a request at the array mends its pieces. The cut says nothing of what a register is read
at: `device.read` asks `Plain` of the type of the piece it reads, so a field
that is an address is not read, and the fields beside it are. Where the record
is `Plain`, each field in the program and each element is.

The pieces of a cut stay in scope as tokens with no name. They are mended
into what they were cut from where it is asked: the access to an array where
a request asks the array, the access to a record where the whole is asked.
Mending a record gives back the content of its shell where each field holds
what that content has. Otherwise it asks part 1 and is a use of the whole,
checked in one go. Where the content that is asked is known, it says which
of the two is tried (section 2.10).

A request for part 1 that finds less is LUS4019, with where each part went:
"`data` needs part 1: 1/2 is here, 1/2 went to `keep_half` at line 8". So is
the end of the cell of a local whose access is not whole (section 2.10), and
a cut below 1 of a content that holds a token with no part.

**Opening.** A token inside the content of a cell is a candidate where the
constructor of that content is visible (section 2.9). A content, or a
`tracked` value, is opened for a request when a field of its one constructor
has the type former that is asked, read off the declaration of the
constructor. The arguments are compared after it is open. A request that
such a token answers cuts the access to the cell by field. At the cut every
`tracked` field of the content comes out: as itself when the access is
whole, and at its part scaled by the part of the access when it is not
(section 2.10).
They are put back where the whole is asked, as a mend is: where the access
to the cell is given back, or where the cell is read whole. Where the
constructor is not visible nothing comes out, and the request is LUS4022:
"the access to the buffer is inside a `ArrayList`, which only `array_list.lus` opens". A
client asks a function of the module. `array_list.get` reads an element, and
`array_list.lend` gives the access to one element with the `Trade` that takes it
back (section 4.9).

A `tracked` value in scope is opened the same way, where its constructor is
visible, when its type leaves exactly one constructor: by its indices, as
rule 5 of 1.3 counts them. Its `tracked` fields are candidates. A request
that one of them answers takes the value apart, as a pattern binding does
(section 2.6): that is the one use of the value, and its other `tracked`
fields go into scope with no name.

**Building.** A request that no candidate answers is built when its type
leaves exactly one constructor, and that constructor is visible, or when
its type is a tuple type. Where that one constructor is not visible the
request is LUS4022. A value of class `linear` or `tracked` whose constructor is
not exported is never built, in the file of its type or in any other:
every value of it comes out of a function of that file (section 4.1), so a
request for one that no candidate answers is LUS4018. A `Device` is one: it
is found, by its address and its part (section 4.2). A type whose
constructor is exported, as `Heap`, is built. The checker applies the one
constructor that fits, or makes the tuple. Each `tracked` field is a
request, asked of the candidates first and built in its turn where none
answers. Each erased field is found as an implicit binder is (section 2.3).
It is how the result of a function is found (section 2.5), and the kept
part of a `Trade` (section 4.9). In `push` of `chain.lus` the chain of the
`Stack` that leaves is written, `nodes = .Prepend`, since `Holds` keeps its
constructors: its tokens are found, the access that the write left, the
`Allocation` of the node and the old chain. More than eight builds nested in one
request is refused as a limit of the compiler, not of the language
(LUS9006).

A type whose indices leave several constructors is neither opened nor
built. The program writes the `match`, or the binding with a pattern, that
takes the value apart, and writes the constructor that builds it as the
argument of the found binder, `nodes = .Prepend` (section 2.3).

**An address that is a `match`.** A request whose address is stuck on the
scrutinee of a `match` is answered under each constructor of the scrutinee.
So is a request whose address an equation in scope ties to such an address,
and one that a token in scope at such an address would answer. In each case
the scrutinee is its constructor, as in a branch (section 2.6), and the
search runs there as above: by conversion, then by 3.2 and 3.1. A token that
a case proves at the address asked is cast to it. A case whose address is
still stuck is answered under each constructor of the next scrutinee.

A scrutinee that is a local nothing defined, a parameter, a field that a
pattern bound or a field of a result taken apart, is split on as it is. Any
other scrutinee, a call or a name with a value, is first a binding with no
name, as the scrutinee of a `match` the program writes is (section 2.6),
and each case defines that binding. A case reads the address asked and the
types of the tokens in scope with the binding where they name the
scrutinee. A token whose type names the scrutinee is cast to its type read
so, along the hypothesis of the branch, `Equal(e, .C(fields))`. An equation in
scope that ties an address to a `match` on such a scrutinee names the
scrutinee, and no case defines it, so the cases read the address it is tied
to in its place: for the address asked, and the request asked again then
finds the token by 3.2 along the equation; and for the address of a token
in scope, which the token is cast to by 3.2 first.

What the cases find is taken apart in front of the statement by a `match` on
the scrutinee, written by the checker as a cut is. Each branch gives every
token that some case found, the one its case found first, so the branches
leave the same tokens. Each comes into scope with the type every case gives
it: where the cases agree, that type; where they differ, the head they
share with the `match` of the scrutinee at each argument that differs. So an
address, a content or a part that differs by case is such a `match`, and 3.1
reads it as an atom. A content that is `.Initialized` in every case is `.Initialized` of
the `match` of the values, so the cell is known to be full. A later `match`
on the same local reduces each of them. The request asked again finds the
token there.

The binding in front of the statement reads a local in scope whose value
the scrutinee is, by its name. Any other scrutinee is written as the
program would write it: a `match` in the body of a function it holds is on
a binding of its scrutinee, with its type (section 2.6). A request stuck on
more than eight scrutinees is refused as a limit of the compiler, not of the
language (LUS9006).

```
pick = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,
                 left: Access(first, x, part = _), right: Access(second, y, part = _))
    -> (is_second: Decision(natural(x) < natural(y)),
        larger: Pointer(u64),
        same: Equal(larger, match is_second { .Yes { second } .No { first } }),
        left, right) { ... };

// a and b: two locals with an address
(larger) = pick(first = a.pointer, second = b.pointer);
value = larger.dereference;              // the access is found under each case: that of `b`, or that of `a`
```

**Where paths meet.** The branches of a `match` leave the same tokens
(section 2.6). A loop leaves a token that it captured as it found it, or
takes it in its value (section 2.14). Each such token is asked at the end of
the branch and at the `self`, as a request is, and at an exit after the
value of the loop is made. One that differs is LUS4023, and so is a local
with no address from outside that the body of a loop rebinds.

**What the checker knows of the tokens it holds.** Five facts hold of the
tokens in scope. The checker states each itself, by a call of the `tracked
function` of `memory.lus` that assumes the fact. The call takes the tokens
and gives them back with the fact. So it is counted as any call is, and a
token that was used gives no fact. From there on the facts are hypotheses of
3.1 and of 3.2.

**Where a fact is stated.** The call stands right after the binding that
brings the token into scope beside the others, as a statement of its own:
a parameter at the start of its body, a binding of the program, a binding
the checker writes in front of a statement for a call that is no term
(section 2.7), and what a move gives. A token it gives back has the name the
token had, so the program names it as before.

- A fact is stated once for what it speaks of. `placed` speaks of the type
  and the address: the access that a read, a write or a move gives back at
  that address states nothing again while the fact is in scope. `bounded`
  speaks of the part, and is not stated where the part is the literal `1`.
- A fact is stated in the scope its token comes into. A branch of a `match`
  and the body of a loop state none of a token from around them: they leave
  it as they found it (sections 2.6 and 2.14), and its facts are in scope
  already.
- An access that `thaw` gave is frozen again as it is, and states no fact:
  what holds of it is what the `Frozen` says.
- A token that the program reaches only by a path through a name, `r.access`
  with `r` a tuple it bound, states no fact there. The call would take the
  field from under the path. It states them where it is bound to a name of
  its own.
- The result of a call that the checker bound in front of a statement is
  reached by the statement that holds the call. Its tokens state their facts
  right after that binding where the statement reads of the result a field
  that holds no token, as `sink(to = source(at).to)` does: no path of the
  statement reaches them. Where the statement binds the result itself, or
  reads a token of it, they state them after the statement.
- A request that waits for the end of its statement is answered by the
  tokens as they stand. No fact is stated while one waits.

**Which holes read a fact.** A fact the checker states is a hypothesis of a
hole where the hole speaks of what the fact speaks of. The hole speaks of a
name when its goal mentions it, or when a hypothesis in scope that the
checker did not state of a token mentions it, read through the definitions
that unfold. A goal that still holds an unknown speaks of every name.

| The fact | Is read where the hole speaks of |
|---|---|
| the three of `placed` | `address`, `size`, `align` or `Aligned` |
| `fact` of `bounded`, `fact` of `below_frozen` | `Part`, `PartLessOrEqual`, `PartLess`, `part_sum`, `part_half` or `part_product` |
| `same` of `below_frozen`, `fact` of `agree`, `fact` of `apart` and of `held_ranges_do_not_overlap` | anything: every hole reads them. A fact of two tokens is stated only where a problem reads it (below) |

A fact of the first two rows is a fact of arithmetic about the number of an
address, the size of a type or a part. Where the goal and the other
hypotheses mention none of those, it shares no unknown with them, and 3.1
decides the goal the same with it or without. So the rule takes no proof
away, and a reader tells from the goal and the scope which facts a hole
holds.

| Declared | Of | The fact |
|---|---|---|
| `bounded` | an access | 1. Its part is at most 1: `PartLessOrEqual(part, 1)`. |
| `apart`, `held_ranges_do_not_overlap` | two accesses whose parts sum above 1, on ranges that are not empty | 2. Their ranges are apart. So two whole accesses to two cells are at two addresses: `Not(Equal(a, b))`. |
| `agree` | two accesses at one address | 3. They hold the same content: `Equal(x, y)`. |
| `below_frozen` | an access and the `Frozen` of its cell | 4. The part is below 1, `PartLess(part, 1)`, and the access holds what the `Frozen` says. |
| `placed` | an access | 5. Its address is aligned for its type, `Aligned(T, at)`; is not null, `natural(address(at)) != 0`; and is inside its allocation, `address(at) + size(T) < power_of_two(64)`: the cell ends below `2^64`. The last two are what the type of the address says (section 2.10), as facts that 3.1 reads. |

The first four are facts of a cell that is not empty. Each of their
declarations takes `sized: NaturalLess(0, size(T))`, and the checker states the fact
only where 3.1 decides it. An access to a cell of size zero holds at any
part, at any address and with any content, and gives none of the four. An
array is such a cell exactly when it has no cell or its `T` has no size:
3.1 knows that `size(Array(T, n))` is above zero exactly when `n` and
`size(T)` are.

```
public external bounded: tracked function (T: Type, at: Pointer(T), content: Content(T), part: Part,
                                      sized: 0 < size(T), access: Access(at, content, part = part))
    -> (access, fact: part <= 1);

public external apart: tracked function (T: Type, a: Pointer(T), b: Pointer(T), x: Content(T), y: Content(T),
                                    p: Part, q: Part, above: 1 < part_sum(p, q),
                                    sized: 0 < size(T), left: Access(a, x, part = p), right: Access(b, y, part = q))
    -> (left, right, fact: Not(Equal(a, b)));
```

`apart` is of two cells of one type. `held_ranges_do_not_overlap` is of two ranges of one
array: two accesses at `at_offset(at, i, count = m)` and `at_offset(at, j,
count = k)`, with `m` and `k` not zero, of a `T` that has a size, and with
parts that sum above 1. Its fact is that the ranges do not meet: from
`NaturalLess(j, natural_sum(i, m))` follows `NaturalLessOrEqual(natural_sum(j, k), i)`. 3.1 reads it as a guarded
fact. It is a definition, proved from `apart`: where the ranges meet, the
cell where the later one starts is in both, the pieces of one cell cut there
from each are at one address by the laws of addresses, and `apart` refutes
that.

**Where a fact of two tokens is stated.** `apart`, `held_ranges_do_not_overlap` and
`agree` speak of two tokens, and the pairs in scope grow as the square of
the tokens. So a pair is stated only where a problem of 3.1 or 3.2 reads it:
where the problem names what the fact speaks of in each token.

- A problem is a goal of a hole with the hypotheses it reads, or a question
  the search asks of two addresses: "is the address asked the address of
  this candidate" (section 3.2, "The same address").
- A problem names a value when its goal, or a hypothesis in scope that the
  program wrote or that a statement, a pattern or an operator left, mentions
  every variable of the value, read through the definitions that unfold.
  The facts the checker states of a token, and the bindings it makes for
  itself, name nothing.
- A goal that mentions no variable and that 3.1 decides with no
  hypothesis, as the bound `NaturalLess(2, 3)` of an index written out, reads no
  pair: no fact of two tokens changes what it is. `Empty` mentions no
  variable and reads every pair it names, since only a contradiction
  decides it.
- `apart` is read where the problem names the address of each access. It is
  not read of two accesses inside two fields of one record: they are apart
  by their paths (section 3.2), and a record of `n` fields would read
  `n(n - 1)/2` of them wherever a problem names the record.
  `held_ranges_do_not_overlap` is read where it names the start and the count of each
  range, or the array where both are numbers written out. `agree` is read
  where it names the content of each of two accesses at one address whose
  contents are not one already.
- The pair is stated once, in either order, in front of the statement where
  it is first read, as a call that takes both tokens and gives both back under their
  names, with the fact. It is not stated where what the call asks is not
  decided there: the parts summing above 1, and the cell having a size.

So a request at `r`, with a hypothesis in scope that ties `r` to `q`, reads
`apart(p, q)` where it compares `r` with the address `p` of a candidate: the
question names `p`, and `q` through the hypothesis. The search reads a pair
only where the question would stop it: no candidate is proved at the
address asked, and the candidate at `p` is neither proved there nor apart.
The pair is of that candidate and a second token. With it the comparison is
decided apart, and the request is answered as if the candidate were not
there: by a `Frozen`, by a build, or by LUS4018. A request at an `r` that
nothing ties to a second token reads no pair, and is LUS4008 where it is not
decided: `apart` says nothing of an address no token is at.

A fact is never stated from a binder held at `ghost`. An access that such a
binder only mentions is no token in scope, and gives nothing.

**`Frozen`.** `Frozen(at, content)` is a fact, of class `ghost`: the cell at
`at` holds `content`, and a part of its access is gone for good.

```
public external Frozen: function (T: Type = _, at: Pointer(T), content: Content(T)) -> ghost Type;

public external freeze: tracked function (T: Type, at: Pointer(T), content: Content(T), part: Part,
                                     access: Access(at, content, part = part))
    -> Frozen(at, content);
```

`memory.freeze` takes any part of an access and gives the fact, bare: its
result is the `Frozen`, and no tuple. The call is an action, so it stands in
code, and what it gives is of class `ghost` (rule 6 of 1.3). That part
never comes back, so the parts that are left never sum to 1 (the fourth fact
above), and nobody writes the cell, moves out of it or ends it. A `Frozen`
is copied as any fact is. So a cell that is frozen is read from any number
of places and by any number of threads, and nothing comes back from them.

```
// table: Pointer(Table), with its access and its Allocation in scope
memory.leak(at = table);               // the Allocation is given up: nobody frees the table
pinned = memory.freeze(at = table);    // the access is used; `pinned` is copied to every reader
```

A `Frozen` answers a request that only reads. A request for an access that
the same call gives back as it took it, a bare parameter name in the result,
is answered by a `Frozen` in scope at that address when no access answers.
The call gets an access of some part below 1 with the content of the
`Frozen`, by `thaw` of `memory.lus`, and what it gives back is frozen again.
`thaw` asks `Splits(T)` (section 3.7), as a split by part does: a cell whose
content holds a token with no part is not read through its `Frozen`.
A read is such a call (section 2.10), and so is `puts`. The `Frozen` facts
in scope are the erased variables and fields of that type, and two that hold
with nothing written:

- A string literal has `Frozen(literal, bytes)` (section 2.11). So
  `puts(text = "hello")` finds its `read`, and nothing writes or frees the
  literal.
- `.pointer` of a constant has `Frozen(table.pointer, .Initialized(table))` wherever the
  address is made (section 2.15), with the name of the constant as a type
  names it (section 2.10). So with `entry = table.pointer;`, `entry[i]` is a load
  from static data in any function, with no access passed.

A `Frozen` of a record answers a read of a field of it, at any depth, and a
`Frozen` of an array answers a read of a cell of it. The access `thaw` gives
is cut as any access is. After the read the record is mended from its shell
and its fields, the innermost record first, and the whole is frozen again;
the pieces of an array are frozen each as it is.

A request that changes what it takes, a write or a `deallocate`, is not answered
by a `Frozen`: it is LUS4018.

**Bytes.** An access to a cell is an access to its bytes (section 2.10).
Where a request asks the bytes of a cell, an access at `bytes_of(at)` or at
a range of it, and the access to the cell at `at` is held, the checker gives
the bytes for it, at the same part, by `as_bytes` of `bytes.lus`. What they
hold is `content_bytes` of the content of the cell: `to_bytes` of its value,
and `[.Uninitialized; size(T)]` where the content is `.Uninitialized`. An empty cell and
its bytes spell one state two ways, `.Uninitialized` and `[.Uninitialized; size(T)]`, so the
move goes between them at part 1 only: `as_bytes` takes the whole access, and
below part 1 the move is `as_full_bytes`, which takes a content `.Initialized(value)`.
A content that is not known to be `.Initialized` below part 1 is LUS4019, the error a
write gives there. An empty cell below part 1 is neither read nor written, so
nothing is lost. A cell of an array type inside `value` may be empty too, and
so may a cell of an array: an array is the list of the contents of its cells.
So `as_full_bytes` asks `filled: Filled(value)` (section 3.1): the content is
full all the way down, as a read asks. A cell whose value is not known to be
filled, a buffer partly written among them, is LUS4019 below part 1: a program
that needs the bytes of its full prefix there cuts the prefix first. Where a request asks
the cell, an access at `value_at(raw)`, and the access at `raw` is held,
`as_value` gives the access to the cell. It owes `Valid(T, bytes)`,
`Kept(T, bytes, part)` (section 3.5) and `Aligned(T, raw)`. `Kept` holds at
part 1, and below it asks that the bytes are those of the value they make.
The content is then `from_bytes(valid)`. A hole of `Kept`
that fails is LUS3005, as one of `Valid` is, and a call written by hand owes it
as the move does.
Where the bytes are `to_bytes(value)` of a `value` of `T`, the content is
`value`, by the law `from_to_bytes`: what `copy_bytes` leaves in a cell is the
value that was copied. A request at a field of the cell takes the bytes as the
cell first.
`raw` may be a range of an array of bytes. The access that covers the range
is cut at it first, as a request at the range cuts it, and the access to the
range is the bytes of the cell.
The way back is the same move. Where the access to a cell at `value_at(raw)`
is held, and a request is at `raw`, at the array `raw` is a range of or at
another range of it, at another cell over those bytes, or at the cell they
are the `bytes_of`, the checker takes the cell as its bytes first: `as_bytes`,
then the law `bytes_of_value_at_is_itself`, which brings the access to `raw`. A cell
that was cut by field is mended first. So two cells of two types over the
same bytes are read and written in turn, with no call: that is a union
(section 2.10).
Where the bytes are all `.Uninitialized` the move is `as_uninitialized`: it owes
`whole(layout(T))` and `Aligned(T, raw)`, and no `Valid`, and the content is
`.Uninitialized` (section 3.5). It takes the
whole access, as `as_bytes` does, and below part 1 it is LUS4019. A request
that asks the cell `.Uninitialized`, and the end of the cell of a local, read no
byte: bytes that are full are forgotten first, as any content of class `free` is
(section 2.10), and the move is `as_uninitialized`. A write to a cell whose bytes
are held is such a request: it is a `write`, whatever the bytes are. So a
cell whose bytes are no value of its type any more, as after `freeze_bytes`
on a type with a tag, is freed, ended and written again. `as_bytes`,
`as_full_bytes`, `as_value` and `as_uninitialized` are moves of the checker, as a
cut is, and none is code. Where it goes from a
cell to its bytes the checker states `bytes_keep_alignment` from the `Aligned` that
`placed` gave of the cell, so the way back finds its `Aligned`. It reads
the fact stated of the access, and calls `placed` only where none is in
scope.
The access to the bytes of a cell is the access to an array of `Byte`: it
is cut by range, split by part and found by its address as any access is,
with no rule of its own.

**The moves of the checker.** Each thing the checker does to a token is a
call that it writes of a `tracked function` declared in `memory.lus`, in
`bytes.lus` for the four that go between a cell and its bytes, in
`invariant.lus` for the two of a `Stake` and for `open_permanent`, and in
`atomic.lus` for the two of a `Seen`, or defined in `device.lus` for the
six of a `Device` (section 4.2). So the kernel
counts it as any call, and what the library assumes of memory is in the
types of those declarations (section 0); the six of a `Device` are
definitions, and assume nothing. The cell of a local, the
address of a field, the cut of a record by field, with its mend, and an
empty cell of a some-type taken at its full type, and back (section 2.10),
are built in, and are no declaration.

| Declared | What the checker does with it |
|---|---|
| `forget`, `forget_at` | forgets a content of class `free`, in a cell and at an index of an array, one cell at a time (section 2.10) |
| `spread`, `gather` | goes between the content `.Uninitialized` of an array and `[.Uninitialized; n]`, with the whole access only (section 2.10) |
| `split_part`, `join_part` | splits an access by part, under `Splits(T)`, and joins two parts |
| `split_allocation`, `join_allocation` | splits an `Allocation` by part, and joins two parts |
| `split_stake`, `join_stake` | splits a `Stake` by part, and joins two parts. These two are of `invariant.lus` (section 4.8) |
| `open_permanent` | opens an invariant with its `Permanent`, where no `Stake` answers. It is of `invariant.lus` (section 4.8) |
| `split_device`, `join_device` | splits a `Device` by part, and joins two parts. These two are definitions of `device.lus` (section 4.2) |
| `cut_device`, `mend_device`, `as_cell_device`, `as_array_device` | cuts the `Device` of an array by range and mends it, and goes between the `Device` of an array of one cell and the `Device` of that cell: `cut`, `mend`, `as_cell` and `as_array` with no content. These four are definitions of `device.lus` (section 4.2) |
| `split_seen`, `join_seen` | splits a `Seen` by part, and joins two parts. These two are of `atomic.lus` (section 4.10) |
| `cut`, `mend` | cuts an access to an array by range, and mends it |
| `as_cell`, `as_array` | goes between the access to an array of one cell and the access to that cell |
| `as_bytes`, `as_full_bytes`, `as_value`, `as_uninitialized` | goes between the access to a cell and the access to its bytes. These four are of `bytes.lus` |
| `freeze`, `thaw` | makes a `Frozen`, and reads through one |
| `bounded`, `apart`, `held_ranges_do_not_overlap`, `agree`, `below_frozen`, `placed` | states the five facts |
| `offset_of_offset`, `cell_of_offset_range_is_shifted_cell` | states two laws of addresses where it cuts (section 2.10). These two are erased functions. The checker never states the third, `offset_whole`: a program calls it |

`forget_at` is a definition, proved from the others: it cuts the access
around the cell, forgets the cell, and mends the pieces. `held_ranges_do_not_overlap` is
one too (above).

`memory.lus`, `bytes.lus`, `invariant.lus`, `device.lus` and `atomic.lus`
have the signature of each. A
`Shell` is made and taken by the cut and the mend of a record, which are
built in: no declaration gives one.

A move is written in front of the statement whose request asks it. Where
the request is asked after the calls the statement binds in front of it, at
the end of the statement or by its value, the move is written after those
calls, where the tokens they gave back are in scope: `(got = peek(at =
p.a.ref).got)` as the value of a function that gives `whole` back cuts the
access to `p` for `peek`, and mends it after `peek` gave its piece back.
A call bound in front is a statement of its own (section 2.7), so a move
that one of its requests asks is written in front of it, after the calls
bound before it that gave a token: `(one = peek(at = p.a.pointer).got, all =
peek_all(at = p).got)` cuts the access to `p` in front of `peek`, and
mends it in front of `peek_all`.

The moves of one statement end. The checker writes a move of an array in
front of one statement once: a cut at one cell, a cut of one token at one
count, or a mend at one address. A request that asks such a move again
asks cells that another request of the statement took back from the first
one, so the two ask cells in common and no order of moves answers both: it
is refused with the error it has with no move, and a note that says the
two ask cells in common.

The checker writes at most 64 moves in front of one statement, counted over
the whole statement, whatever binding a move writes the rest of it in. It is
a limit of the compiler, not of the language. A request that is not answered
when the limit is met is not decided, since the moves that answer it may be
past it: the error is LUS9002, with what the request would be with no move
and a note that says the limit was met.

### 4.7 Traits and instances

A trait is a `type` with one constructor, over the type it constrains. Its
relations and laws are fields of class `ghost`, left out and found. Its
operations are fields of function type, of class `free`. A type it fixes, an
allocator's `State`, is a field whose type is a sort.

**The traits of operations.** The prelude declares one trait for each
operation, and a type has the ones it has: a type of vectors has `Addition`
and no `Multiplication`.

```
public Order = ghost type (T: Type) {
    public Order(
        Less: function (a: T, b: T) -> proposition Type,
        LessOrEqual: function (a: T, b: T) -> proposition Type = function (a, b) { Not(Less(b, a)) },
        irreflexive: function (a: T, less: Less(a, a)) -> Empty,
        transitive: function (a: T, b: T, c: T, ab: Less(a, b), bc: Less(b, c)) -> Less(a, c),
        trichotomy: ghost function (a: T, b: T) -> Comparison(Less(a, b), a == b, Less(b, a)),
        to_less_or_equal: function (a: T, b: T, no_less: Not(Less(b, a))) -> LessOrEqual(a, b),
        from_less_or_equal: function (a: T, b: T, at_most: LessOrEqual(a, b)) -> Not(Less(b, a)),
    ),
};

public DecidableOrder = free type (T: free Type) {
    public DecidableOrder(
        order: Order(T),
        decide: function (a: T, b: T) -> Comparison(order.Less(a, b), a == b, order.Less(b, a)),
    ),
};

public PartialOrder = ghost type (T: Type) {
    public PartialOrder(
        Less: function (a: T, b: T) -> proposition Type,
        LessOrEqual: function (a: T, b: T) -> proposition Type = function (a, b) { Or(Less(a, b), a == b) },
        irreflexive: function (a: T, less: Less(a, a)) -> Empty,
        transitive: function (a: T, b: T, c: T, ab: Less(a, b), bc: Less(b, c)) -> Less(a, c),
        to_less_or_equal: function (a: T = _, b: T = _, either: Or(Less(a, b), a == b)) -> LessOrEqual(a, b),
        from_less_or_equal: function (a: T, b: T, at_most: LessOrEqual(a, b)) -> Or(Less(a, b), a == b),
    ),
};

public DecidableEquality = free type (T: free Type) {
    public DecidableEquality(decide: function (a: T, b: T) -> Decision(a == b)),
};

public Addition = type (T: Type) {
    public Addition(
        Owes: function (a: T, b: T) -> proposition Type = function (a, b) { Unit },
        sum: function (a: T, b: T, owes: Owes(a, b)) -> T,
    ),
};
```

A relation that is a field writes `-> proposition Type`, so that `Less(a, b)`
is a proposition: two proofs of it are one (section 1.5), and it is held at
`ghost` (rule 2 of 1.3). A trait with no operations is a `ghost type` with
the relations and the laws as fields, as `Order` is. A trait with an
operation that runs is `free`, and `free type` says so: in the program it is
its fields in the program, code addresses.

`Order(T)` is the order of a type whose values run or not. Its laws are in
goal form, so 3.1 decides them where `Less` is arithmetic. `LessOrEqual` is
`Not(Less(b, a))` unless the instance gives its own, as a number does.
`trichotomy` is a ghost function that says which of `Less(a, b)`, `a == b`
and `Less(b, a)` holds, with its proof, and computes, as `Accessible` does,
so a proof splits on two values with no classical module: antisymmetry, the
laws of a pair and of a list, and `orders.partial` are proved once,
generically. `Comparison` of the prelude is that answer: `.Less(proof)`,
`.Equal(proof)` or `.Greater(proof)`, a `free type` whose tag runs, as
`Decision`'s does. `Or` of the prelude, a `proposition type` with
`.Left(proof)` and `.Right(proof)`, is one of two propositions.

`DecidableOrder(T)`, over copyable data, holds an `Order(T)` and `decide`,
which takes two values and gives their `Comparison`. Its propositions are
those of the `Order` inside, `decidable_order.order.Less(a, b)`, and its
`trichotomy` is `decide`. `decide` takes no token, so it is a term: it runs
under `constant`, stands in a type, and a proof may call it. Its proofs
come from the comparisons of numbers it calls and from `Equal` of a record,
computed field by field (section 1.5); a case given the wrong proof does
not check. A type whose values are copyable data writes a `DecidableOrder`;
a type whose values do not run writes an `Order` alone, since no code holds
its values. The form `decide(P)` (section 2.12) and the field `decide` are
one word for one act: the form decides a proposition of its table, the
field decides for its instance.

`PartialOrder(T)` is an order that is not total, sets by inclusion. Its
`LessOrEqual` is `Or(Less(a, b), a == b)` unless the instance gives its own,
and its laws tie it to `Less` and `Equal` in goal form. A partial order that
runs is decided by a function by name, and no generic algorithm takes one.
`orders.partial(order)` gives the `PartialOrder` of an `Order`, its laws
proved from `trichotomy`, for a lemma about partial orders.

`DecidableEquality(T)` decides `Equal` in code. `Equal` needs no trait.
Floats have no order trait and no `DecidableEquality`: the `<=` of IEEE 754
is no order, since `NaN <= NaN` is false and `0.0 <= -0.0` and `-0.0 <=
0.0` hold of two values that are not `Equal`. Their comparisons are the row
of section 2.12, `Before`, `BeforeOrSame` and `Same`.

`Addition`, `Subtraction`, `Multiplication`, `Division` and `Remainder` each
have the shape of `Addition`: `Owes`, what the operation owes, nothing by
default, and the operation, `sum`, `difference`, `product`, `quotient` or
`remainder`. The class of a field is computed at the instance (rule 2 of
1.3), so the `sum` of `Addition(Natural)` is erased and the `sum` of
`Addition(u64)` runs. At a number the operator is the extern itself, which
gives the equation of section 2.12; the instance's field wraps it and gives
the value alone, so generic code knows of a sum its type and nothing more.

**An instance** is a value of the trait, a definition of a module:

```
order_of_natural: Order(Natural) = .Order(NaturalLess, NaturalLessOrEqual, _, _, decide_order_of_natural, _, _);

public decidable_order_of_machine_integer = function (sign: constant Sign, width: constant Width)
    -> DecidableOrder(MachineInteger(sign, width))
{
    .DecidableOrder(
        decide = function (a, b) { decide_order_of_machine_integer(a, b) },
        order = order_of_machine_integer(sign, width),
    )
};
```

`DecidableOrder(T)` is not of class `ghost`, so the constructor names its
operations (section 2.3). A law the instance writes `_` is a hole of
function type to a proposition, decided by 3.1 under its parameters. An
order that is not arithmetic gives its laws by name. Two instances of one
type are two values, and there is no coherence rule: the call says which one
runs.

An instance is named `of_` and the other side. In the module of its trait it
is named for what it is over, `stream.of_file`: a definition named `u64`
would hide the prelude's `u64` in its own signature (section 2.9). In the
module of its type it is named for its trait, `point.of_decidable_order`.
Two of one trait at one type add what tells them apart:
`person.of_order_by_name`. The instances of the table (below) are named the
trait, `of`, the number: `order_of_natural`, `addition_of_part`,
`remainder_of_machine_integer`.

**The table.** For a number of the language the checker has a fixed table
of instances, as it has a fixed table of operators (section 2.12):

| Number | Traits the table gives | Instances |
|---|---|---|
| `Natural`, `Integer` | `Order`, and the five traits of arithmetic | `order_of_natural`, `addition_of_natural`, …, `remainder_of_integer` of the prelude |
| `Part` | `Order`, `Addition`, `Multiplication` | `order_of_part`, `addition_of_part`, `multiplication_of_part` of `memory.lus` |
| the eight integer types | `DecidableOrder` and the `Order` inside it, `DecidableEquality`, and the five traits of arithmetic | `order_of_machine_integer`, `decidable_order_of_machine_integer`, `decidable_equality_of_machine_integer`, `addition_of_machine_integer`, `subtraction_of_machine_integer`, `multiplication_of_machine_integer`, `division_of_machine_integer`, `remainder_of_machine_integer` of `machine.lus` |
| `f32`, `f64` | `Addition`, `Subtraction`, `Multiplication`, `Division` | `addition_of_float`, `subtraction_of_float`, `multiplication_of_float`, `division_of_float` of `floats.lus` |
| `Pointer(T)` | none: its `==` decides the equality of two numbers | |

At `Natural`, `Integer` and `Part` an instance is a constant of the number's
module. At the integer types it is a function of the keys of the type,
`function (sign: constant Sign, width: constant Width) ->
Trait(MachineInteger(sign, width))`, and at the floats a function of the
precision, `function (precision: constant Precision) ->
Trait(Float(precision))`. The table applies the function to the keys of the
type, closed or open, so it fills at `MachineInteger(sign, width)` with
`sign` and `width` keys of the definition, as `machine.lus` writes its code.
Where the binder it fills is a key of a call that runs, the instance is
computed, `constant { decidable_order_of_machine_integer(.Unsigned, .Bits64)
}`, a value form (section 2.15); where it is erased the call stands as it
is. The instances are `public`; what each holds at its number, its `Less`,
its `sum` and its `decide`, is private to the module.

Each instance owes what its operator owes (section 2.12): `Addition(u64)`
owes `Fits` and `Under`, `Division(i64)` owes `NotZero` and `Divides`,
`Subtraction(Natural)` owes `b <= a`, and an instance of floats or of parts
owes nothing. At an integer type the `Order` is read off the numbers:
`Less(a, b)` is the `Less` of `natural(a)` and `natural(b)`, or of `integer`
where they are signed, and `LessOrEqual` likewise, so a proposition about two
`u64` is the proposition about their numbers whichever way it is reached;
`Equal` computes the same way (section 1.5). `decide` is at most two
comparisons, each one instruction.

The table fills a binder whose type is one of these traits at a number of
the table: a key or an erased binder, of a function or of a type former,
`SortedMap(K = u64)` included. It fills after unification and before a
default. Where the number is still open there, it fills at the end of the
definition, after the literals are decided (section 2.11). Elsewhere the
binder is given by name, or takes its default. A trait a program declares is
never filled by the table: its instance is passed, or takes a default.

A program never writes the table's instance, nor one that converts to it:
that is LUS2046, checked on the source (section 2.12), so a generic body that
passes its own instance on writes none, whatever `T` becomes. Any other
instance at a number is legal: `sort(items, decidable_order =
decidable_orders.reversed())` sorts `u64` down.

**A function of a trait** takes the instance as a key, `decidable_order:
constant DecidableOrder(T)` (section 2.15), and is written once for every
instance. The definition is compiled once per instance, and every call
through a field of it is direct. There is no instance search, and no `T:
Order` for `T: Type, order: constant Order(T)`. The prelude has one such
function for each operation: `Less`, `LessOrEqual`, `sum`, `difference`,
`product`, `quotient` and `remainder` each read an instance of its trait,
and `minimum` and `maximum` are written once over a `DecidableOrder`:

```
public Less = function (T: Type = _, order: constant Order(T) = _, a: T, b: T) -> proposition Type { order.Less(a, b) };

public minimum = function (T: free Type, decidable_order: constant DecidableOrder(T), a: T, b: T) -> T {
    match decidable_order.decide(a, b) {
        .Less { a }
        .Equal { a }
        .Greater { b }
    }
};

smaller = minimum(a = x, b = y);                                              // u64: one min instruction
nearest = minimum(a = p, b = q, decidable_order = point.of_decidable_order);  // Point: given
larger = minimum(a = x, b = y, decidable_order = decidable_orders.reversed()); // u64: the opposite order
```

Where the table fills the instance, each of these is the operation of the
number: `Less(i, count)` is `i < count`, which the program writes so (section
2.12), and the name stands unapplied, `Sorted(Less, items)`. `minimum` and
`maximum` there elaborate to the extern of the number, as an operator does:
one `min` or `max` instruction at an integer type, whose equation a tuple
pattern names, `(minimum = m, same = e) = minimum(a = x, b = y);`, and whose
value 3.1 reads as `natural_minimum` or `integer_minimum` of the numbers. No
operator writes them, so `minimum(a, b)` is no second spelling. An instance
the program passes is read by its field: `order.Less(a, b)`,
`addition.sum(a = x, b = y, owes = o)`.

`decidable_order.decide(a, b)` is a field of function type applied, and the
names of the field's type are what the call writes, so a trait's binder
names are its interface. A binder that holds an instance is named by its
role where it has one, `item`, `key`, `first`, `second`, and by its trait in
lower case otherwise, `addition: Addition(T)`. A key passed on is closed
inside the instance, so `minimum` is compiled per instance through a
function that passes it.

A generic function that adds asks what each sum owes and passes it:

```
public total = function (
    T: free Type,
    addition: constant Addition(T),
    never_owes: function (a: T, b: T) -> addition.Owes(a, b),
    zero: T,
    items: List(T),
) -> T { ... addition.sum(a = so_far, b = item, owes = never_owes(so_far, item)) ... };

cost = total(items = prices, zero = 0.0);                                  // f64: from the table, owes nothing
moved = total(items = moves, zero = origin, addition = vec3.of_addition);  // Vec3: passed
bytes = total(items = lengths, zero = 0);                                  // u64: refused, 2^63 + 2^63 does not fit
```

**Data in memory.** An `ArrayList` is indexed by its items and used once, so
no `DecidableOrder` has it as carrier. Its order is that of its contents:
`orders.list(item)`, the `Order` of `List(T)` item by item. `array_list.
decide_order(left, right, item)` reads two vectors through their addresses
with read accesses and gives the `Comparison` of `left`'s items and
`right`'s in that order; `item` is the `DecidableOrder` of `T`, which the
table fills at a number. `left` and `right` may be one vector: each read
takes a part of its access, so one access is split between them (section
4.6), and the answer is `.Equal`. Text is ordered the same way, and so is a
value used once held behind an address, a heap of `Task`s by deadline. A
function that takes tokens is an action (section 4.5), so such a comparison
runs in code only, never in a type. The prelude names the type of such a
function once, `InPlaceDecider(T, order)`: two addresses, a read access to
each with the value of `T` it holds, and the accesses given back with the
`Comparison` of the two values in `order`. Every container keyed by data in
memory takes a value of that type, with the tokens in its type (section 4.5).

**Building an order.** An order is built from orders by the functions of two
modules of `std`, `orders` for `Order` and `decidable_orders` for
`DecidableOrder`. The modules are plural, so a binder named after its trait,
`order` or `decidable_order`, hides no module (section 2.9). Each builder
proves the laws of the order it gives from those of its parts, so a type
ordered by these pieces proves nothing by hand. Each is a function the
checker runs at a key, so what it gives is a value form, usable as an
instance, through which a call is direct (section 2.15). Its parts are
binders of the traits of the table, so the order of a number is never
written:

- `list(item)`, in `orders`: lists item by item, lexicographic. The first
  difference decides, and a list that ends first comes first: `[]` is below
  any other list, a prefix is below the list it begins, and two lists of
  equal items are `Equal`.
- `pair(first, second)`, in both: the order of `(first: A, second: B)`. The
  first values decide, and on a tie the second.
- `by_key(key, key_order, injective)`, in both: the order of a key computed
  from each value, with the key's order and `injective`, a proof that two
  values whose keys are equal are one, found where conversion shows it.
- `reversed(order)`, in both: the opposite order, for a descending sort or a
  heap of the largest.
- `from(Less, decide, irreflexive, transitive)`, in `decidable_orders`: an
  order written by hand. Its `trichotomy` is `decide`, and its `LessOrEqual`
  is `Not(Less(b, a))`, so no type that runs writes `trichotomy`.
- `equality(decidable_order)`, in `decidable_orders`: the
  `DecidableEquality` its `.Equal` case gives.
- `partial(order)`, in `orders`: the `PartialOrder` of an `Order`, above.

A builder of `decidable_orders` gives a `decide` made of the decisions of its
parts, and the matching builder of `orders` as its `order`. A top-level
instance computes one with `constant`:

```
// point.lus, with Point(x: u64, y: u64): by x, and on a tie by y
public of_decidable_order: DecidableOrder(Point) = constant {
    decidable_orders.by_key(
        key = function (p) { (first = p.x, second = p.y) },
        key_order = decidable_orders.pair(),
        injective = function (a, b, same) { same },
    )
};

// money.lus: values that do not run, ordered by cents; the order of Integer from the table
public of_order: Order(Money) = constant { orders.by_key(key = function (m) { m.cents }, injective = _) };
```

`injective` is `same` as it is: `Equal` of two `Point`s and `Equal` of their
two keys are both the tuple of the equalities of `x` and of `y`, by eta
(section 1.5). A key that does not tell values apart, records sorted by age,
is no order of the records: such a sort takes the key and the key's
`DecidableOrder`, as Rust's `sort_by_key` does, and so does a record with a
ghost field, whose equality no code decides.

**A trait with a type in it.** `Allocator` hands out cells and takes them
back. It chooses the type of its instances, `Instance`, and three formers
over an instance: `State(instance)`, what a program holds to reach it,
`Owned(instance, at, part)`, the right to free a cell it gave, and `Fits(T)`,
what it asks of the type of a cell. Its five operations have the types of
the externs of section 4.2, with `State(instance)` in the place of `Heap(instance)`,
`Owned(instance, …)` in the place of `Allocation` and `Fits(T)` in the place of
`Unit`. `split`, `join` and `leak` are the moves of `split_allocation`,
`join_allocation` and `leak` over `Owned`:

```
public Allocator = free type {
    public Allocator(
        Instance: ghost Type,
        State: function (instance: Instance) -> linear Type,
        Owned: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part) -> tracked Type,
        Fits: function (T: Type) -> ghost Type,
        allocate: function (T: linear Type, instance: Instance, state: State(instance), fits: Fits(T))
            -> (
                state,
                made: Option((at: Pointer(T), access: Access(at, .Uninitialized), allocation: Owned(instance, at, 1))),
            ),
        allocate_array: ...,
        resize: ...,
        deallocate: function (
            T: linear Type,
            instance: Instance,
            state: State(instance),
            at: Pointer(T),
            access: Access(at, .Uninitialized),
            allocation: Owned(instance, at, 1),
        ) -> (state),
        deallocate_array: ...,
        split: tracked function (
            instance: Instance,
            T: Type,
            at: Pointer(T),
            p: Part,
            q: Part,
            allocation: Owned(instance, at, part_sum(p, q)),
        ) -> (left: Owned(instance, at, p), right: Owned(instance, at, q)),
        join: ...,
        leak: tracked function (instance: Instance, T: Type, at: Pointer(T), part: Part, allocation: Owned(instance, at, part)),
        plain: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part, plain: NoMask(T))
            -> NoMask(Owned(instance, at, part)),
        objective: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part) -> Objective(Owned(instance, at, part)),
        shallow: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part)
            -> depth(Owned(instance, at, part)) < .Successor(depth(T)),
        objective_instance: Objective(Instance),
        home: function (here: Unit) -> Instance,
    ),
};

public malloc: Allocator = .Allocator(
    allocate,
    allocate_array,
    resize = resize_array,
    deallocate,
    deallocate_array,
    Instance = Name,
    State = HeapState,
    Owned = HeapAllocation,
    Fits = HeapFits,
    split = heap_split,
    join = heap_join,
    leak = heap_leak,
    home = function (here) { heap_instance },
);
```

`malloc` is the one instance of the library. Its `Instance` is `Name`, its
home `heap_instance`, its state `Heap(instance)`, its token an `Allocation` of `heap`
at its part, and its `Fits` is `Unit`; `heap_split`, `heap_join` and
`heap_leak` are `split_allocation`, `join_allocation` and `leak` at `heap`. It is a
value form: a constructor applied to the names of the functions and the
types that fill it. A constructor application is no call, so `malloc` is no
action, though its functions are: it unfolds, `memory.malloc.Owned` reduces
to `HeapAllocation` in a type, and a `ArrayList`, whose parameter `A` is an instance,
stands in a type (rule 6 of 1.3).

A state is a value of class `linear`, what a program holds to reach the
instance: the words of an arena's top and count, with the tokens of its
block beside them. `malloc`'s is a `Heap(instance)`, a token with no byte, which
stands where `linear Type` is asked, since the class of a type is a bound (rule 2
of 1.3). A binder whose type is a former of a key, `state: A.State(instance)`
with `A: constant Allocator`, is a token or a value by the key a call fixes. A
call that leaves it out asks the tokens in scope for it where the call ends,
after the key and its defaults are known (section 2.3); where it is a value,
the call writes it. So a program of `malloc` writes no state, and a program
of an arena writes its own.

`home` gives the instance a type names where it names none: the default of
`instance` in `ArrayList` is `A.home(.Unit)`. It is a function of `Unit` so that the
record is objective whatever `Instance` is (section 3.8).
`objective_instance` says that an instance is objective, for a lambda that
captures one.

`plain`, `objective` and `shallow` are laws on the token, as `irreflexive` and
`transitive` are laws of `Order`: it mentions no `Mask` where the type of its cell
mentions none, it is objective, and it reaches no more than the type of its
cell (sections 3.6, 3.8, 4.8). An instance leaves the four laws out, and a
hole decides each at its types. A generic function that holds the token
where a judgment is asked binds them, and they are facts in scope.

The token of an allocator has a part, its last argument, and the record's
`split` and `join` are its moves. So a cut below part 1 gives it at its part
scaled, as it gives an `Allocation`, and `Splits` holds of it (sections 2.10,
3.7): a `ArrayList` read through half of its access gives half of its
`A.Owned(instance, buffer, 1)`, where a content that holds a token with no part is
LUS4019. A record that leaves `split` out is LUS2002, and one whose `split`
keeps the token whole is LUS2001: a token whose part says nothing has no
`split` of that type, so no instance of such a token is written.

The one who writes an allocator declares its `Owned` beside the record, a
`tracked type` of its own or a function to one. The `Owned` of two records
are two formers, so the token of one does not answer a request of the other
(section 4.6). A token that holds another, as one over `malloc` holds an
`Allocation`, keeps its constructor private: in its own module the checker opens
it to reach the token inside (section 4.1), and nowhere else (LUS4022).
There is no receipt beside the token. An instance gets its memory from the
access to a block that it holds, cut by range, which is checked, or from an
`external`, which is that instance's trust boundary and nothing else's.

**An allocator written in Luminus.** An arena over one block of words from
`malloc` fills the record with no `external`:

- its instance is `Id(name, words, block)`: the name of a ghost state and the
  block. Its state and the token of each cell name the block through it, so
  nothing is agreed on at run time;
- its state is a `type` with bytes: the base, the top, the count of cells
  out, and the size, each a word, with the access to the words past the top,
  the `Allocation` of the block, the access of each chunk, and the authority of
  the ghost state beside them;
- a cell of `T` is the front of the fewest words that hold it, one at least,
  with `size_word(T)` words (section 4.2); its `Fits(T)` asks a whole
  layout, a size above 0, and an alignment that divides 8, which a hole
  computes on a closed `T`; the cell is aligned by `address_offset` (section
  2.10);
- its `Owned(instance, T, at, part)` holds a fragment of the ghost state at the
  slot of the cell, at `part`. `deallocate` joins the fragment at part 1 to the
  authority, which says the slot is out, and the access goes back into the
  slot. `join` reads the numbers of the cells: two slots at one address are
  at one place, so they are one;
- `resize` gives `.Error`: an arena never moves a cell, and `array_list.grow` takes
  a new one;
- closing the arena checks at run time that no cell is out, a count the ghost
  state ties to the tokens, and gives the block back to `malloc`.

`compiler/tests/build/an_arena` is that program: a `ArrayList` on the arena grows,
takes two items, reads them back, and is freed, and the arena after it.

**Fixing an instance in a type.** A type may take an instance as a parameter
with a default, and the instance is then in the type, for good, and costs
nothing:

```
public ArrayList = type (T: linear Type = _, items: List(T), A: Allocator = memory.malloc, instance: A.Instance = A.home(.Unit)) {
    ArrayList(
        count: u64,
        capacity: u64,
        buffer: Pointer(Array(T, capacity)),
        length_ok: count == length(items),
        capacity_ok: natural(count) <= natural(capacity),
        buffer_access: Access(buffer, append(contents(items), [.Uninitialized; truncated_difference(capacity, count)])),
        allocation: A.Owned(instance, buffer, 1),
    ),
};
```

`length_ok` and `capacity_ok` stand before `buffer_access`: the content of the block is
given for an array of `natural(capacity)` cells, and the two facts are what decide its
length (section 2.10).

`ArrayList(items)` is a `ArrayList` of `malloc`, and `ArrayList(items, A = mine, instance =
place)` one on an instance of another allocator, which is another type by
its token and by its instance. A function that mentions `A` only in types
takes it erased, `A: ghost Allocator`, with `instance: A.Instance`, and writes both
in the type of its vector, `Pointer(ArrayList(T = T, A = A, instance = instance))`: `size`,
`get`, `set`, `push`, `clear`, `lend`, `capacity`, `length_field_counts_items`. A function
that calls through `A` takes it as a key, `A: constant Allocator`, and its
state: `new`, `grow`, `reserve`, `deallocate`. A call through a field of the key, `A.allocate(T = Node)`, takes the
state and gives it back with a new cell: it is no term, by the type of the
field (rule 6 of 1.3). `Allocator` is `free`, so `A: Allocator` alone would be
a record of code addresses passed at every call, and every call through it
indirect.

```
public new = function (
    T: linear Type,
    A: constant Allocator = memory.malloc,
    instance: A.Instance = A.home(.Unit),
    state: A.State(instance),
    capacity: u64,
    fits: A.Fits(T),
) -> (state, made: Option(ArrayList(.Nil, T = T, A = A, instance = instance))) { ... };

.Some(value = numbers) = array_list.new(capacity = 16, T = u64).made else {
    .None { ... }
};                                 // `A` is `malloc`, `instance` is `heap_instance`, and the `Heap` in scope is found
```

`A.State(instance)` does not determine `A`, so `A` is the default or is given by
name. On an arena the state is a value and is written: `array_list.new(state =
mine, cap = 16, T = u64, A = arena, inst = place)`. A generic function
that calls through `A` writes its state and binds the one that comes back.

**A trait with a token for each value.** Where each value of the type has
a right of its own, a field gives the type of that right, and each
operation takes the right of its value and gives it back. `Stream` of
`stream.lus` is one:

```
public Stream = free type (T: free Type) {
    public Stream(
        Open: function (stream: T, waits: Waits) -> tracked Type,
        read: function (done: List(Event), host: Host(done), stream: T, waits: Waits,
            open: Open(stream, waits), may: May(waits), ...)
            -> (host: Host(append(_, done)), open, may, ...),
        write: function (done: List(Event), host: Host(done), stream: T, waits: Waits,
            open: Open(stream, waits), may: May(waits), ...)
            -> (host: Host(append(_, done)), open, may, ...),
        flush: function (done: List(Event), host: Host(done), stream: T, waits: Waits,
            open: Open(stream, waits), may: May(waits))
            -> (host: Host(append(_, done)), open, may, result: Result(Unit, Error)),
    ),
};

public of_file: Stream(Descriptor) = .Stream(
    read = system.read_bytes,
    write = system.write_bytes,
    flush = flush_descriptor,
);
```

`Open` is erased, and found from the type of `read`: for `of_file` it is
`system.Open`, by unification of `Open(stream, waits)` with the `Open(file,
waits)` of `read_bytes`. A right says how its operations wait, as an
`Open` of `system.lus` does (section 6), and each operation asks what that
mode asks, `May(waits)`, and adds its events to the trace of the `Host`
(section 4.2). Two function types are the same up to the names of their
binders, their defaults and which of them are implicit, and a call reads
the roles of the type it goes through (section 2.3), so `read_bytes` is the
field as it is. A value of `T` is copied,
as a `Descriptor` is, and its token is found at a call by that value:
`S.read(stream = input, buffer = cells.pointer, size = 64)`, with `S: constant
Stream(A)` and `input: A`, finds the `S.Open(input)` in scope. `S.Open` is
a field of the key, and a call of it stands in a type, as `A.State` does
(rule 6 of 1.3). A token for each value tells two values of one type
apart, two open files, which one `State` for the type would not.

Where one type has two instances, each is named for what it is over:
`of_file` and `of_socket` are both a `Stream(Descriptor)`.

**Fix or constrain.** Bodies that differ only in the operations take the
trait: one body, and the instance at the call. Bodies that differ are two
definitions, `sum_u64` and `sum_str`, with nothing at the call.

### 4.8 Invariants

An invariant is a content that several holders share, each of whom opens it
for a moment. `invariant.lus` declares its types:

```
public external ThreadId: ghost Type;
public external first: ThreadId;

public Kind = ghost type {
    public Atomic,
    public Local(thread: ThreadId),
    public Sequential(cells: List(Pointer(u64))),
};

public external Invariant: function (name: Name, P: tracked Type, kind: Kind, level: Natural) -> ghost Type;
public external Stake:     function (name: Name, part: Part) -> tracked Type;
public external Permanent: function (name: Name) -> ghost Type;

public Bound = ghost type {
    public Top,
    public At(level: Natural),
};

public Below = function (level: Natural, bound: Bound) -> ghost Type {
    match bound {
        .Top { Unit }
        .At(b) { level < b }
    }
};

public external Mask:      function (thread: ThreadId, bound: Bound) -> tracked Type;
public external Opened:    function (name: Name, kind: Kind, thread: ThreadId, bound: Bound) -> tracked Type;
```

- `Invariant(name, P, kind, level)` is a fact: the invariant `name` holds a
  content of type `P`. A fact is copied, so any number of holders know the
  invariant. `Name` is the type of the names of `logical.lus` (section 4.9).
- `P` is a `tracked Type`: the content is tokens and facts, and has no bytes
  (rule 2 of 1.3). It is at the lowest level of section 1.4, at every
  mention of `Invariant`: no field of it is a type, nor a function that
  gives one, at any depth. A content that holds one is LUS2006 where it is
  given.
- `Kind` says who opens the invariant, and for how long: `.Atomic`, any
  thread, around one atomic instruction; `.Local(thread)`, that thread only,
  across any number of instructions; `.Sequential(cells)`, any thread, around
  one instruction over a sequential cell at one of the addresses `cells`
  (below, and section 4.10).
- The content of an invariant that any thread opens, of kind `.Atomic` or
  `.Sequential`, is objective (section 3.8): the thread that closes it and
  the thread that opens it next have not seen the same writes. What is not
  objective goes into such a content under a stamp, `At(Q, v)`, and never as
  it is (section 4.10). The content of a `.Local` invariant is any content.
- `Stake(name, part)` is the right to cancel the invariant, a token with a
  part. Any part of it opens the invariant, and the whole one cancels it. It
  is split and joined by part, as an access is, by `split_stake` and
  `join_stake`, two moves of the checker (section 4.6).
- `Permanent(name)` is a fact: the invariant lasts for ever.
- `Mask(thread, bound)` is the right of a thread to open the invariants
  whose level is below `bound`, those of the levels where
  `Below(level, bound)` holds. A `Bound` is `.Top`, above every level, or
  `.At(b)`. `Mask(thread, .Top)` is every invariant of the thread, closed
  (below). Where the bound is known `Below` is `Unit`, which the checker
  builds, or `NaturalLess(level, b)`, which it decides (section 3.1), as `Runs` is
  (below). Where the bound is a variable, `Below(level, bound)` does not
  reduce, and a call writes it, `above = above`, as it writes `runs` where
  the kind is a variable. A `ThreadId` is erased, and nobody builds one. `first` is the
  first thread, the one that runs `main`: a declared `ThreadId`.
- `Opened(name, kind, thread, bound)` is the token of an invariant that is
  open. It records the `Mask` that its `open` took, so `close` gives that
  one back and no other.

**The five moves.** An invariant is made, opened, closed and ended by five
tracked functions of `invariant.lus`, so none of them is code:

```
public Owed = function (kind: Kind, Q: ghost Type) -> ghost Type {
    match kind {
        .Atomic { Q }
        .Local(_) { Unit }
        .Sequential(_) { Q }
    }
};

public Runs = function (kind: Kind, thread: ThreadId) -> ghost Type {
    match kind {
        .Atomic { Unit }
        .Local(owner) { Equal(owner, thread) }
        .Sequential(_) { Unit }
    }
};

public external create: tracked function (
    P: function (name: Name) -> tracked Type, Left: function (name: Name) -> tracked Type,
    Kept: tracked Type,
    kind: Kind, level: Natural, thread: ThreadId, bound: Bound,
    deep: function (name: Name) -> depth(P(name)) < level,
    plain: function (name: Name) -> NoMask(P(name)), above: Below(level, bound),
    runs: Runs(kind, thread),
    objective: Owed(kind, function (name: Name) -> Objective(P(name))),
    kept: Kept,
    fill: tracked function (name: Name, stake: Stake(name, 1), kept: Kept)
        -> (inside: P(name), left: Left(name)),
    mask: Mask(thread, bound),
) -> (name: Name, handle: Invariant(name, P(name), kind, level), left: Left(name), mask);

public external open: tracked function (name: Name, P: tracked Type, kind: Kind, level: Natural,
                                   thread: ThreadId, bound: Bound,
                                   handle: Invariant(name, P, kind, level), above: Below(level, bound),
                                   runs: Runs(kind, thread),
                                   stake: Stake(name, _), mask: Mask(thread, bound))
    -> (inside: P, opened: Opened(name, kind, thread, bound), stake, mask: Mask(thread, .At(level)));

public external close: tracked function (name: Name, P: tracked Type, kind: Kind, level: Natural,
                                    thread: ThreadId, bound: Bound,
                                    handle: Invariant(name, P, kind, level),
                                    objective: Owed(kind, Objective(P)),
                                    opened: Opened(name, kind, thread, bound),
                                    inside: P, mask: Mask(thread, .At(level)))
    -> (mask: Mask(thread, bound));

public external cancel: tracked function (name: Name, P: tracked Type, kind: Kind, level: Natural,
                                     thread: ThreadId, bound: Bound,
                                     handle: Invariant(name, P, kind, level), above: Below(level, bound),
                                     runs: Runs(kind, thread),
                                     stake: Stake(name, 1), mask: Mask(thread, bound))
    -> (inside: P, mask);

public external make_permanent: tracked function (name: Name, stake: Stake(name, 1)) -> Permanent(name);
```

- `create` takes the content as a family over the name, `P`, and gives the
  name to the content. `fill` makes the content with the whole `Stake` of the
  new invariant in hand, so a content may keep parts of the stake of its own
  invariant. What `fill` does not put in the content it gives as `left`, of
  a family `Left` over the name too: the `Stake`, or what is left of it.
- The argument for `fill` is a lambda for a tracked function type, and
  captures no token (section 2.5). What it makes the content from is the
  kept part, `kept`, of some type `Kept`, which is found as the kept part of
  a `Trade` is (section 4.9). A call writes `P`, `Left`, `Kept`, `kind`,
  `level` and `fill`.
- `create` takes a `Mask` whose bound is above the level, which it gives
  back: the content goes into the part of the world that the mask owns. It
  owes `above`, `Below(level, bound)`, and `deep`, that the level is above
  the depth of the content at every name, and `plain`, that the content
  mentions no `Mask` or `Opened` at any name (section 4.8). It gives a new
  name, the fact and `left`.
- `create` and `close` owe `objective`, of the type `Owed(kind, Q)`: what is
  owed of a content, by the kind of the invariant. Where the kind is
  `.Atomic` or `.Sequential` it is `Q`, the fact `Objective(P)`, which the
  checker decides by looking at `P` (section 3.8). Where the kind is `.Local`
  nothing is owed: the binder is a `Unit`, which the checker builds, and the
  call leaves it out (section 2.3). `Owed` declares the sort `ghost Type`: both
  of its branches are of class `ghost`, so a binder of that type writes no mark
  (rule 2 of 1.3).
- `create`, `open` and `cancel` owe `runs`, of the type `Runs(kind, thread)`:
  what the thread of the `Mask` owes to the kind of the invariant. Where the
  kind is `.Local(owner)` it is `Equal(owner, thread)`, which the checker
  decides. Where it is `.Atomic` or `.Sequential` it is a `Unit`, and the call
  leaves it out. `close` takes the `Opened`, which records the thread of its
  `open`.
- `open` takes the fact, any part of the `Stake`, which it gives back, and a
  `Mask` whose bound is above the level, `.Top` included. It gives the
  content, an `Opened` and the `Mask` at the level, `.At(level)`. Where no `Stake` answers, the `Permanent` of
  that name answers the request, as a `Frozen` answers for an access
  (section 4.6): the checker writes `open_permanent`, which is `open` with
  the fact in the place of the `Stake`.
- `close` takes the fact, which says what the content is, with the `Opened`,
  the content and the `Mask` at the level. It gives the `Mask` at the bound
  that the `Opened` records, `.Top` where the `open` took the `Mask` at
  `.Top`.
- `cancel` takes the fact, the whole `Stake`, and a `Mask` whose bound is
  above the level, which it gives back. It gives the content, and nobody
  opens the invariant again. An invariant that is open is not cancelled: the
  `Mask` held while it is open is at its level, and not above.
- `make_permanent` takes the whole `Stake` and gives the fact
  `Permanent(name)`, bare.

```
public external open_permanent: tracked function (name: Name, P: tracked Type, kind: Kind, level: Natural,
                                             thread: ThreadId, bound: Bound,
                                             handle: Invariant(name, P, kind, level), above: Below(level, bound),
                                             runs: Runs(kind, thread),
                                             permanent: Permanent(name), mask: Mask(thread, bound))
    -> (inside: P, opened: Opened(name, kind, thread, bound), mask: Mask(thread, .At(level)));

public external split_stake: tracked function (name: Name, p: Part, q: Part, stake: Stake(name, part_sum(p, q)))
    -> (left: Stake(name, p), right: Stake(name, q));
public external join_stake: tracked function (name: Name, p: Part, q: Part,
                                         left: Stake(name, p), right: Stake(name, q))
    -> (stake: Stake(name, part_sum(p, q)));
```

The three are moves of the checker, and a program has no need to call one
(section 4.6).

The content that `close` takes is of the type `P` of the fact, so what an
invariant holds is true again each time it is closed. A `Stake` left at the
`}` of its scope is a leak, the usage error of 1.1 (LUS4001): it is
cancelled, or it is made permanent. Only `make_permanent` makes an invariant
last for ever.

**Levels.** The level of an invariant is above the depth of its content:
`create` owes `NaturalLess(depth(P(name)), level)` at every name, which the checker
decides by looking at `P` (section 3.6, LUS3006). So a content reaches only
masks whose bound is below its level. There is no later modality: the
content that `open` gives is the content, as it is.

- A function kept in the content of an invariant never opens that invariant,
  nor one of its level or above: it would take a `Mask` of a bound above that
  level, and the `create` of such a content is refused. A `Mask` at `.Top`
  is above every level.
- An invariant may hold the fact of an invariant of any level, its own
  included: an `Invariant` is a fact, and reaches no `Mask` (section 3.6).
- `open` takes a `Mask` whose bound is above the level and gives the `Mask`
  at the level. So two invariants of one level are never open together, and
  invariants open from the higher level to the lower.

**An atomic invariant.** While the `Opened` of an `.Atomic` invariant is
held, the code admits calls of tracked and erased functions, constructors,
`prophecy.resolve`, statements on erased or tracked values, a binding with a
pattern that one constructor fits, and at most one atomic instruction
(section 4.10), and nothing else that runs: no other call that
runs, no `match` on a value in the program, and no loop. A read or a write
of a cell, `x.dereference` or a write through an address, and the frame of a local
cell run, and are refused as a call that runs is. A statement on an
erased or a tracked value may stand there: a binding of an erased value, a
binding with a pattern on a fact, `.Reflexivity = equal;`, a `match` on a value held
`tracked` (rule 5 of 1.3). None of them is an instruction. A binding with a
pattern that one constructor fits, on a value in the program, is no jump and
may stand there too: the result of the instruction is taken apart so. A list
literal, the address of a local with an address, `x.pointer`, and the address of
a field, `p.f.pointer`, are no instruction and may stand there. A machine
operation in an argument of the instruction, `old + 1` as the value it
stores, is a call that runs and is refused: the program computes it before
`open`. What is refused is what runs. The `Opened` is held from the call that gives it to
the call that takes it, and no longer, though its name stays in scope. The
rule is checked at every statement while the `Opened` is held, and not where
the invariant is closed. So code that never closes it is refused too, at the
first statement that breaks the rule (LUS4024). A `.Sequential` invariant
follows the same rule, and so does an `Opened` whose kind is not forced, a
parameter `kind: Kind`: some call gives it `.Atomic`. `peek` of section 4.10 opens an `.Atomic` invariant around a load.

**A sequential invariant.** An invariant of kind `.Sequential(cells)` is an
`.Atomic` invariant that says which instruction stands where it is open.
While its `Opened` is held, the one instruction is an instruction over a
sequential cell, `sequential_load`, `sequential_store`, `sequential_compare_exchange` or
`sequential_read_modify_write` (section 4.10), and its `at` is one of
`cells`. Any other instruction there is refused where it stands (LUS4029):
an instruction of `atomic.lus` that takes an order, a `fence`, and an
instruction over a sequential cell that `cells` does not list.

- `at` is one of `cells` where `cells` reduces to a list, `.Prepend(a, rest)`,
  and `at` and one of its elements are equal by reduction, as two types are
  (section 3.4). No fact is asked and no hole is decided: an address that is
  not found so is not listed.
- Where several such `Opened` are held, the instruction is at an address
  that each of them lists.
- The rule reads a kind that is written `.Sequential(cells)`. An `Opened`
  whose kind is not forced follows the rule of `.Atomic`, which admits any
  one instruction.
- The content of the invariant holds the `SequentialCell` of each cell that is
  accessed where it is open: the instruction takes that token, and the
  `close` wants it back. Nothing more is asked of the content. A `SequentialCell`
  at an address that `cells` does not list is in the content as any token
  is, and no instruction reaches it there.

So the kind of the invariant says which cells are accessed under it, each
by one instruction at `seq_cst` (section 5), and nothing else of the
machine runs while it is open. That every access to a sequential cell is at
`.Sequential` does not rest on the kind: no instruction with another order
takes a `SequentialCell` (section 4.10). So an `.Atomic` invariant holds a
`SequentialCell` too, and so does a `.Local` one.

There is one count of instructions while any `Opened` of an `.Atomic` or a
`.Sequential` invariant, or of a kind that is not forced, is held: an
invariant opened inside another shares it, and it starts again only when
none is held. A tracked call that takes such an `Opened` and gives one does
not start the count again. A function that runs neither takes nor gives such
an `Opened`: only a tracked function passes it on. A call that runs and takes
or gives one is refused where it stands, and the atomic instructions take
none; the declaration of a function that runs with such a binder or such a
result is refused too (LUS4024).

**A local invariant.** An invariant of kind `.Local(thread)` is made,
opened, closed and cancelled with the `Mask` of that thread, and of no
other: the thread of the `Mask` is the thread of the kind. `runs` says so:
`Runs(.Local(owner), thread)` is `Equal(owner, thread)`. With the `Mask` of
another thread the equation is not decided, and the call is an error. Its
content is any content: an
access goes in as it is. Nothing has to find it closed, so the rule of an
atomic invariant does not hold of it. Its `Opened` is held across any number
of instructions, and an `.Atomic` invariant of a lower level is opened and
closed while it is open. Another thread may hold the fact, and has no `Mask`
that opens it.

**Masks.** `Mask`, `Opened` and `Blocking` are of the thread that holds them,
and are never stored. No
field of a `type`, no state given to `spawn`, no content of an invariant and
no kept part of a `Trade` has a type that mentions one (LUS4025), and
`NoMask(S)` says that `S` mentions none. They are
binders and results of functions, and nothing else: a result gives one back.
A type mentions one when the walk of section 3.6 meets one in it, but for
three things it does not read: a function type, whose binders and result are
where the two stand; the `Give` and the `Get` of a `Trade`, which are
the binder and the result of its step; and a type of class `ghost`, which has no
value in the program and so stores nothing, as `Filled(state)` and
`Valid(T, bytes)`. A field held at `ghost` whose type is a `Mask` still mentions
one: the type is `tracked`. A family that calls itself on other
terms for ever, a definition by cases on a variable whose type is of
another class, mentions
none the walk meets: the walk stops at the limit of 3.6 inside the first
`match` of it that does not reduce, and goes on with the rest of the type,
so a field after it is read. What is stored there is asked again at each
instance where it is given. A `match` that does not reduce is read branch by
branch whatever the type of what it takes apart, `Rep(layout(T))` as well.

What is stored may be of a type variable, which the walk does not read. So
the rule is a judgment too: `NoMask(S)` of the prelude says that `S`
mentions no `Mask` or `Opened`.

```
public external NoMask: function (S: Type) -> ghost Type;
```

It is a goal form, decided by looking at the type with the walk of
"mentions", as `Splits` and `Objective` are (sections 3.7 and 3.8): every
field counts, the erased ones too, and a type of class `ghost` mentions none.
`spawn` owes it of its state,
`invariant.create` of its content, and `trade.make` of its kept part. On a
type variable, an application of a variable and a call of a definition that
does not reduce it is not decided by looking: a hole reads the facts
`NoMask(X)` in scope for them, so generic code takes the fact as a
parameter, `plain: NoMask(S)`, and a call decides it at its `S`. When it
fails the error is LUS4025.

A thread has one `Mask`. That of the first thread,
`Mask(invariant.first, .Top)`, is in scope in `main` from its first
statement, with no name, as the access to a cell of static memory is, and
`main` may leave it (section 4.2). `run` of `spawn` takes that of its thread
at `.Top` and gives it back at `.Top`. No function makes a `Mask`, and none
ends one but `main` and the end of a thread.

- `open` lowers the `Mask` to `.At(level)`, and `close` gives back the one
  that the `Opened` records. So the `Mask` that comes back is the one that
  `open` took, at the bound it had, and a `Mask` at `.Top` is held only
  while every invariant of its thread is closed. An invariant that is open
  is not opened again: the `Mask` held while it is open is at its level.
- A thread holds one `Mask`, so its invariants open from the higher level
  to the lower, and each one once.

### 4.9 Ghost state

Ghost state is a token that stands for no memory: a count of handles, the
state of a protocol, a promise. The library builds every kind of it from one
former, in `logical.lus`.

**An algebra.** `Algebra(M)` is a record of the library over a type `M` of
specification data. An instance is a value of it, and its laws are fields,
so an instance is their proof:

```
public Algebra = ghost type (M: ghost Type) {
    public Algebra(
        join: function (a: M, b: M) -> M,
        Valid: function (a: M) -> ghost Type,
        core: function (a: M) -> M,
        core_more: function (a: M, b: M) -> M,
        associative: function (a: M, b: M, c: M) -> Equal(join(join(a, b), c), join(a, join(b, c))),
        commutative: function (a: M, b: M) -> Equal(join(a, b), join(b, a)),
        valid_part: function (a: M, b: M, valid: Valid(join(a, b))) -> Valid(a),
        core_left: function (a: M) -> Equal(join(core(a), a), a),
        core_twice: function (a: M) -> Equal(core(core(a)), core(a)),
        core_grows: function (a: M, b: M) -> Equal(core(join(a, b)), join(core(a), core_more(a, b))),
    ),
};
```

- `join` puts two values together: what two holders hold between them.
- `Valid` says which values may be held. A part of what is valid is valid:
  `valid_part`.
- `core` is the part of a value that is copied: it joins the value and
  changes nothing, and it is its own core. It is a function, so every value
  has a core. An algebra whose values have nothing to copy has a value that
  holds nothing, and that is the core of each.
- `core_more` is what the core of a join has more than the core of its left
  side: `core_grows`.

```
public external Name: ghost Type;
public external Own: function (M: ghost Type = _, algebra: Algebra(M), name: Name, value: M) -> tracked Type;
```

`Own(algebra, name, value)` is a token: its holder holds `value` of the
ghost state `name`, in that algebra. It is objective (section 3.8): ghost
state does not depend on what a thread has seen. A `Name` is erased, and
nobody builds one. An invariant and an atomic cell have a `Name` each
(sections 4.8 and 4.10). Six tracked functions of `logical.lus` are all that
is assumed of ghost state:

```
public external make: tracked function (M: ghost Type, algebra: Algebra(M), value: M,
                                   valid: algebra.Valid(value))
    -> (name: Name, own: Own(algebra, name, value));

public external cut: tracked function (M: ghost Type, algebra: Algebra(M), name: Name, a: M, b: M,
                                  own: Own(algebra, name, algebra.join(a, b)))
    -> (left: Own(algebra, name, a), right: Own(algebra, name, b));

public external join: tracked function (M: ghost Type, algebra: Algebra(M), name: Name, a: M, b: M,
                                   left: Own(algebra, name, a), right: Own(algebra, name, b))
    -> (own: Own(algebra, name, algebra.join(a, b)));

public external valid: tracked function (M: ghost Type, algebra: Algebra(M), name: Name, value: M,
                                    objective: Objective(algebra.Valid(value)),
                                    own: Own(algebra, name, value))
    -> (own, fact: algebra.Valid(value));

public external update: tracked function (
    M: ghost Type, algebra: Algebra(M), name: Name, a: M, b: M,
    framed: function (frame: M, valid: algebra.Valid(algebra.join(a, frame)))
        -> algebra.Valid(algebra.join(b, frame)),
    own: Own(algebra, name, a),
) -> (own: Own(algebra, name, b));

public external forget: tracked function (M: ghost Type, algebra: Algebra(M), name: Name, value: M,
                                     own: Own(algebra, name, value));
```

- `make` makes a name from a value that is valid, with the `Own` of that
  value. The name is new: only the type of the `Own` speaks of it.
- `cut` cuts an `Own` of the join of two values into the `Own` of each, and
  `join` joins them back. A call of `cut` writes `a` and `b`: nothing is
  found under the join, which is a field applied (section 2.3).
- `valid` gives the fact that the value held is valid. It owes `objective`,
  `Objective(algebra.Valid(value))`. An `Own` is objective, so it goes to any
  thread as it is, and the fact comes out of it there. With a `Valid` that is
  an `In(v)`, or that holds one, the fact would carry what one thread has seen
  to another, which has not seen it. The checker decides `objective` at each
  algebra and each value by looking at the type, and in a generic body it
  reads the facts `Objective` in scope (section 3.8).
- `update` changes an `Own` of `a` into an `Own` of `b`. It owes `framed`:
  whatever is valid with `a` is valid with `b`, so what the other holders have
  stays valid. `a` alone is `a` with its core, so there is one case.
- `forget` ends an `Own`: it takes it and gives nothing. Ghost state is no
  resource of the machine, so nothing is freed, and what the other holders
  have stays valid, by `valid_part`. Nothing else ends an `Own`. `count_end`
  of `arc.lus` gives up this way the count of an `Arc` whose last handle is
  gone.
- `copy` is a definition, and nothing more is assumed for it: the core of a
  value is cut from the value, which stays as it was, by `core_left`.

**`Law`.** `Law(S)` is a record of the library that describes a state machine
over a type `S`. A value of `S` is a piece of the state: what one holder has
of it.

```
public Law = ghost type (S: ghost Type) {
    public Law(
        join: function (a: S, b: S) -> S,
        empty: S,
        Invariant: function (state: S) -> ghost Type,
        Step: function (from: S, to: S) -> ghost Type,
        plain: Objective(S),
        associative: function (a: S, b: S, c: S) -> Equal(join(join(a, b), c), join(a, join(b, c))),
        commutative: function (a: S, b: S) -> Equal(join(a, b), join(b, a)),
        unit: function (a: S) -> Equal(join(empty, a), a),
        keeps: function (from: S, to: S, rest: S, step: Step(from, to), invariant_holds: Invariant(join(from, rest)))
            -> Invariant(join(to, rest)),
    ),
};

public Admits = ghost type (S: ghost Type = _, law: Law(S), piece: S) {
    public Admits(rest: S, holds: law.Invariant(law.join(piece, rest))),
};

public Token = function (S: ghost Type = _, law: Law(S), name: Name, piece: S) -> tracked Type {
    Own(algebra(law), name, piece)
};
```

- `join` puts two pieces together, and `empty` is the piece that holds
  nothing. `Invariant` is the invariant, which holds of the whole state. `Step` is
  the transitions, each from a piece to a piece, and `keeps` says that a
  transition keeps the invariant, whatever the other pieces are. `plain` says
  that a piece does not depend on what a thread has seen.
- `Admits(law, piece)` says that a piece is valid: some rest completes it to a
  state that the invariant holds of.
- `algebra(law)` is the algebra of a `Law`, a definition. Its join is that of
  the pieces, its `Valid` is `Admits`, and the core of every piece is `empty`.
  Its laws are proved, so a `Law` adds nothing to what is assumed.
- `Token(law, name, piece)` is the `Own` of that algebra: a token that changes
  only as the transitions allow. It is cut and joined by `cut` and `join`,
  `valid` gives its `Admits`, and `forget` ends it.
- `start(law, state, holds)` makes a new state machine from a whole state that
  the invariant holds of, and gives its name with the `Token` of the whole
  state.
- `step` is one transition. It takes `by: law.Step(from, to)` and a `Token` of
  `from`, and gives a `Token` of `to`. It owes `stepped: Objective(law.Step(from,
  to))`: its proof of `framed` is a lambda that captures `by`, and no lambda
  captures a fact that is not objective (section 2.5).
- `duplicate(law, piece, twice, token)` takes a `Token` of a piece that
  joins itself to itself, `twice: Equal(law.join(piece, piece), piece)`, and
  gives two `Token`s of it. It is a definition: `cut` at `a = piece` and `b =
  piece`.

**The kinds of a field.** A field of the state is a field of `S`, and its
kind is how `join` puts two pieces of it together. `logical.lus` gives these
kinds, each with its join and its laws, proved:

- `Variable(V)` is a field that one piece holds, with three constructors:
  `.Free`, `.Held(value)`, and `.Clash`, which two pieces that both hold it
  join to, and which the invariant of the machine refuses. `variable_join`
  is its join, and `variable_join_is_associative` and `variable_join_is_commutative` are its laws. `V` is
  of any class.
- A counter is a `Natural` whose join is `natural_sum`: `counter_sum_is_associative` and
  `counter_sum_is_commutative` are its laws. The count of handles of `arc.lus` is a `Law`
  of two fields, a variable and a counter, and the tickets of `mutex.lus` a
  `Law` of one counter.
- `Agreed(V)` is a value set once and known for ever, with three
  constructors: `.Free`, `.Known(value)` and `.Clash`. `agreed_join(equal, a,
  b)` takes `eq: ghost function (a: V, b: V) -> Decision(Equal(a, b))`. Two `.Known` of
  equal values join to the first, `agreed_join_of_equal_is_known`, and two of values that
  differ join to `.Clash`, `agreed_join_of_different_is_clash`. Two `.Known` whose join is not
  `.Clash` hold equal values, `agreed_without_clash_gives_equal`. `agreed_join_is_associative` and
  `agreed_join_is_commutative` are its laws, and `agreed_join_with_itself_is_itself` says that every value joins
  itself to itself.
- `AtLeast` is a lower bound that only grows, with one constructor,
  `.AtLeast(bound)`. `at_least_join` joins two bounds to the larger, written
  `natural_sum(n, truncated_difference(m, n))`, so section 3.1 decides its laws: `at_least_join_is_associative`,
  `at_least_join_is_commutative`, `zero_is_unit_of_at_least_join` at `.AtLeast(0)`, and `at_least_join_with_itself_is_itself`.
- `Map(K, F)` is a finite map from keys of type `K` to entries of type `F`,
  below. Two maps join key by key.

A piece of `Agreed` or of `AtLeast`, and a map of them, joins itself to
itself: it is **persistent**. Its holder gives a copy to another holder by
`duplicate`. A piece of a state of several fields is persistent where each
field is persistent, `.Free` at a `Variable` and zero at a counter.

**Maps.** `Map(K, F)` is a binary trie:

```
public Positive = ghost type { public One, public Even(half: Self), public Odd(half: Self) };

public Node = ghost type (F: ghost Type) {
    public Right(right: Self(F)),
    public Here(value: F),
    public HereRight(value: F, right: Self(F)),
    public Left(left: Self(F)),
    public LeftRight(left: Self(F), right: Self(F)),
    public LeftHere(left: Self(F), value: F),
    public LeftHereRight(left: Self(F), value: F, right: Self(F)),
};

public Map = ghost type (K: Type, F: ghost Type) { public Nothing, public Nodes(node: Node(F)) };

public Joins = ghost type (F: ghost Type) {
    public Joins(
        join: function (a: F, b: F) -> F,
        associative: function (a: F, b: F, c: F) -> Equal(join(join(a, b), c), join(a, join(b, c))),
        commutative: function (a: F, b: F) -> Equal(join(a, b), join(b, a)),
    ),
};

public Key = ghost type (K: Type) {
    public Key(
        at: function (key: K) -> Positive,
        injective: function (a: K = _, b: K = _, same: Equal(at(a), at(b))) -> Equal(a, b),
    ),
};
```

- A `Positive` is a number above zero in binary, read from its low bit:
  `.One` is 1, `.Even(p)` is 2p and `.Odd(p)` is 2p + 1. A key goes down the
  left of a node where its bit is 0 and down the right where it is 1, and
  stops at `.One`.
- A `Node` holds a left subtree, an entry and a right subtree, one of them
  at least: it has one constructor for each of the seven ways. `.Nothing` is
  the map that holds nothing, and `.Nodes(node)` any other. So a map that
  holds nothing at a key does not store it, two maps with the same entries
  are one value, and the laws of the join hold under `Equal`.
- `Joins(F)` is how two entries join where both maps hold one: a join and
  its laws. An entry that holds nothing is not stored, so it has no unit.
- `Key(K)` is a type of keys: where each key goes, and that two keys that go
  to one place are one key. `K` is in the type of a map and nowhere in its
  value. `positive_key`, `natural_key` and `machine_integer_key(sign, width)` are the
  keys of `Positive`, of `Natural` and of the machine integers, by their value.
  `positive_of_natural(n)` is n + 1 in binary, a bit at each step, so a lookup
  at a closed key computes in as many steps as the key has bits.
  A `Pointer` is no key: two addresses of two allocations may have one number
  (section 2.10). Its number, `address(at)`, is a `u64`, and a key of
  `machine_integer_key`.
- `map_join(joins, a, b)` is the join of two maps, `map_singleton(keys, key,
  value)` the map of one entry, and `map_lookup(keys, map, key)` the entry at
  a key, an `Option(F)`. `option_join(joins, a, b)` joins two entries that
  may be `.None`.
- `map_insert(keys, map, key, value)` is the map with `value` at `key`, and
  `map_delete(keys, map, key)` the map with nothing there. Both build again
  the nodes on the way to the key, so the map stays canonical.
- `map_find(map, at)` is the entry at a `Positive`, whatever `K` is.
- `map_join_is_associative`, `map_join_is_commutative` and `nothing_is_unit_of_map_join` are the laws of `map_join`, at any
  `Joins`. `map_join_with_itself_is_itself` says that a map whose entries join themselves to
  themselves joins itself to itself.
- `lookup_in_join_is_join_of_lookups` says that the entry of a join is the join of the
  entries, `lookup_in_singleton_at_key_is_value` that the map of one entry holds it at its
  key, `lookup_in_singleton_elsewhere_is_none` that it holds nothing at a key that differs, and
  `lookup_in_empty_map_is_none` that `.Nothing` holds nothing.
- `lookup_after_insert_is_value` says that an insert holds its value at its key,
  `lookup_after_delete_is_none` that a delete holds nothing there, and
  `insert_leaves_other_keys` and `delete_leaves_other_keys` that each keeps
  the entry at a key that differs.
- `maps_with_same_entries_are_equal` says that two maps with the same entry at every `Positive`, by
  `map_find`, are one map. Its fact is over `Positive` and not over the keys
  of a `Key`, which need not reach every `Positive`.

The kinds of map are `Map` at a `Joins`:

| Kind | Type | Joins |
|---|---|---|
| a map | `VariableMap(K, V)`, `Map(K, Variable(V))` | `variable_joins(V)` |
| a set | `VariableSet(K)`, `Map(K, Variable(Unit))` | `variable_joins(Unit)` |
| a multiset | `Multiset(K)`, `Map(K, Natural)` | `count_joins` |
| a persistent map | `AgreedMap(K, V)`, `Map(K, Agreed(V))` | `agreed_joins(V, equal)` |
| a persistent set | `AgreedSet(K)`, `Map(K, Agreed(Unit))` | `agreed_joins(Unit, equal_unit)` |

A multiset stores a count as one less, so that zero is never stored: the
entry `c` says `c + 1` times, and `count_joins` joins `a` and `b` to `a + b +
1`. `at_least_joins` is the `Joins` of `AtLeast`, for a map of lower
bounds. `agreed_map_join_with_itself_is_itself` and `agreed_set_join_with_itself_is_itself` are `map_join_with_itself_is_itself` at the two
persistent kinds.

**A constant.** A constant of a state machine, as the capacity of a table,
is no field of the state. It is a parameter of the function that makes the
`Law`: `slots(capacity)` of `examples/slots.lus`, and `issued(tickets)` of
`mutex.lus`. A `Token` names its `Law` in its type, so every holder has the
constant, and the invariant speaks of it: the holder of a slot knows that the
slot is below the capacity.

**Prophecies.** `prophecy.lus` declares a token for a value that the program
has not read yet:

```
public external Prophecy: function (V: Type = _, name: Name, values: List(V)) -> tracked Type;
```

`Prophecy(name, values)` holds the values that it will be resolved with, in
order. Three functions of `prophecy.lus` make one, resolve it and end it:

```
public external new: tracked function (V: Type)
    -> (name: Name, values: List(V), prophecy: Prophecy(name, values));

public external resolve: function (V: free Type, name: Name, values: List(V), value: V,
                              filled: Filled(value), valid: Valid(V, to_bytes(value)),
                              prophecy: Prophecy(name, values))
    -> (rest: List(V), same: Equal(values, .Prepend(value, rest)), prophecy: Prophecy(name, rest));

public external end: tracked function (V: Type, name: Name, values: List(V),
                                  prophecy: Prophecy(name, values));
```

- `prophecy.new` makes a `Prophecy`, with a new name and a new list. The
  list is erased, and nothing is known of it: a proof reads it before the
  program has the values.
- `prophecy.resolve` takes a `value` in the program and the `Prophecy`. It
  owes nothing of the list. It gives `same`, the fact that the list is
  `value` and then some `rest`, with the `Prophecy` of the rest. So a list
  is known value by value, each where the program has it. It runs, and it
  is no instruction (section 5): it stands beside the one instruction of an
  atomic invariant that is open (section 4.8), and resolves the prophecy
  with what that instruction read.
- The run sees the bytes of `value` and nothing else, so `resolve` asks
  that the bytes are all of it: `filled`, no empty cell in it (section
  3.1), and `valid`, its bytes `Valid` at its type, which fails where a
  field of `V` is erased or tracked (section 3.5). At an integer type both
  are decided, and a call writes neither.
- `prophecy.end` takes the `Prophecy`, whatever is left of its list, and
  gives nothing. A `Prophecy` left at the `}` of its scope is a leak
  (LUS4001), as any token is: it is ended, or given to a caller.
- A prophecy is resolved with a value that runs, or with an erased value
  that reads no prophecy. `resolve` is the first of the two, and the library
  has none of the second. An atomic extern whose signature takes
  `Prophecy(name, values)` and gives `Equal(values, .Prepend(v, rest))` with
  `Prophecy(name, rest)` resolves the next value to the `v` it reads.
- A `Prophecy` is used once and has no part: it is not split, and an access
  whose content holds one is not split by part (section 3.7, LUS4019). It is
  objective (section 3.8).

A function says in its type what it is going to find, before it runs:

```
first = ghost function (values: List(u64)) -> u64 {
    match values { .Nil { 0 } .Prepend(head, _) { head } }
};

(values = future) = prophecy.new(V = u64);
will: ghost u64 = first(future);                             // the value the load below gives, named here
...
(got, saw = here) = atomic.load(at, order = .Acquire, saw = start);
(rest = later, same = said) = prophecy.resolve(value = got);
                                                         // said: Equal(future, .Prepend(got, later)), so `will` is `got`
...
prophecy.end();
```

**`Trade`.** A `Trade(Give, Get, bound)` is a token of `trade.lus`: whoever
gives a `Give` gets a `Get`, once. It is a declared type, with two tracked
functions:

```
public external Trade: function (Give: tracked Type, Get: tracked Type, bound: Natural = 0) -> tracked Type;

public external make: tracked function (Give: tracked Type, Get: tracked Type, bound: Natural = 0,
                                   Kept: tracked Type, shallow: depth(Kept) < .Successor(bound),
                                   plain: NoMask(Kept), kept: Kept,
                                   step: tracked function (kept: Kept, give: Give) -> (get: Get))
    -> (trade: Trade(Give, Get, bound));

public external use: tracked function (Give: tracked Type, Get: tracked Type, bound: Natural,
                                  trade: Trade(Give, Get, bound), give: Give)
    -> (get: Get);
```

- `trade.make` takes a kept part, of some `tracked Type` whose depth is at
  most `bound`, and a tracked function from the kept part and a `Give` to a
  `Get`. It gives the `Trade`. `shallow`, `NaturalLess(depth(Kept), .Successor(bound))`,
  is how "at most `bound`" is written, and the checker decides it by
  looking at `Kept` (section 3.6). `plain`, `NoMask(Kept)`, says that the
  kept part mentions no `Mask` or `Opened`, decided the same way (section
  4.8). `bound` has the default 0: a call that leaves it out makes a
  `Trade(Give, Get)`. A call writes `Give`, `Get` and
  `Kept`, which nothing else fixes, and `step`, a lambda (section 2.5). The
  kept part is found: where `Kept` is a tuple type, the search builds it
  field by field (section 4.6).
- `trade.use` takes the `Trade` and a `Give`, and gives the `Get`. With one
  `Trade` in scope the call writes nothing: the `Trade` is found, it fixes
  `Give`, and the `Give` is found after it.
- `step` and `use` give a tuple, `(get: Get)`, and `make` gives `(trade:
  Trade(Give, Get, bound))`. The field `get` is found where the body of
  `step` ends (section 2.5).
- The kept part is no field: a `Trade` has no constructor, and its type does
  not name `Kept`. A field that is a type would put a `Trade` one level up
  (section 1.4), out of the content of an invariant (section 4.8).
- A `Trade` is used once, by `trade.use`. It has no part, so it is not split,
  and a content that holds one is not cut below 1 (sections 2.10 and 3.7).

The depth of a `Trade(Give, Get, bound)` (section 3.6) is what `Give` and
`Get` reach, and `bound`: `shallow` says that the kept part reaches no
`Mask` of a larger bound. So a `Trade` shows the depth of what it keeps in
its type, and the level of an invariant that holds one is above it. Where
`bound` is left out it is `0`: the kept part reaches no `Mask`.

`lend` of `array_list.lus` gives the access to one element, and the `Trade` that
takes it back for the access to the vector:

```
public lend = function (
    T: linear Type,
    A: ghost Allocator,
    instance: A.Instance,
    vector: Pointer(ArrayList(T = T, A = A, instance = instance)),
    held: ghost ArrayList(T = T, A = A, instance = instance),
    access: Access(vector, held),
    index: u64,
    in_bounds: index < length(held.items),
    plain: NoMask(T),
    objective: Objective(T),
) -> (
    element: Pointer(T),
    same: Equal(element, at_cell(held.buffer, index)),
    piece: Access(element, nth(held.items, index, in_bounds)),
    back: Trade(
        Access(element, nth(held.items, index, in_bounds)),
        Access(vector, held),
        depth(T),
    ),
) { ... };

(element) = array_list.lend(vector = numbers.pointer, index = 0);   // the access to `numbers` goes; `piece` and `back` are in scope
first = element.dereference;
trade.use();                                             // `back` and `piece` go, and the access to `numbers` is back
```

The kept part holds cells of `T`, so it reaches what `T` reaches, and the
bound of `back` is `depth(T)`. `make` owes that depth (section 3.6), and it is
decided in the body of `lend` for every `T`. So an element of any depth is
lent, and the `Trade` shows that depth in its type.
`plain` says that `T` mentions no `Mask`, which `make` owes of the kept
part too (section 4.8). A call writes nothing for it, and it is decided at
the `T` of the call. `objective` says that `T` holds no fact of a thread:
the `step` of the trade names `held`, and a lambda captures only what is
objective (section 2.5). It is decided at the `T` of the call too. `lend`
binds the laws `plain`, `objective` and `shallow` of `A` in its body: they
say of the token of the block what `make` owes of what it keeps (section
4.7).

What `back` keeps is the access to the `ArrayList`, cut: the cells of its three
fields and its shell, the block before the element and the block after it,
and the token of the block, `A.Owned(instance, buffer, 1)`. Its `step` mends the block from the two ranges
and the cell that comes back, and the `ArrayList` from its fields and its shell,
which gives `Access(vector, held)` (section 2.10).

**`AtomicUpdate`.** `AtomicUpdate` of `trade.lus` is such a package for a
specification that is atomic. Its holder looks at the state it speaks of any
number of times, and then confirms it, once. It is a definition of the
library, and no rule of the language: a `tracked type` over the state and a
`Trade`.

```
public AtomicUpdate = tracked type (State: tracked Type, Post: tracked Type, Result: tracked Type,
                                 bound: Natural = 0) {
    public Update(state: State, confirm: Trade(Post, Result, bound)),
};
```

- The holder looks at the state by taking the update apart and using
  `state`. It gives the state up by building the update again with it.
- It confirms once: the instruction that changes the state makes a `Post`
  of it, and `trade.use` gives the `Result` for it.
- Giving up is no step of the trade. A step that gives the update back
  would make a trade whose step makes a trade, and no recursion that ends
  writes it (section 2.8).

### 4.10 Atomics

An atomic cell is a cell of a `u64` that several threads read and write at
once, each with one instruction. `atomic.lus` declares the instructions,
each an instruction of the backend's table (section 5), and the tokens that
say what a thread may do with such a cell and what it knows of it.

**Orders.** An instruction takes a memory order:

```
public MemoryOrder = ghost type { public Relaxed, public Acquire, public Release, public AcquireRelease, public Sequential };
```

| Instruction | What runs | Its orders |
|---|---|---|
| `atomic.load(at, order)` | a load, which gives the value of some write | `.Relaxed`, `.Acquire`, `.Sequential` |
| `atomic.store(at, value, order)` | a store | `.Relaxed`, `.Release`, `.Sequential` |
| `atomic.compare_exchange(at, expected, desired, success, failure)` | a compare and exchange, with an order for each outcome; it gives the value that was there, and whether it is the one expected | `success`: any order; `failure`: `.Relaxed`, `.Acquire`, `.Sequential` |
| `atomic.read_modify_write(at, by, operation, order)` | an update in place, an add or a subtract by `operation`; it gives the value that was there | any order |
| `atomic.fence(order)` | a fence | `.Acquire`, `.Release`, `.Sequential` |

`order`, `success` and `failure` are keys, `order: constant MemoryOrder` (section
2.15): the order is closed at every call, and it chooses the instruction. An
order that its instruction does not admit is an error at the call
(LUS4026). Two
functions say what an order has in it:

```
public Reads = function (order: MemoryOrder) -> Bool {
    match order { .Relaxed { .No } .Release { .No } .Acquire { .Yes } .AcquireRelease { .Yes } .Sequential { .Yes } }
};
public Writes = function (order: MemoryOrder) -> Bool {
    match order { .Relaxed { .No } .Acquire { .No } .Release { .Yes } .AcquireRelease { .Yes } .Sequential { .Yes } }
};
```

`Reads(order)` says that a read at that order acquires, and `Writes(order)`
that a write at that order releases. `Bool` of the prelude is `.Yes` or
`.No`.

**Views.** A **view** is a set of writes. What a thread **has seen** is a
view, and it only grows. A token that is not objective (section 3.8) is true
of what its thread has seen: an access says what its cell holds for a thread
that has seen the writes to it. A view is data: the finite map from a
location to the time of the last write seen there, written as a list of
stamps, where a location no stamp names is at time 0 and the later of two
stamps of one location counts. `atomic.lus` defines the views and declares
what is said with them:

```
public Stamp = ghost type { Stamp(at: Natural, time: Natural) };
public View = ghost type { View(stamps: List(Stamp)) };
public time_at = function (v: View, at: Natural) -> Natural { .. };
public none: View = .View(.Nil);
public join = function (a: View, b: View) -> View { .View(append(a.stamps, b.stamps)) };
public ViewLessOrEqual = ghost type (a: View, b: View) {
    public ViewLessOrEqual(at_each: function (at: Natural) -> time_at(a, at) <= time_at(b, at)),
};

public external In: function (v: View) -> ghost Type;
public external Acquires: function (v: View, thread: ThreadId) -> ghost Type;
public external Releases: function (v: View, thread: ThreadId) -> ghost Type;
public external At: function (P: tracked Type, v: View) -> tracked Type;
public external Sees: function (v: View) -> tracked Type;
public Pending = function (P: tracked Type, thread: ThreadId) -> tracked Type {
    (v: View, will: Acquires(v, thread), kept: At(P, v))
};
public Released = function (P: tracked Type, thread: ThreadId) -> tracked Type {
    (v: View, did: Releases(v, thread), kept: At(P, v))
};
```

| | |
|---|---|
| `In(v)` | a fact of the thread that holds it: it has seen `v` |
| `ViewLessOrEqual(a, b)` | a fact: every write of `a` is in `b` |
| `At(P, v)` | a token: `P`, as a thread that has seen `v` holds it. It is objective, whatever `P` is |
| `Sees(v)` | a token: its thread has seen `v`. It is not objective |
| `Pending(P, thread)` | a tuple: `P` under the stamp of a view that the thread will have seen once it acquires |
| `Released(P, thread)` | a tuple: `P` under the stamp of a view that the thread has released |
| `Acquires(v, thread)` | a fact: the thread will have seen `v` once it acquires |
| `Releases(v, thread)` | a fact: the thread has released `v` |

The constructors of `Stamp` and `View` are not exported: a view comes from
`none`, `join`, a write, or a move of `atomic.lus`. `ViewLessOrEqual` is a type of its
own over the order at each location, so a call given one finds its two views
by unification. Its laws are proved, and so are the moves of `Pending` and
`Released`; the other moves are tracked functions, and facts:

```
public view_less_or_equal_is_reflexive = tracked function (a: View) -> (less_or_equal: ViewLessOrEqual(a, a)) { .. };
public natural_less_or_equal_is_transitive = tracked function (a: View, b: View, c: View, left: ViewLessOrEqual(a, b), right: ViewLessOrEqual(b, c))
    -> (less_or_equal: ViewLessOrEqual(a, c)) { .. };
public left_view_is_at_most_join = tracked function (a: View, b: View) -> (less_or_equal: ViewLessOrEqual(a, join(a, b))) { .. };
public right_view_is_at_most_join = tracked function (a: View, b: View) -> (less_or_equal: ViewLessOrEqual(b, join(a, b))) { .. };
public external in_none: tracked function () -> (saw: In(none));
public external in_mono: tracked function (a: View, b: View, less_or_equal: ViewLessOrEqual(a, b), saw: In(b)) -> (saw: In(a));
public external in_join: tracked function (a: View, b: View, left: In(a), right: In(b)) -> (saw: In(join(a, b)));
public external sees_introduction: tracked function (v: View, saw: In(v)) -> (sees: Sees(v));
public external sees_elimination: tracked function (v: View, sees: Sees(v)) -> (sees, saw: In(v));
public external sees_forget: tracked function (v: View, sees: Sees(v));

public external at_introduction: tracked function (P: tracked Type, held: P) -> (v: View, saw: In(v), kept: At(P, v));
public external at_elimination: tracked function (P: tracked Type, v: View, saw: In(v), kept: At(P, v)) -> (held: P);
public external at_mono: tracked function (P: tracked Type, a: View, b: View, less_or_equal: ViewLessOrEqual(a, b), kept: At(P, a))
    -> (kept: At(P, b));
public external at_pair: tracked function (P: tracked Type, Q: tracked Type, v: View, left: At(P, v), right: At(Q, v))
    -> (kept: At((left: P, right: Q), v));
public external at_unpair: tracked function (P: tracked Type, Q: tracked Type, v: View, kept: At((left: P, right: Q), v))
    -> (left: At(P, v), right: At(Q, v));
public external at_plain: tracked function (P: tracked Type, v: View, objective: Objective(P), held: P)
    -> (kept: At(P, v));
public external at_objective: tracked function (P: tracked Type, v: View, objective: Objective(P), kept: At(P, v))
    -> (held: P);
public external at_step: tracked function (P: tracked Type, Q: tracked Type, v: View, kept: At(P, v),
                                      step: tracked function (held: P) -> (got: Q))
    -> (kept: At(Q, v));

public external acquires_join: tracked function (a: View, b: View, thread: ThreadId,
                                            left: Acquires(a, thread), right: Acquires(b, thread))
    -> (will: Acquires(join(a, b), thread));
public external releases_join: tracked function (a: View, b: View, thread: ThreadId,
                                            left: Releases(a, thread), right: Releases(b, thread))
    -> (did: Releases(join(a, b), thread));

public pending_at = tracked function (P: tracked Type, v: View, thread: ThreadId,
                                   will: Acquires(v, thread), kept: At(P, v))
    -> (pending: Pending(P, thread)) { .. };
public pending_objective = tracked function (P: tracked Type, thread: ThreadId, objective: Objective(P),
                                          pending: Pending(P, thread))
    -> (held: P) { .. };
public pending_pair = tracked function (P: tracked Type, Q: tracked Type, thread: ThreadId,
                                     left: Pending(P, thread), right: Pending(Q, thread))
    -> (pending: Pending((left: P, right: Q), thread)) { .. };
public pending_unpair = tracked function (P: tracked Type, Q: tracked Type, thread: ThreadId,
                                       pending: Pending((left: P, right: Q), thread))
    -> (left: Pending(P, thread), right: Pending(Q, thread)) { .. };

public external acquires_none: tracked function (thread: ThreadId) -> (will: Acquires(none, thread));
public external released_none: tracked function (thread: ThreadId) -> (did: Releases(none, thread));
public external releases_in: tracked function (v: View, thread: ThreadId, bound: Bound,
                                          did: Releases(v, thread), mask: Mask(thread, bound))
    -> (saw: In(v), mask);
public released_at = tracked function (P: tracked Type, v: View, thread: ThreadId,
                                    did: Releases(v, thread), kept: At(P, v))
    -> (released: Released(P, thread)) { .. };
public released_view = tracked function (P: tracked Type, thread: ThreadId, bound: Bound,
                                      released: Released(P, thread), mask: Mask(thread, bound))
    -> (v: View, saw: In(v), did: Releases(v, thread), kept: At(P, v), mask) { .. };
public released_objective = tracked function (P: tracked Type, thread: ThreadId, objective: Objective(P),
                                          held: P)
    -> (released: Released(P, thread)) {
    (did = nothing) = released_none(thread = thread);
    (kept = stamped) = at_plain(P = P, v = none, objective = objective, held = held);
    released_at(P = P, v = none, thread = thread, did = nothing, kept = stamped)
};
public released_pair = tracked function (P: tracked Type, Q: tracked Type, thread: ThreadId,
                                      left: Released(P, thread), right: Released(Q, thread))
    -> (released: Released((left: P, right: Q), thread)) { .. };
public released_unpair = tracked function (P: tracked Type, Q: tracked Type, thread: ThreadId,
                                        released: Released((left: P, right: Q), thread))
    -> (left: Released(P, thread), right: Released(Q, thread)) { .. };
```

- `at_introduction` puts a token under a stamp, at a view that the thread has seen.
  `at_elimination` takes it out, for a thread that has seen the view. `at_mono`
  moves a stamp to a larger view.
- `at_plain` puts what is objective under any stamp, and `at_objective`
  takes it out of any: `objective` is decided by looking at `P` (section
  3.8).
- `at_step` runs a tracked function under a stamp. `step` is a lambda for a
  tracked function type, so it captures no token, and no lambda captures an
  `In` (section 2.5): what it needs is in `kept`. So `step` holds at every
  view, and at the view of the stamp, which its thread may not have seen.
  Nothing fixes `Q` but the call, which writes it.
- `Pending(P, thread)` is `P` under the stamp of a view that the thread
  will have seen once it acquires, and `Released(P, thread)` is `P` under
  the stamp of a view that the thread has released. Each is a tuple, of
  class `tracked`. A call that asks one finds it whole, or builds it field
  by field from a view, its fact and an `At` in scope, as it builds the
  content of an invariant (section 4.6). A `Pending` that a call gives back
  in a field with no name is in scope as its fields, so a call that leaves
  `P` to the search, `fence(order = .Acquire)`, finds no whole `Pending`
  there and `P` takes its default: the program names it, `(pending =
  waiting) = atomic.pending_at();`.
- `pending_at` and `released_at` build the tuple. `pending_objective` takes
  `P` out by `at_objective`. `pending_pair` and `released_pair` move both
  stamps to the join of the two views by `at_mono`, over `left_view_is_at_most_join` and
  `right_view_is_at_most_join`, pair them by `at_pair`, and join the facts of the thread
  by `acquires_join` and `releases_join`. `pending_unpair` and
  `released_unpair` are `at_unpair` under the one stamp.
- `acquires_join` and `releases_join` say that what a thread will have seen
  once it acquires, and what it has released, grow by joins.
- `releases_in` says that the thread has seen what it released. That `In`
  is of the thread that runs, so `releases_in` takes the `Mask` of its
  thread and gives it back (below). `released_view` takes a `Released`
  apart and gives its view with that `In`.
- `released_objective` is proved from the others: what is objective goes
  under the stamp of `none` by `at_plain`, and `released_none` says that
  every thread has released `none`.
- `acquires_none` says that every thread will have seen `none` once it
  acquires. With `pending_at` and `at_plain` it makes a `Pending` of `Unit`,
  which a `fence(.Sequential)` that acquires nothing takes.
- `In`, `ViewLessOrEqual`, `Acquires` and `Releases` are facts that no search reads
  (section 4.6): a call gives one by name, `saw = seen`.
- `Sees(v)` is `In(v)` held as a token, for a value that crosses to
  another task. `sees_introduction` makes it of an `In`, `sees_elimination` gives the `In`
  and keeps it, and `sees_forget` lets it go. A token of the library of
  class `tracked` is `Capturable` (section 3.8) and an `In` is not, so a
  record that holds a `Sees` may be the argument of a task, and one that
  holds an `In` may not. It is not objective: it crosses to another thread
  only under a stamp, as an `Access` does.

**Facts grow with the view.** Every fact of a thread holds at every view
above one it holds at: as the thread runs its views only grow, and what it
had stays had. `In(v)` says that `v` is below the thread's view, and
`Acquires(v, thread)` and `Releases(v, thread)` that `v` is below the view
it acquires to and the view it has released; each of the three views only
grows, so each fact is monotone. A fact of a thread the library adds has to
be monotone too, as a rule of its declaration. A lambda whose result is
objective may capture such facts for this reason (section 2.5). None of
them is a proposition: each is a `ghost Type`, so no proposition holds one
(rule 4 of 1.3).

**The thread that runs.** Every instruction, and `releases_in`, takes the
`Mask` of its thread at any bound, `mask: Mask(thread, bound)`, and gives it
back. A thread holds one `Mask` (section 4.8), so the `thread` in the types
of a call is the thread that runs it: a `Pending` or a `Released` of another
thread is not turned by this one. The `Mask` is found, as any token is.

**The fences.** A fence is one instruction:

```
public external fence: function (
    order: constant MemoryOrder,
    P: tracked Type = Unit, Q: tracked Type = Unit, thread: ThreadId, bound: Bound,
    pending: tracked match Reads(order) { .Yes { Pending(P, thread) } .No { Unit } },
    held: tracked match Writes(order) { .Yes { Q } .No { Unit } },
    mask: Mask(thread, bound),
) -> (got: tracked match Reads(order) { .Yes { P } .No { Unit } },
      released: tracked match Writes(order) { .Yes { Released(Q, thread) } .No { Unit } },
      mask);
```

`fence(.Acquire)` makes what is pending the thread's: it takes one
`Pending`, and several are paired first. `fence(.Release)` releases what the
thread holds: a write with no `.Release` after it publishes it.
`fence(.Sequential)` does both.

The type of each of the four is a `match` whose branches differ, of a class
that is not known until the order is, so each writes `tracked`. The order is
a key, so at a call each is one branch. Where that branch is `Unit` the
binder holds a fact and nothing is counted: the call leaves it out, and the
field of the result is not given (sections 1.2 and 2.3). So `fence(order =
.Acquire, pending = waiting)` takes a `Pending(P, thread)` and gives `got:
P`, and nothing else. Nothing of that call fixes `Q`, which takes its
default, `Unit`, as `P` does at `.Release`.

**An atomic cell.** An atomic cell is made from the whole access to a cell
of a `u64`, and gives it back:

```
public Phase = ghost type { public Open, public Held, public Final };

public Write = ghost type { Write(stamp: Stamp, seen: View) };
public view = function (w: Write) -> View { w.seen };

public external Cell: function (at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase,
                           value: u64, w: Write) -> tracked Type;
public external Seen: function (at: Pointer(u64), id: Name, part: Part) -> tracked Type;
public external Turn: function (at: Pointer(u64), id: Name, w: Write) -> tracked Type;
public external Wrote: function (id: Name, w: Write, value: u64) -> ghost Type;

public TurnOf = function (at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase,
                       value: u64, w: Write) -> tracked Type {
    match rule(value) { .Held { Turn(at, id, w) } .Open { Unit } .Final { Unit } }
};

public external share: tracked function (
    at: Pointer(u64), value: ghost u64, rule: function (value: u64) -> Phase, P: tracked Type,
    access: Access(at, value), publish: P,
) -> (id: Name, w: Write, cell: Cell(at, id, rule, value, w), seen: Seen(at, id, 1),
      saw: In(view(w)), publishing_appends_message_to_chain: At(P, view(w)), wrote: Wrote(id, w, value),
      turn: TurnOf(at, id, rule, value, w));

public external unshare: tracked function (
    at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase, value: ghost u64, w: Write,
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, 1),
) -> (access: Access(at, value));

public external split_seen: tracked function (at: Pointer(u64), id: Name, p: Part, q: Part,
                                         seen: Seen(at, id, part_sum(p, q)))
    -> (left: Seen(at, id, p), right: Seen(at, id, q));
public external join_seen: tracked function (at: Pointer(u64), id: Name, p: Part, q: Part,
                                        left: Seen(at, id, p), right: Seen(at, id, q))
    -> (seen: Seen(at, id, part_sum(p, q)));

public external whole_seen: tracked function (
    at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase, value: ghost u64, w: Write,
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, 1),
) -> (cell, seen, saw: In(view(w)));

public external wrote_last: tracked function (
    at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase, value: ghost u64, w: Write,
    r: Write, got: ghost u64, cell: Cell(at, id, rule, value, w), wrote: Wrote(id, r, got),
) -> (cell, fact: function (final: Equal(rule(got), .Final)) -> (same: Equal(r, w), value: Equal(got, value)));

public external turn_last: tracked function (
    at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase, value: ghost u64, w: Write, r: Write,
    cell: Cell(at, id, rule, value, w), turn: Turn(at, id, r),
) -> (cell, turn, same: Equal(r, w), held: Equal(rule(value), .Held));
```

- `Cell(at, id, rule, value, w)` is a token: the cell at `at` is atomic, and
  its last write, `w`, wrote `value`. `value` is the **state** of the cell.
  `id` is the name of the cell, a `Name` (section 4.9). A `Cell` is
  objective, so it is what the content of an invariant holds of a cell that
  threads share. `view(w)` is the view of a write: what its thread had seen
  when it wrote, as far as its order says.
- `Seen(at, id, part)` is a token with a part: the thread has seen the cell,
  and every access that was made through this part. Every instruction takes
  a part of it and gives it back. It is split and joined by part, as an
  access is (section 4.6). It is not objective.
- `Turn(at, id, w)` is a token: `w` is the last write, its thread has seen
  it, and nobody else writes next. It is held once, and it is not objective.
- `Wrote(id, w, value)` is a fact: the write `w` of the cell `id` wrote
  `value`. It is objective.
- `share` takes the whole access to the cell and makes it atomic. From there
  the cell is read and written by the instructions below only: no access to
  it is left, so it is neither read nor written through one, nor freed. It
  gives a new name, the `Cell`, the whole `Seen`, and `publish` under the
  view of the first write. `turn` is the `Turn` where the rule says so. A
  call writes `rule` and `P`.
- `TurnOf` is what a write of `value` leaves to its thread: the `Turn` where
  the value is `.Held`, and nothing otherwise. It declares the sort `tracked
  Type`, which each branch of its `match` is checked against, and a call of
  it that does not reduce counts as `tracked` (rule 2 of 1.3). Where the
  rule is a definition, it reduces at a value whose phase is known. Under a
  rule that is a variable `rule(value)` does not reduce, and what `TurnOf`
  is comes from a fact: with `Equal(rule(value), .Open)` in scope it is `Unit`
  (section 3.4).
- `unshare` takes the `Cell` and the whole `Seen`, and gives the access
  back, with the state in it. The whole `Seen` says that its thread has seen
  every access to the cell: `whole_seen` gives that it has seen the last
  write.

**The rule of a cell.** `rule` gives each value a **phase**, which says who
writes next:

| Phase | Who writes next |
|---|---|
| `.Open` | any thread, by a compare and exchange that expects this value, and by an add or by a subtract where no value of the rule is `.Held` |
| `.Held` | the holder of the `Turn`, by a store. A write that leaves a `.Held` value gives the `Turn` to its thread: `TurnOf` |
| `.Final` | nobody |

Under its rule a cell has one state, the value of its last write:

- A compare and exchange that succeeds read the last write: the value of the
  cell was the one expected, and the new write is the last.
- A store asks the `Turn`, and its write is the last. A store by a thread
  that holds no `Turn` is refused: there is no such token (LUS4018).
- An add or a subtract names no value that it expects. It is of a rule with
  no `.Held` value: there it read the last write, the value that it gives is
  the state, and the new write is the last. Under a rule with a `.Held`
  value it is refused: a store need not sit right after the write before
  it, so an add reads a write that is not the last, and writes right after
  it.
- A load reads some write that its thread has not seen past, and it need not
  be the last. It gives `Wrote(id, r, got)`, and not the state. Where `got`
  is `.Final`, `r` is the last write: `wrote_last`.
- `turn_last` says that a `Turn` is of the last write, whose value is
  `.Held`.

**The instructions.** Each takes the `Cell`, a part of the `Seen` and a view
that the thread has seen, `saw: In(before)`. It gives `now`, the view of the
thread after it, which is above `before`, with `saw: In(now)` and the part
of the `Seen` at `now`: `at_elimination` makes it the thread's again. Each takes
the `Mask` of its thread and gives it back (above).

Three formers say what an instruction gives by its order. The order is
closed at every call, so each is one of its two branches there:

```
public Did = function (order: MemoryOrder, released: View, thread: ThreadId) -> ghost Type {
    match Writes(order) { .No { Releases(released, thread) } .Yes { Unit } }
};

public Carries = function (order: MemoryOrder, released: View, now: View, wrote: View) -> ghost Type {
    match Writes(order) { .No { ViewLessOrEqual(released, wrote) } .Yes { ViewLessOrEqual(now, wrote) } }
};

public Acquired = function (order: MemoryOrder, seen: View, now: View, thread: ThreadId) -> ghost Type {
    match Reads(order) { .No { Acquires(seen, thread) } .Yes { ViewLessOrEqual(seen, now) } }
};
```

- `Did` is what a write with no `.Release` owes: what its thread released,
  at its last `fence(.Release)` or at `released_none`. A write with
  `.Release` owes nothing.
- `Carries` is what the view of a write, `wrote`, carries: what its thread
  has seen, `now`, with `.Release`, and what the thread released without.
- `Acquired` is what a read of a write whose view is `seen` leaves its
  thread: with `.Acquire` the thread has seen that view, and with no
  `.Acquire` it will have, once it acquires.

Each declares the sort `ghost Type`: every branch is a fact or `Unit`. So a call
of one that does not reduce is of class `ghost`, and a binder of that type writes
no mark (rule 2 of 1.3).

```
public external load: function (
    at: Pointer(u64), order: constant MemoryOrder,
    id: Name, rule: function (value: u64) -> Phase, value: ghost u64, w: Write,
    part: Part, thread: ThreadId, bound: Bound, before: View,
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, part), saw: In(before),
    mask: Mask(thread, bound),
) -> (got: u64, r: Write, now: View,
      cell, seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLessOrEqual(before, now),
      wrote: Wrote(id, r, got),
      read: Acquired(order, view(r), now, thread),
      mask);

public external store: function (
    at: Pointer(u64), value: u64, order: constant MemoryOrder,
    id: Name, rule: function (value: u64) -> Phase, old: ghost u64, w: Write,
    part: Part, thread: ThreadId, bound: Bound, before: View, released: View,
    cell: Cell(at, id, rule, old, w), seen: Seen(at, id, part), turn: Turn(at, id, w), saw: In(before),
    did: Did(order, released, thread),
    mask: Mask(thread, bound),
) -> (next: Write, now: View,
      cell: Cell(at, id, rule, value, next), seen: At(Seen(at, id, part), now), saw: In(now),
      turn: At(TurnOf(at, id, rule, value, next), now),
      wrote: Wrote(id, next, value), after: ViewLessOrEqual(before, now), behind: ViewLessOrEqual(view(next), now),
      carries: Carries(order, released, now, view(next)),
      mask);

public Exchanged = function (
    at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase, value: u64, w: Write,
    expected: u64 = _, desired: u64, success: MemoryOrder, failure: MemoryOrder,
    thread: ThreadId, released: View, now: View,
    found: u64 = _, ok: Decision(Equal(found, expected)),
) -> Type {
    match ok {
        .Yes {
            (same: Equal(value, expected), next: Write,
             cell: Cell(at, id, rule, desired, next),
             above: ViewLessOrEqual(view(w), view(next)), wrote: Wrote(id, next, desired),
             turn: At(TurnOf(at, id, rule, desired, next), now),
             carries: Carries(success, released, now, view(next)),
             read: Acquired(success, view(next), now, thread))
        }
        .No {
            (r: Write, cell: Cell(at, id, rule, value, w), wrote: Wrote(id, r, found),
             read: Acquired(failure, view(r), now, thread))
        }
    }
};

public external compare_exchange: function (
    at: Pointer(u64), expected: u64, desired: u64, success: constant MemoryOrder, failure: constant MemoryOrder,
    id: Name, rule: function (value: u64) -> Phase, value: ghost u64, w: Write,
    part: Part, thread: ThreadId, bound: Bound, before: View, released: View,
    open: Equal(rule(expected), .Open),
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, part), saw: In(before),
    did: Did(success, released, thread),
    mask: Mask(thread, bound),
) -> (found: u64, ok: Decision(Equal(found, expected)), now: View,
      seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLessOrEqual(before, now),
      outcome: tracked Exchanged(at, id, rule, value, w, desired, success, failure,
                                 thread, released, now, ok),
      mask);

public ReadModifyWrite = ghost type { public Sum, public Difference, public Or, public And };
public read_modify_write_value = function (operation: ReadModifyWrite, value: Natural, by: Natural) -> Natural {
    match operation {
        .Sum { value + by }
        .Difference { truncated_difference(value, by) }
        .Or { bitwise(.Or, 64, value, by) }
        .And { bitwise(.And, 64, value, by) }
    }
};
public ReadModifyWriteFits = function (operation: ReadModifyWrite, value: Natural, by: Natural) -> ghost Type {
    match operation { .Sum { value + by < power_of_two(64) } .Difference { by <= value } .Or { Unit } .And { Unit } }
};
public external read_modify_write: function (
    at: Pointer(u64), by: u64, operation: constant ReadModifyWrite, order: constant MemoryOrder,
    id: Name, rule: function (value: u64) -> Phase, value: ghost u64, w: Write,
    part: Part, thread: ThreadId, bound: Bound, before: View, released: View,
    open: Equal(rule(value), .Open),
    count_rule_is_never_held: function (any: u64) -> Not(Equal(rule(any), .Held)),
    fits: ReadModifyWriteFits(operation, value, by),
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, part), saw: In(before),
    did: Did(order, released, thread),
    mask: Mask(thread, bound),
) -> (old: u64, same: Equal(old, value), new: ghost u64,
      updated: new == read_modify_write_value(operation, value, by),
      next: Write, now: View,
      cell: Cell(at, id, rule, new, next),
      seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLessOrEqual(before, now),
      above: ViewLessOrEqual(view(w), view(next)), wrote: Wrote(id, next, new),
      turn: At(TurnOf(at, id, rule, new, next), now),
      carries: Carries(order, released, now, view(next)),
      read: Acquired(order, view(next), now, thread),
      mask);
```

- `load` gives the value of some write `r`. With `.Acquire` the thread has
  seen `view(r)`. With `.Relaxed` it will have, once it acquires.
- `store` is by the holder of the `Turn`. The new write, `next`, is the
  last. With `.Release` its view is above `now`. With `.Relaxed` it is above
  what the thread released, and `did` says what that is.
- `compare_exchange` is from an `.Open` value: `open`. It gives `found`, the
  value that was there, and `ok`, whether it is the one expected. Where it
  is, the state of the cell was `expected`, the cell holds `desired`, and
  the new write is the last. Where it is not, nothing is written, and
  `found` is the value of some write `r`: `wrote: Wrote(id, r, found)`.
  `outcome` is a token of the type `Exchanged`, a `match` on `ok`, of a
  class that is not known until `ok` is: the binder writes `tracked`. A
  `match` on `ok` that runs stands after the invariant is closed (section
  4.8), so a tracked function takes the two cases before, and names
  `Exchanged` in its signature. `found` and `expected` are `= _` in
  `Exchanged`: the type of `ok` fixes them (section 2.3).
- `read_modify_write` is an update in place: an add at `operation = .Sum`, a subtract at
  `operation = .Difference`, a bitwise or at `.Or` and a bitwise and at `.And`. `operation` is a key, as the order is (section 2.15): it is closed
  at every call, and it chooses the instruction. `read_modify_write` is on a cell whose
  state is `.Open`, `open`, and whose rule has no `.Held` value,
  `count_rule_is_never_held`. It gives the value that was there, which is the state, and
  what a compare and exchange that succeeds gives. The cell then holds
  `read_modify_write_value(operation, natural(value), natural(by))`, the sum, the difference, the or or the and:
  `updated`. It owes `fits`, a `ReadModifyWriteFits(operation, natural(value), natural(by))`: at
  `.Sum` that the sum fits, as `+` does (section 2.12), and at `.Difference` that
  the state is at least `by`, as `-` does; an or and an and always fit. `read_modify_write_value` and `ReadModifyWriteFits` are
  each a `match` on `operation`, so at a call each is its branch.
- `count_rule_is_never_held` is a fact of the rule, and it is erased. The checker does not
  refute an equation between phases (section 3.2), so a call gives it by
  name: a lemma of the module of the rule, proved by a `match` on what the
  rule decides, with no case where the phase is not `.Held`. `count_rule_is_never_held` of
  `arc.lus` is one. A rule with a `.Held` value has no such lemma, so an add
  on the flag of a mutex is refused: LUS3002 at a call that leaves
  `count_rule_is_never_held` out.
- The view of the write of a compare and exchange, of an add and of a
  subtract is above the view of the write that it read, at every order:
  `above`. A store does not read, and gives no such fact.
- Where the order of a write has `.Release`, `did` is a `Unit`, which the
  checker builds: the call leaves it out (section 2.3). Nothing fixes
  `released` then, and the call writes any view for it.

**What an order moves.** A write publishes what stands under its view: a
token `At(P, view(next))` is `P` for a thread that has seen the write. What
a thread puts there, and what a reader takes out, is what the orders say:

- **A write with `.Release`** carries what its thread has seen: `carries` is
  `ViewLessOrEqual(now, view(next))`. So the thread publishes a token as it holds it:
  `at_introduction` puts it under a view that the thread has seen, and `at_mono`
  moves it to the view of the write. The part of the `Seen` that the
  instruction gives back at `now` goes the same way.
- **A write with no `.Release`** carries what its thread released at its
  last `fence(.Release)`: `carries` is `ViewLessOrEqual(released, view(next))`, with
  `did: Releases(released, thread)`. So it publishes what a fence released,
  a `Released(P, thread)`, and nothing that the thread got after it. The
  part of the `Seen` comes back to the thread.
- **A read with `.Acquire`** leaves its thread having seen the view of the
  write that it read: `read` is `ViewLessOrEqual(view(r), now)`. `in_mono` gives
  `In(view(r))`, and `at_elimination` takes out what that write published.
- **A read with no `.Acquire`** gives `Acquires(view(r), thread)`.
  `pending_at` makes what the write published a `Pending(P, thread)`, and
  `fence(.Acquire)` makes it `P`.
- **What is objective needs no order.** `at_plain` and `at_objective` put
  it under any stamp and take it out of any. `released_objective` releases
  it with no fence, and `pending_objective` takes it with no fence. So
  `.Relaxed` moves what is objective, and nothing else: a fact that is
  objective, a token of ghost state, a `Stake`, an `Allocation`. It does not move
  what depends on what a thread has seen: an `Access`, a `Frozen`, an `In`,
  a `Seen`, a `Turn`.
- **A compare and exchange, an add and a subtract move what the old state
  guarded.** Their write carries the view of the write that they read, so
  `at_mono` moves what stood under the old write to the new one, though the
  thread may not have seen the old write. A store carries no such view: what
  the old value guarded stays under its old stamp, and the thread that
  stores takes it out with the `In` that it got with its `Turn`.

So a token that is not objective goes from one thread to another in two
ways: through `spawn` and `join` (section 4.2), or published by a write with
`.Release` and taken by a read with `.Acquire`.

**A cell in an invariant.** A cell that threads share is in the content of
an `.Atomic` invariant (section 4.8), with what its state guards. The
content has this shape, with `R` what each state guards:

```
(value: ghost u64, w: Write, cell: Cell(at, id, rule, value, w), held: At(R(value), view(w)))
```

It is objective: a `Cell` is, and an `At` is whatever `R` is. What a state
guards is under the view of its write, `At(R(value), view(w))`, and not
`R(value)`: a read with `.Acquire` gives the `In` that takes it out.

`R(value)` is a content chosen by the state. It is a `tracked type` with a
constructor for each case, and in each the fact that says which case it is,
as `Guarded` of `mutex.lus`, over the rule of its flag:

```
public Guarded = tracked type (P: tracked Type, book: Name, tickets: Natural, state: u64) {
    Free(inner: P, zero: state == 0),
    Taken(ticket: Tickets(book, tickets, 1), busy: Equal(rule(state), .Held)),
};
```

Held `tracked` it has no tag, and a tracked function takes it apart (rule 5
of 1.3): the fact of the other case is refuted by what the thread knows of
the state, and one constructor is left. `unlock` of `mutex.lus` takes the
ticket from a `Guarded(P, book, tickets, state)` and `Equal(rule(state),
.Held)` this way. A content chosen
by the state is not written as a `match` on a call, `match rule(state) {
.Open { P } .Held { Unit } }`. In a branch of `match rule(state)` the types
in scope keep `rule(state)` (section 2.6), so the type of the token that is
held does not reduce there, and nothing takes the `P` out of it.

What refutes a case may be ghost state, too. The tickets of a mutex of
`mutex.lus` are a `Law` of one counter (section 4.9), `issued(tickets)`,
whose invariant keeps a state at or below `tickets` and which has no step.
`Tickets(book, tickets, count)` is a `Token` of `count` of them:

- `make` takes `tickets`, with `NaturalLess(0, tickets)`, and gives the name `book`
  with all the tickets.
- `lock` takes one ticket, found as a token is, and puts it in `.Taken`
  where it takes the mutex. `unlock` takes it out and gives it back. So a
  thread that locks holds a ticket. `lock` waits on the thread that holds
  the mutex, so it asks the `Blocking` of its own (section 4.2).
- `cancel` takes all the tickets. Where the state is `.Taken`, the ticket of
  the content joins them to `tickets + 1`, which `valid` shows admits no
  state: that case is empty. So the holder of every ticket knows that no
  thread holds the mutex, and `cancel` gives the access to the flag with
  `Equal(state, 0)` and the `P`, and nothing runs.

An instruction stands where the invariant is open. A write goes from `R(old)`
to `R(new)` by a tracked function, which `at_step` runs under the view of
the new write. Each thread that uses the cell holds a part of the `Stake` of
the invariant and a part of the `Seen` of the cell. `cancel` gives the
content back, stamped: the thread takes it out with the whole `Seen`, which
has seen the last write, and `unshare` gives the access.

| Use | The rule |
|---|---|
| every write is a compare and exchange that succeeds, an add or a subtract: a counter | every value is `.Open` |
| the same, and nobody writes after the write of one value: the count of `arc.lus`, which ends at 0 | that value is `.Final`, every other value is `.Open` |
| one writer at a time, which stores: the flag that a thread sets when it ends | every value is `.Held`, or `.Final` at the end |
| a compare and exchange takes the turn, and a store gives it back: the flag of `mutex.lus` | the free value is `.Open`, the others are `.Held` |

An add and a subtract are of the first two rules only: the last two have a
`.Held` value.

The count of `arc.lus` is `.Final` at 0 and `.Open` elsewhere. The subtract
of `drop` gives `Wrote(id, next, new)`, and where `new` is 0 `wrote_last`
says that this write is the last and that the state is 0: the handle that
left the count at 0 knows that no other is left. `clone` adds one by a
compare and exchange at `.Relaxed` in a loop, with a checked add, from the
value a load at `.Relaxed` read, and gives `.None` where the count is full.
A value that a thread holding a handle reads is above zero: where it is 0,
`wrote_last` makes its write the last and its value the state, which the
handle keeps above zero. Nothing bounds the number of handles, so nothing
proves `fits` of an `read_modify_write` at `.Sum`.

```lus
atomic = std.atomic;
invariant = std.invariant;
(Name) = std.logical;
(Pointer, Part) = std.memory;
(ThreadId, Invariant, Stake, Bound, Below, Mask) = std.invariant;

any = function (value: u64) -> atomic.Phase { .Open };

Counter = function (at: Pointer(u64), id: Name) -> tracked Type {
    (value: ghost u64, w: atomic.Write, cell: atomic.Cell(at, id, any, value, w))
};

peek = function (at: Pointer(u64), id: Name, name: Name, level: Natural, thread: ThreadId, bound: Bound, part: Part,
                 shared: Invariant(name, Counter(at, id), .Atomic, level),
                 stake: Stake(name, part), seen: atomic.Seen(at, id, part),
                 mask: Mask(thread, bound), above: Below(level, bound))
    -> (got: u64, stake, seen, mask) {
    (saw = start) = atomic.in_none();      // In(none)
    invariant.open(handle = shared, above = above);   // the content, the `Opened` and `Mask(thread, .At(level))` are in scope
    (got, saw = here) = atomic.load(at, order = .Relaxed, saw = start);
                                           // the one atomic instruction: the `Cell`, the `Seen` and the `Mask` are found
    invariant.close(handle = shared);      // the content is found: the `Cell`, as the load gave it back
    atomic.at_elimination(saw = here);            // the part of the `Seen` is the thread's again
    (got)
};
```

`got` is the value of some write of the counter, and not its state.

**Sequential consistency.** On an instruction that takes an order,
`.Sequential` gives what `.Acquire` gives of a read and what `.Release`
gives of a write, and nothing more: the cell is a `Cell`, and what makes its
last write its state is its rule.

**A sequential cell.** A sequential cell is an atomic cell whose every
access is at `.Sequential`. An access at `.Sequential` of such a cell reads
its last write, and puts its write after it. So the cell has one state with
no rule: the value that its last write wrote.

```
public external SequentialCell: function (at: Pointer(u64), id: Name, value: u64) -> tracked Type;

public external sequential_share: tracked function (at: Pointer(u64), value: ghost u64, access: Access(at, value))
    -> (id: Name, cell: SequentialCell(at, id, value), seen: Seen(at, id, 1));

public external sequential_unshare: tracked function (at: Pointer(u64), id: Name, value: ghost u64,
                                          cell: SequentialCell(at, id, value), seen: Seen(at, id, 1))
    -> (access: Access(at, value));
```

- `SequentialCell(at, id, value)` is a token: the cell at `at` is atomic, every
  access to it is at `.Sequential`, and it holds `value`, its state. `id` is
  the name of the cell. It is held once and has no part, so an access to a
  cell that holds one is not split (section 3.7). It reaches no `Mask`
  (section 3.6).
- A `SequentialCell` is objective (section 3.8): it says what the last write wrote,
  and not what a thread has seen. So it is what the content of an invariant
  holds of a sequential cell that threads share.
- `sequential_share` takes the whole access to a cell of a `u64` and makes it a
  sequential cell. It gives a new name, the `SequentialCell` and the whole `Seen`
  of that cell. `sequential_unshare` takes the `SequentialCell` and the whole `Seen`, and
  gives the access back, with the state in it. A `SequentialCell` left at the `}`
  of its scope is a leak, as any token is (LUS4001).
- The `Seen` is the `Seen` of an atomic cell, over the name of the
  sequential cell. It is split and joined by part, and each thread that
  uses the cell holds a part of it.
- No `Cell`, no `Turn`, no `Write` and no `Wrote` is of a sequential cell,
  and a `SequentialCell` is not made from a `Cell` nor a `Cell` from a `SequentialCell`.
  The instructions that take an order take a `Cell`. So no instruction at
  another order is written on a sequential cell: there is no such call to
  check.

The instructions over a sequential cell take no order. Each is the one
instruction of the target at `seq_cst` (section 5):

```
public external sequential_load: function (
    at: Pointer(u64),
    id: Name, value: ghost u64, part: Part, thread: ThreadId, bound: Bound, before: View,
    cell: SequentialCell(at, id, value), seen: Seen(at, id, part), saw: In(before),
    mask: Mask(thread, bound),
) -> (got: u64, same: Equal(got, value), now: View,
      cell, seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLessOrEqual(before, now),
      mask);

public external sequential_store: function (
    at: Pointer(u64), value: u64,
    id: Name, old: ghost u64, part: Part, thread: ThreadId, bound: Bound, before: View,
    cell: SequentialCell(at, id, old), seen: Seen(at, id, part), saw: In(before),
    mask: Mask(thread, bound),
) -> (now: View,
      cell: SequentialCell(at, id, value), seen: At(Seen(at, id, part), now), saw: In(now),
      after: ViewLessOrEqual(before, now),
      mask);

public swapped = function (value: u64, expected: ghost u64, desired: u64, found: ghost u64,
                        ok: Decision(Equal(found, expected))) -> u64 {
    match ok { .Yes { desired } .No { value } }
};

public external sequential_compare_exchange: function (
    at: Pointer(u64), expected: u64, desired: u64,
    id: Name, value: ghost u64, part: Part, thread: ThreadId, bound: Bound, before: View,
    cell: SequentialCell(at, id, value), seen: Seen(at, id, part), saw: In(before),
    mask: Mask(thread, bound),
) -> (found: u64, ok: Decision(Equal(found, expected)), same: Equal(found, value), now: View,
      cell: SequentialCell(at, id, swapped(value, desired, ok)),
      seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLessOrEqual(before, now),
      mask);

public external sequential_read_modify_write: function (
    at: Pointer(u64), by: u64, operation: constant ReadModifyWrite,
    id: Name, value: ghost u64, part: Part, thread: ThreadId, bound: Bound, before: View,
    fits: ReadModifyWriteFits(operation, value, by),
    cell: SequentialCell(at, id, value), seen: Seen(at, id, part), saw: In(before),
    mask: Mask(thread, bound),
) -> (old: u64, same: Equal(old, value), new: ghost u64,
      updated: new == read_modify_write_value(operation, value, by),
      now: View,
      cell: SequentialCell(at, id, new), seen: At(Seen(at, id, part), now), saw: In(now),
      after: ViewLessOrEqual(before, now),
      mask);
```

- Each takes the `SequentialCell`, a part of the `Seen`, a view that the thread has
  seen and the `Mask` of its thread, as an instruction over a `Cell` does,
  and gives `now`, `saw` and the part of the `Seen` at `now` as it does
  (above).
- `sequential_load` gives the state: `same` says that the value it read is the
  value of the `SequentialCell`.
- `sequential_store` is by any thread, and asks no `Turn`: its write is put after
  the last write, so it is the last, and the cell holds `value`.
- `sequential_compare_exchange` gives `found`, which is the state, and `ok`,
  whether it is the one expected. The cell then holds `swapped(value,
  desired, ok)`: `desired` where `ok` is `.Yes`, and the state it had where
  it is `.No`. `swapped` is a function on values, so the content of an
  invariant is closed with that state before any `match` on `ok`, and the
  `match` that runs stands after the `close` (section 4.8). `found` and
  `expected` are implicit in `swapped`: the type of `ok` fixes them (section
  2.3). It asks no `open`: there is no rule.
- `sequential_read_modify_write` is the update in place of a sequential cell, an add or a
  subtract by its key `operation`. It gives the value that was there, which is the
  state, and the cell holds `read_modify_write_value(operation, natural(value), natural(by))`. It owes
  `fits`, a `ReadModifyWriteFits(operation, natural(value), natural(by))`, as `read_modify_write` does. It asks
  nothing of a rule. On a `Cell` an add reads the last write and writes
  after it only where no thread holds the `Turn`; on a sequential cell
  every access does, and there is no `Turn`.
- An instruction over a sequential cell moves no token between threads. It
  gives no view of a write, no `Acquires` and no `Releases`: a `SequentialCell`
  publishes nothing. What its state guards in the content of an invariant
  is objective, as a token of ghost state is, or stands under a stamp that
  the thread takes out with an `In` it got elsewhere. A cell whose writes
  publish a token that is not objective is a `Cell`, at `.Sequential` or at
  another order.

A sequential cell that threads share is in the content of an invariant, of
kind `.Sequential(cells)` or `.Atomic` (section 4.8):

```lus
atomic = std.atomic;
invariant = std.invariant;
(Name) = std.logical;
(Pointer, Part) = std.memory;
(ThreadId, Invariant, Stake, Bound, Below, Mask) = std.invariant;

Counter = function (at: Pointer(u64), id: Name) -> tracked Type {
    (value: ghost u64, cell: atomic.SequentialCell(at, id, value))
};

peek = function (at: Pointer(u64), id: Name, name: Name, thread: ThreadId, bound: Bound, part: Part,
                 shared: Invariant(name, Counter(at, id), .Sequential(.Prepend(at, .Nil)), 1),
                 stake: Stake(name, part), seen: atomic.Seen(at, id, part),
                 mask: Mask(thread, bound), above: Below(1, bound))
    -> (got: u64, stake, seen, mask) {
    (saw = start) = atomic.in_none();
    invariant.open(handle = shared, above = above);
    (got, saw = here) = atomic.sequential_load(at, saw = start);   // the one instruction, at an address of `cells`
    invariant.close(handle = shared);
    atomic.at_elimination(saw = here);
    (got)
};
```

`got` is the state of the counter where the load ran. With the whole `Stake`
and the whole `Seen` a thread cancels the invariant and holds the `SequentialCell`:
no other thread writes, and what it loads then is what the cell holds until
it writes.

**A rising cell.** A rising cell is an atomic cell with one writer, whose
every write is a store at `.Release` of a value above the last. A load of
it may read a write that is not the last, as a load of a `Cell` does; what
a rising cell adds is that its writes are in the order of their values, and
their views too. So a reader that read the value `got` has seen the view of
every write of a value up to `got`, and takes out what each of them
published.

```
public external RiseCell: function (at: Pointer(u64), id: Name, value: u64, w: Write) -> tracked Type;

public external rise_share: tracked function (
    at: Pointer(u64), value: ghost u64, P: tracked Type, access: Access(at, value), publish: P,
) -> (id: Name, w: Write, cell: RiseCell(at, id, value, w), seen: Seen(at, id, 1),
      saw: In(view(w)), publishing_appends_message_to_chain: At(P, view(w)), wrote: Wrote(id, w, value), turn: Turn(at, id, w));

public external rise_unshare: tracked function (at: Pointer(u64), id: Name, value: ghost u64, w: Write,
                                           cell: RiseCell(at, id, value, w), seen: Seen(at, id, 1),
                                           turn: Turn(at, id, w))
    -> (access: Access(at, value));

public external rise_whole_seen: tracked function (at: Pointer(u64), id: Name, value: ghost u64, w: Write,
                                              cell: RiseCell(at, id, value, w), seen: Seen(at, id, 1))
    -> (cell, seen, saw: In(view(w)));

public external rise_turn_last: tracked function (
    at: Pointer(u64), id: Name, value: ghost u64, w: Write, r: Write, mine: ghost u64,
    cell: RiseCell(at, id, value, w), turn: Turn(at, id, r), wrote: Wrote(id, r, mine),
) -> (cell, turn, same: Equal(r, w), value: Equal(mine, value));

public external rise_below: tracked function (
    at: Pointer(u64), id: Name, value: ghost u64, w: Write, r: Write, got: ghost u64,
    cell: RiseCell(at, id, value, w), wrote: Wrote(id, r, got),
) -> (cell, below: natural(got) <= natural(value));

public external risen: tracked function (
    at: Pointer(u64), id: Name, value: ghost u64, w: Write, r1: Write, v1: ghost u64, r2: Write, v2: ghost u64,
    cell: RiseCell(at, id, value, w), first: Wrote(id, r1, v1), second: Wrote(id, r2, v2),
    less_or_equal: natural(v1) <= natural(v2),
) -> (cell, less_or_equal: ViewLessOrEqual(view(r1), view(r2)));

public external rise_load: function (
    at: Pointer(u64), order: constant MemoryOrder,
    id: Name, value: ghost u64, w: Write, part: Part, thread: ThreadId, bound: Bound, before: View,
    cell: RiseCell(at, id, value, w), seen: Seen(at, id, part), saw: In(before),
    mask: Mask(thread, bound),
) -> (got: u64, r: Write, now: View,
      cell, seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLessOrEqual(before, now),
      wrote: Wrote(id, r, got), below: natural(got) <= natural(value),
      read: Acquired(order, view(r), now, thread),
      mask);

public external rise_store: function (
    at: Pointer(u64), value: u64, order: constant MemoryOrder,
    id: Name, old: ghost u64, w: Write, part: Part, thread: ThreadId, bound: Bound, before: View,
    cell: RiseCell(at, id, old, w), seen: Seen(at, id, part), turn: Turn(at, id, w), saw: In(before),
    grows: natural(old) < natural(value), knows: ViewLessOrEqual(view(w), before),
    mask: Mask(thread, bound),
) -> (next: Write, now: View,
      cell: RiseCell(at, id, value, next), seen: At(Seen(at, id, part), now), saw: In(now),
      turn: At(Turn(at, id, next), now),
      wrote: Wrote(id, next, value), after: ViewLessOrEqual(before, now),
      carries: ViewLessOrEqual(now, view(next)), behind: ViewLessOrEqual(view(next), now),
      mask);
```

- `RiseCell(at, id, value, w)` is a token: the cell at `at` is a rising
  cell, and its last write, `w`, wrote `value`, the state. It is objective,
  as a `Cell` is, and it is what the content of an invariant holds of a
  rising cell that threads share. `Seen`, `Turn` and `Wrote` are those of an
  atomic cell, over the name of the rising cell.
- `rise_share` takes the whole access to a cell of a `u64` and makes it a
  rising cell, as `share` does a `Cell`. It gives the `Turn` of the first
  write: its holder is the one writer. `rise_unshare` takes the cell, the
  whole `Seen` and the `Turn`, and gives the access back, with the state in
  it, and `rise_whole_seen` gives the holder of the whole
  `Seen` the `In` of the last write, as `whole_seen` does.
- `rise_load` is a load at an order that reads, as `load` is: it gives the
  value of some write `r`, `Wrote(id, r, got)`, and with `.Acquire` the
  thread has seen `view(r)`. It gives `below` too: the value is at most the
  state.
- `rise_store` is the one write. It asks the `Turn` of the last write, a
  value above the state, `grows`, and that the thread has seen the view of
  the last write, `knows`. Its order releases: `.Release` or `.Sequential`
  (LUS4026 for another), and its view is `now`, the view of the thread after
  it. `.Sequential` gives what `.Release` gives, as for a `Cell`; it is the
  store of the machine at that order, which a load at `.Sequential` after it
  in the thread does not pass (section 5). It gives the `Turn` of the new
  write, which is the last.
- `rise_turn_last` says that a `Turn` is of the last write, and that the
  value its holder wrote there is the state.
- `risen` is the law of a rising cell: of two writes, the one of the lower
  or equal value has the lower or equal view. Values never repeat, so two
  writes of one value are one write.
- `rise_below` says that a write of the cell wrote at most the state: the
  state only rises, so a value read before is still at most it when the
  invariant is opened again.

No `compare_exchange`, `read_modify_write` or `store` takes a `RiseCell`, so no other
write is ever made, and the law holds of every write the cell has. A
`RiseCell` is not made from a `Cell`, nor a `Cell` from a `RiseCell`.

What a rising cell publishes goes into the content of its invariant under
the stamp of the write that publishes it, with the `Wrote` of that write, and
not under the stamp of the last write: a reader has seen the write it read,
and maybe none after it. With `risen`, the `In` of the write it read
reaches the stamp of every write of a value up to it. A ring of one sender
and one receiver is two rising cells, the count of what was sent and the
count of what was received, each written by its own side (`channel.lus`,
section 4.11).

A read whose order does not acquire never passes a later store: section 5
says what the compiler puts after it.

### 4.11 Async functions and drivers

`driver.lus` declares what the checker makes of an async function (section
2.5) and what a driver runs.

**`Machine`.** The value of an async function is a record of `Machine`, of
eight fields:

- `Arguments`, its parameters as one type, what a future holds;
- `Output(arguments)`, the type of its result, fixed by the arguments;
- `State(arguments)`, its states, over the arguments it started with;
- `Slots(arguments)`, the slots of the machines it awaits, and the mails that
  do not lie in its state (below);
- `Awaiting(arguments, at, state)`, an erased family, what it waits on in each
  state and in which mail, `at` the address of the frame, `.None` before
  its first step;
- `SlotAccess(arguments, at, state)`, the tokens it holds of its frame in each
  state: the cell of its state, whole or cut but for the mail of the stop
  (below), and its slots;
- `start(arguments, at, cell, empty)`, which writes the first state, built from
  the arguments, into the empty cell of the state and takes the empty cell
  of the slots, and gives `Filled` of the state, the fact that it awaits
  nothing, `Equal(Awaiting(arguments, at, state), .None)`, and what it holds of the
  frame at that state;
- `step`, a function over the families above and the arguments (below).

Every family over the state or the arguments takes them erased: it reads
them only in types. A field of a record cannot name the record, so `step`'s
type spells the families by name, and a driver, which can, names a task by
`F: constant Machine` and `arguments: ghost F.Arguments`. A `Machine` holds types, so it is
a key or nothing (section 2.15): a program generic in the machine takes `F:
const Machine`, every call through it is direct, and a function that takes
it is compiled once for each machine. A machine written by hand fills the
same eight fields.

**The frame and the cell of a task.** A task runs in a frame, its state and
its slots. The state holds what the stop keeps and the mail where the
stop's request and the reply to it lie; the slots hold what the task
awaits (below). A task that is spawned runs in a
`TaskCell`, the frame with the task's result and a header that the driver
owns:

```
public Frame = type (S: Type, C: Type) { public Frame(state: S, slots: C) };
public NoSlots = free type { public NoSlots };
public Header = type { public Header(link: u64, run: u64, waiter: u64) };
public TaskCell = type (F: Machine, arguments: ghost F.Arguments) {
    public TaskCell(header: Header, result: F.Output(arguments), frame: Frame(F.State(arguments), F.Slots(arguments))),
};
```

`NoSlots` is the slots of a task that awaits no child and no request.

The program allocates a `TaskCell` empty, as `memory.allocate` gives it, and
never reads its header. The header is the same 24 bytes on every driver, so
a body that spawns lays out the cell of its child without naming a driver.
A driver lays a type of its own over a word, as a union of section 2.10:
`link`, the next cell in a list the driver keeps, or the handle of the
task's thread; `run`, the code address that resumes the task, or what the
spawner leaves there for the task's end, as a group leaves its head;
`waiter`, the end word: whether the task ended, whether it is stopped, and
who waits for its end, a task that joins it or a group (below). A driver
that has no use for a word leaves it. Before the driver has it, `link` is
the spawn's: `prepare` makes it atomic and writes it once, and the task's
tokens wait under the view of that write (below).

The cell is indexed by the arguments, not by a state: the result's type is
`Output(arguments)` at every state, and a join reads the result at the
arguments it was spawned with. The cell does not move from the spawn to
the join: the driver and the system hold its address.

**The type of a step.** `step` is a function of the address of the frame,
`at: Pointer(Frame(F.State(arguments), F.Slots(arguments)))`, the address of the empty
result, `out: Pointer(F.Output(arguments))`, the state erased, `state: ghost
F.State(args)`, what the task owns between two steps, `own: Own(F, args, at,
out, state)`, what woke it, `got: Wake(F.Awaiting(args, at, state))`, the
thread, `done`, `host: Host(done)` and `root`. `Own` is one tracked record
of three tokens: `Filled(state)`, the access to the empty result, and
`F.SlotAccess(arguments, at, state)`, which holds the cell of the state at
`.Initialized(state)`. A machine whose stop holds its mail holds that cell cut
(section 2.10): the shell and the tokens of the fields, but the mail, which
the driver holds. The step gives a `Result` of `host: Host(append(_,
done))`, `next: Step`, the state after, `after: ghost F.State(args)`, what the
task owns then, `own: After(F, arguments, at, out, next, after)`, and `root`, or
`Exited`. At `.Wait(kind, box)` that is `Own` at `after` with
`Equal(F.Awaiting(arguments, at, after), .Some(value = .Asking(kind, operation, bound,
box)))`; at `.Done`, the empty state, the result at `.Initialized(value)`
and the empty slots. The field of the record cannot name the record, so its
type spells the two as `OwnOf` and `AfterOf` over the families, and `Own`
and `After` are the same at a machine. A parent passes the frame and the
result of the child's slot, and a driver those of the `TaskCell`.

**The mail.** Each operation has a kind, `OperationKind`, the constructor of `Operation`
it is, and each kind its own types: the operation, `ReadOperation` and the rest,
the fields of its constructor of `Operation`; its reply, `ReadReply(operation, bound)` and
the rest, the constructors of the reply of that operation; and its mail, the
request asked or the reply to it, with the request erased:

```
public YieldMail = type {
    public Asked(operation: YieldOperation, bound: Bound),
    public Replied(operation: ghost YieldOperation, bound: ghost Bound, reply: YieldReply(operation, bound)),
};
```

`OperationOf(kind)`, `ReplyOf(kind, operation, bound)` and `MailOf(kind)` reach them by
the kind, and `AskedOf` and `RepliedOf` are the content of a mail at the
request and at the reply. A stop holds the mail of its kind in its own
constructor of the state, `MailOf(.K)` (section 2.5), so a mail is as large
as the larger of its own request and its reply, the mails of two stops
overlap, and a task that only yields holds a yield's. `Asking(kind, operation, bound, box)` is what a task waits on, erased,
with `box` the address of the mail it lies in.

A step that waits writes its request into the mail of its stop and hands up
no request by value. The driver reads the request where it lies, takes out
what the operation needs, and writes its reply over it. The step reads the
reply where it lies. A child awaited in place writes its requests into its
own state, in its slot of the parent's frame, so a parent hands up its
child's request as it lies, and nothing is copied. The root of `block_on`
has its mail in its frame, as a spawned task does.

The access to the mail comes in through what woke the step and goes out
through what it hands up:

```
public Wake = type (asked: Option(Asking)) {
    public Start(none: Equal(asked, .None)),
    public Replied(
        want: Asking,
        reply: ghost ReplyOf(want.kind, want.operation, want.bound),
        same: Equal(asked, .Some(value = want)),
        access: Access(want.box, RepliedOf(want.kind, want.operation, want.bound, reply)),
    ),
};
public Step = type {
    public Done,
    public Wait(kind: OperationKind, operation: ghost OperationOf(kind), bound: ghost Bound, box: Pointer(MailOf(kind)), access: Access(box, AskedOf(kind, operation, bound))),
};
```

A step is woken with `.Start` before its first run, and with `.Replied` and
the mail at the reply to what it asked last, with the equation to it, which
refutes every other reply and names the mail. It hands up `.Done`, or
`.Wait`, the kind of the request, the mail, and the access to it at the
request. At run time a step is a function of two addresses and a `Wake`,
and gives a `Step`, at every machine: `Wake` is a tag, and `Step` a tag, a
kind and an address.

**The state of a task.** A task's state is a value its frame owns, and may
hold what is used once: a token among the arguments, or a value of class
`linear` kept across an `await`. Between two steps an async function holds the
cell of the state cut: its shell, which keeps the tag, and the tokens of
its fields, but the mail's, which goes out with the wait. The step reads the
tag through the shell where it starts (section 2.10). At a stop that holds
its mail, it takes the mail back from what woke it and moves each field
out where it lies; at any other, it moves the state out whole, `move_out`,
which mends the cell first. The step writes the next state back whole at
each stop, and cuts it there, `stated`, to hand out the mail. So the cell
is `.Uninitialized` while the step runs and at the end. A stop that keeps a
token or a value used once binds the state once: the write takes what it
holds, and the state after names the same value.

The state's access comes with the fact that the state is full,
`Filled(state)`: `start` gives it with the first state, the step gives it
with the next at each `.Wait`, and the driver keeps it with the task in
`Own`. The step writes the state whole, a value in hand, so the checker
decides it there (section 3.1).

**A cell in the frame.** A local with an address whose scope holds an
`await`, bound by `x = e;`, and the cell of an `alloca` whose scope holds
one, live in the frame, not in the state (section 2.10). `Slots` holds one
cell for each, beside the slots of the children, at one offset in every
state, and the step reads and writes the local there, as the body does. A
stop writes no byte of it. The state keeps what the cell holds erased,
with `Filled` of it, and `SlotAccess` at that state holds the access to
the cell at that content, and the facts the stop keeps that name the
address of a cell: a state is over the arguments and names no frame. A
cell whose access the stop does not hold, as one given to a task it
spawned, is not among the tokens of `SlotAccess`, and a cell that holds
nothing is there empty. So a read of an array in a state after an `await`
reads cells known full, and touches only what it reads. The type of a
cell in the frame names the arguments and the keys only; a parameter the
state keeps is read there as the argument it is equal to. Any other local
with an address, one whose type names another value of the body or one a
pattern or a loop binds, lives across an `await` by value: the state keeps
what its cell holds, and the step gives it a cell again where it binds
it.

A frame does not move: the cell of a task, a `TaskCell`, does not move from
the spawn to the join, and a child's slot does not move while the child
runs. So the address of a cell in the frame is the same at every step, and
a cell that must not move while a task runs, the `TaskCell` of a task it
spawns or a `GroupCell`, may be a cell of the frame: an `alloca` of one
cell whose scope holds the join (section 4.2). Its `Child` is used once and
joined before the scope ends, so the cell outlives the task.

**Slots.** A frame holds one slot for each machine its body awaits, not one
for each `.await`: awaits run one after another, and a child ends and
empties its slot before the next `.await` starts. A `Slot(F, arguments)` holds
a child's result and its frame at the arguments it started with, and a cell
of `Slot(F = F)` holds a child at any arguments, erased (section 2.10), so
one slot serves every `.await` of `F`. Where the parent reaches an
`.await` on a future of `F`, it takes the empty slot at the future's
arguments, writes the child's first state by `F.start`, and steps the child
at once. On `.Wait` it waits on the child's request; on `.Done` it moves the
result out of the slot and asks the whole record of slots empty,
`emptied`, which mends the child's slot and takes it back at any
arguments, so the next `.await` of `F` starts the next child at its own.
A value that only the request names is kept as an erased field of the
frame. So is each value the child's arguments name, with the equation of
the arguments the state keeps to them: where the parent resumes after a
stop of the child, the child's result is at the values the parent passed,
and a token it gives back is at the parent's own. A binding with no name
is read through its value, and a name a pattern binds in the body of a
loop around the `.await` as any other. So is a state of such a loop: the
state keeps it as any local, at the value the turn passed, and the part
after the `await` gives it to the loop's part where the turn goes on
(section 2.5). Arguments that name a cell of the frame, or a value
that no name and no binding reaches, have no such equation: the result is
at the slot's arguments. A frame is laid out by
`Slots`, which no driver reads and no program names, so the slots of
different machines may share one area, whose size is that of the deepest
path, with no change to any driver.

**Requests and replies.** A request is what a task waits on: one
operation, and a bound on how long, `Request(operation, bound)`. The bound is the
deadline alone, `until`, an absolute count of nanoseconds of the monotonic
clock (section 6), and `never` waits with no deadline. A request that
reaches `until` ends `.TimedOut`. A bound is written at every request,
since a binder of run-time type has no default (LUS2022). Whether a stop
reaches the request is not in the request: the step says it by the tag it
hands the request up with, `.Wait` or `.WaitShielded`. A `.Join` and a
`.JoinNext` are the exception: each carries a `shielded` field of its own,
which its reply's type reads (below).

An `Operation` is one of these, each with the tokens it needs:

- `.Read`, `.Write`: a read into a buffer, a write from one, on a
  descriptor whose mode is not `.Blocking`;
- `.Accept`: a connection on a listening socket of mode `.NonBlocking`,
  which gives an `Accepted(.NonBlocking)`; `.Connect`: a socket of mode
  `.NonBlocking` to an `Endpoint`;
- `.Ready`: the wait until a descriptor is readable or writable, as
  `Interest` says, with no call made;
- `.Notify`: the wait on a bell (below);
- `.Sleep`: the wait until `until`, which ends `.Ok` there, not
  `.TimedOut`;
- `.Yield`: the task gives the thread to others and goes on;
- `.Spawn`, `.Join`, `.JoinNext`, `.Cancel`, `.CancelAll`: the start, the
  join and the stop of a task or of a group (below). A `.Spawn` is never
  stopped: the child exists once the driver has it, and a stopped spawner
  stops and joins it as any other;
- `.Room`: whether a `.Spawn` asked next would wait for a seat (below).

The reply to a request is `Reply(want)`, the reply of the request's kind,
`ReplyOf(kind_of(want), operation_of(want), want.bound)`: one family for each
kind, indexed by the operation and its bound, so it has one layout at every
index of its kind (section 5): the tokens the operation took, given back,
and a `Result` of its value or a `Stopped`. A read has
two constructors: `.Read`, which ran, with the bytes that came or the
error of the system, and `.ReadStopped`, which took nothing from the
stream, with the buffer full at a content it does not name.

```
public Stopped = type { public Failed(error: Error), public Cancelled, public TimedOut };
```

A request is never on a descriptor of mode `.Blocking`: its operation holds
`nonblocking: Free(waits)`, which is `Empty` at `.Blocking`, and the driver
performs it with `unblocked`, which gives `May(waits)` as `Unit`. A
function of `driver.lus` builds a request with the equation to it,
`sleep_until`, `yield_now`, `notify`, `accept`, `connect` and `ready`, and
the reply names what was asked (section 2.6). A read and a write are
written in place, `.Request(operation = .Read(...), bound)`.

**Cancel safety.** One rule holds on every driver: every request gets
exactly one reply, the reply is built only once the system no longer
touches the buffer, and every reply gives the tokens back. A reply that is
`.Cancelled` or `.TimedOut` consumed nothing from the stream: the reply of
a read that was stopped is its own constructor, which gives the buffer back
full, at a content the reply does not name, and counts no bytes. What a
failed or cancelled call wrote into the buffer is no data of the stream,
so a driver may try the read first and stop it after. A write that went in part ends `.Ok` with the count it
wrote, never `.Cancelled`, and an accept that the system finished before the
stop ends `.Ok` with the connection, whose `Open` is a token. While a
request is out no one holds its tokens but the request, which is in a mail
of the task's frame, which is in a cell that only a join gives back: no read, write
or free of the buffer checks, and no task is dropped with a request out.

**The stop.** A task is stopped by `.Cancel`, a request of the task that
holds its promise: the driver sets bit 63 of the stopped task's end word
with `halt`, a compare and exchange through the parent's side of the word
from the value it finds to that value with the bit, which ends at `1` or
where the bit is set; and it cancels what that task has in flight at once,
where it can. The stop is a level: before each request of the task, the
driver loads the end word once, at `.Relaxed`, through the child's side of
it, and a stop the load misses is read at the next request. Where the bit
is set, a request handed up with `.Wait` ends `.Cancelled` at once, with
nothing done, now and at every request after, and a read ends
`.ReadStopped`; a `.Join` or `.JoinNext` reads its own `shielded` field
instead of the tag. `.Spawn` and `.Cancel` are never stopped, and the root
of `block_on` is never stopped, since no one holds its promise. A request
handed up with `.WaitShielded` is performed as if the task were not
stopped, so a stopped task unwinds by its own code: it gives back its
buffers, and closes its descriptors with shielded requests. Then it ends,
and the one that holds its promise joins it. `.Cancel` gives the promise
back and writes no event. `.Yield` of a stopped task handed up with
`.Wait` ends `.Cancelled`, so a loop that only computes is stopped where it
yields.

**No waker.** A request is the registration: the step hands it up, and the
driver keeps the task by a key it gives the system, `data` of an epoll
event, `udata` of a kqueue event, `user_data` of an io_uring entry: the
address of the task's cell, or on `evented` and on `ring` the task's
seat. When the answer comes, the driver loads the code address
from the header and calls it with the reply. Only the driver wakes its
tasks. The one wake whose sender does not know the waiter's driver is the
ring of a bell, a C protocol of a fixed layout (below).

**A step never blocks the thread it runs on.** The thread's `Blocking` is
the driver's (section 4.2): `block_on` takes it, and the driver waits with
it on what its tasks asked. A step takes no `Blocking`: its type has no
binder for one. What waits goes through a request the driver performs:
`.Sleep`, the wait on a bell, the read of a descriptor, the join of a task.

**The record of a driver.** A `Driver` is a record of five fields, over
formers it chooses (section 4.7):

- `Loop(instance, home)`, the state of the driver on its home thread, of class
  `linear`, which never leaves that thread;
- `Send`, the fact it asks of the state of each task it runs (below);
- `open`, which takes the thread's `Mask` at `.Top`, its `Blocking`, the
  `Heap`, the `Host` and `tasks`, the most tasks the loop runs at once
  (below), gives them back and gives a `Loop`, or `.None` where it cannot
  make one;
- `close`, which takes the `Loop` back, with the `Host`: a loop may hold a
  descriptor of the system, the poller of `evented`, and closing it is a
  call;
- `block_on`, which runs a future to its end on the `Loop` (below).

A `Driver` holds types, so it is a key or nothing (section 2.15), as a
`Machine` is: a program generic in the driver takes `D: constant Driver`, and
every call through it is direct. A program that chooses its driver at run
time writes a `match` over const instances, and the code under each branch
is compiled for that instance. `driver.Loop(D, instance, home)` is the `Loop`
in a record of one field, which gives inference its `D`.

**What a driver asks of a state.** `Send(S)` is what the driver asks of the
state of each task it runs: what the way it moves a task between threads
needs. A driver that keeps each task on one thread, or moves it only where
the move synchronizes, as a thread's start moves its state (section 4.2),
asks a fact that holds of every type, `Unit`. A driver whose tasks reach
another thread through shared memory with no such move asks
`Objective(S)`. `block_on` asks `D.Send` of the state of its root, where
`D` and the machine are known. A spawned task asks nothing of the driver:
its tokens go to the driver in an invariant, under the stamp of the view
they were put under (below), which is objective (section 3.8), so any
driver may run it on any thread. The four drivers of the library ask
`Unit`, so a task on any of them may hold an `Access` among its arguments
and in its state, a buffer it borrows.

**`block_on`.** `driver.block_on(fut, at, rt)` runs the future as the root
task in the cell `at`, a `TaskCell` the program gives empty, and runs every
task it spawns until the root ends. It takes the future apart, writes the
first state, forks the root's `Host` from the caller's (section 4.2), hands
the driver's `block_on` what the task holds before its first step,
`Fresh(at)`, and takes back what it holds at its end, `Ended(at)`. It turns
the loop with the thread's `Blocking`, and gives back the `Loop`, the
`Blocking`, the cell with the result at `.Initialized(value)`, its header, state
and slots empty, and the `Host` with `.Spawned` and `.Joined(did)` in
front, `did` the whole trace of the root. It is the one way in from code that is
not async. It needs no count of the tasks left: each promise is used once, so
the root cannot end while a task it spawned is not joined.

**Spawning, joining, stopping.** A step spawns, joins and stops through
requests, so each is performed by the driver, which holds the `Loop` then.
A request cannot name a machine, since a machine names its requests
(LUS5004), so a spawned task travels as the address of its cell, seen as
bytes, and a function that runs it:

- `driver.prepare(fut, at, cell)` starts the task in `at`, a `TaskCell` the
  program gives empty: it takes the future apart, writes the first state,
  forks the child's `Host` from the spawner's, which gets `.Spawned`, and
  puts the cell's tokens, `Started(at)`, in an `.Atomic` invariant at a new name, at the
  level `level_of(F, arguments)`. They are under the stamp of the first write of
  the header's `link` word, which `prepare` makes atomic (section 4.10).
  The request carries the word's `Cell` and its whole `Seen`, tokens, and no
  fact of the thread: a request is a value that a lambda may name, and a
  lambda captures no `In` (section 2.5). The driver that performs it takes
  the `In` of that write from the whole `Seen` (`whole_seen`), ends the
  atomic word, and lays its own value over it until the join. It gives the
  name's `Stake` and `run`, a function of the cell's bytes that takes the
  tokens out, runs the task to its end with the `Blocking` of the thread
  that calls it, and puts the ended cell in a new invariant. Its premises, that no `Mask` is in the state, the result
  or the slots, and the depth of what the invariant holds, are decided
  where `F` is known.
- `driver.spawn(at, run, ...).await` hands the prepared task to the driver,
  which runs it where it runs tasks, never inside the spawner's step. The
  reply comes while the child may still run, and gives a `Child(mirror,
  head)`, the promise of the task's end: the header's address, a word its
  driver keeps there, `key`, and `Promised`, the token of the header's
  `link` word and the waiting side of the end word.
- `driver.join(task, bound).await` waits for the task to end. It gives
  `Joined(head, id, lane)`, the fact that the end word was met ended and no
  thread is left to join, or `GaveUp(bound)`, why it gave up, `.TimedOut`
  or `.Cancelled`, with the fact that it could, `Stoppable`; either way the
  promise comes back, and a join that gave up is asked again. `Stoppable`
  reads the join's deadline and its own `shielded` field: a join at
  `forever`, `until` at `never` and shielded, cannot give up, and `join_forever_gives_joined`
  refutes the error, so the join is total. `driver.ended(at, fact, held,
  joined)`, with the record's `fact` that `prepare` gave, then takes the
  cell whole, the header included: the `Host` with `.Joined(did)`
  in front, the result at `.Initialized(value)`, the state and the slots empty.
  The result stays in the cell, where the caller, who knows its type, reads
  it. A join with `until` at `0` waits for nothing: it is the join of a task
  that has ended.
- `driver.cancel(task).await` stops the task (above) and gives the promise
  back. A timeout of a task is a join with a deadline, then `cancel`, then a
  join at `forever`, which gives back what the child held.

**Seats.** `driver.open` takes `tasks`, a key, the most spawned tasks the
loop runs at once; where the program gives none it is `driver.default_tasks`,
1048576. A driver that keeps a seat for each live task, `evented` and
`ring`, takes fewer than 2^32 and gives `.None` at more; it makes the tables
of its seats at `open`, one allocation each for
`tasks` seats, and writes a seat's cells only once a task first takes it: the
system maps a page of a table once a task is placed in it, so the memory a
loop holds follows the most tasks it ran at once, and not `tasks`. A seat
takes 80 bytes of these tables on `evented` and 88 on `ring`, so the
default reserves about 84 MB of address space for each loop on `evented`,
and 92 MB on `ring`. No request
allocates, and no loop allocates after `open`. Where the system commits
memory at the allocation, with no overcommit, the whole of `tasks` is
committed at `open`, and the program gives the count it needs.

A `.Spawn` on a loop whose every seat holds a task waits: the spawner is
parked until a task of the loop ends, and then takes its seat. The request
carries a task already prepared, so the driver cannot give the future back
instead. A loop whose every task waits on the spawner never wakes it, as a
full channel whose reader waits on the writer never wakes the writer, and
the program hangs. `driver.room().await` answers `.Free`, a `.Spawn` asked
next takes a seat at once, or `.Full`, it would wait: a program that must
not wait asks it before it prepares the task, and keeps its future where the
loop is full. On `evented` and `ring` the task answered `.Free` runs next,
so no other task of the loop takes the seat first. `inline` and `workers`
have no seats, and answer `.Free`.

**Stepping a spawned task.** `prepare` also makes `step`, which `.Spawn`
carries beside `run`: one step of the task, for a driver that returns to its
loop between two steps. Its type names no request in a binder, where the
operation of a spawn would stand to the left of an arrow in itself (section
2.4), so the access to the mail at the request goes out in its result and
the access at the reply comes in through an invariant. The spawn's
operation, its mail, the answer and what a step hands up are one cycle of
forward declarations, where a field is typed by a `match` on a kind not
known, but not by one on a request, whose type holds the spawn's operation
(section 2.4). So `Stepped` has a wait of each kind, and the answer takes
the request in pieces, its kind, its operation, its bound and its mail. Its
types are read through the kind by `OperationIn`, `MailIn`, `ReplyIn` and
`RepliedIn`, which read as `OperationOf`, `MailOf`, `ReplyOf` and `RepliedOf`
and convert to them: a definition of the cycle has one level, and those
outside it stand at levels of their own at each mention (section 1.4).

```
public Answer = tracked type (
    kind: OperationKind,
    operation: ghost OperationIn(kind),
    bound: Bound,
    box: Pointer(MailIn(kind)),
    w: Name,
    f: Name,
) {
    public Pending(ticket: Tickets(w, 1, 1)),
    public Replied(
        reply: ghost ReplyIn(kind, operation, bound),
        access: Access(box, RepliedIn(kind, operation, bound, reply)),
        ticket: Tickets(f, 1, 1),
    ),
};
```

The answer is the content of an invariant, so no field of it is a type
(section 4.8). The request is its index and no field of it, and the reply
to a spawn, a join and a cancel names the task through the request it
answers: `held: Promised(asked.mirror, asked.head)`. A task that sleeps
keeps the fact of its answer at what its state awaits,
`AnswerAt(F.Awaiting(arguments, at, state), wake, fill)`, which is the
answer at the request where the state awaits one, and reads the request
back off its state when it wakes.

- The driver wakes the step with `Woken`: `.First`, with the `In` that
  `whole_seen` gave, the `Stake` of the task's tokens and the driver's half
  of the task's mirror at `.Fresh` (below), or `.Again`, with what the last
  step left.
- The step gives `Stepped`: `.Ended`, with what `finish` takes, or the wait
  of its kind, `.WaitYield` and the rest, with the address of the mail of
  that kind, the access to it at the request, and, in a `Parking`, an
  invariant of the thread at the request, which the step made, so its index
  is the request the task asked. It holds an `Answer`, `.Pending`; the step
  keeps the rest of the task in an invariant of the thread, `m`, and hands
  the driver its `Stake` and the driver's half of the mirror at
  `.Parked(m, s, wake, thread)`.
- The driver takes out of the mail what the operation needs: the bound of
  a yield, read where it lies, with `asked_yield`, which empties the mail
  in place; the tokens a call needs, out of a request it leaves in the
  mail (below); or the whole request, with `take_request`, where it
  performs it by value with `perform` at its kind. Then
  `driver.answer` writes the reply over it and fills the answer with the
  access to the mail; a driver that wrote the reply there itself fills the
  answer with `answer_written`. The driver wakes the
  step again with the half of the answer's `Stake` and the ticket of `wake`
  that `answer` gives. The step takes the access out of the answer and
  reads the reply in the mail, the reply to what the task asked.
- A value held `tracked` has no tag, so the two tickets of ghost state say
  which content the answer has: the driver holds the ticket of `fill` until
  it fills it, and the step the ticket of `wake` from then on, and each one
  finds the content that the ticket it holds says.

So a parked request keeps its tokens in the task's own mail, where the reply
comes back with them, and a driver reads the kind of a request off the
constructor the step handed up: no byte of a buffer is copied, and nothing of the step
is typed by a request.

**What a driver holds of a task.** `prepare` puts the cell's tokens, the
task's state among them, in the content of an invariant, and the level of
`State` is named by a field of `Machine`, so it is one level at every
machine (section 1.4): the state of every async function is at the lowest
level, and holds no type (section 2.5). A driver cannot name the machine
of a task it holds, and what it holds names no type either: the name of the
invariant the task parked or ended in, its `Stake`, and one half of the
task's mirror. A mirror is a ghost variable in two halves,
`RecordHalf(mirror, where)` and `DriverHalf(mirror, where)`, at a `Where`:

```
public Where = ghost type {
    public Fresh,
    public Parked(m: Name, s: Name, wake: Name, thread: ThreadId),
    public Ended(m: Name, w: View),
};
```

`.Fresh` is a task not stepped yet; `.Parked`, one that keeps the rest of
the task in the invariant `m` of the thread until the answer `s`; `.Ended`,
one whose ended cell is in the `.Atomic` invariant `m` under the view `w`.
The two halves agree, `mirror_agree`, and only the holder of both moves
them, `mirror_set`. The record's half is in the task's record, a permanent
`.Atomic` invariant that `prepare` makes at `record_level`, whose content,
`TaskRecord(at, mirror)`, holds where the task is, the record's half there,
and the fact of the invariant that the half names, `TaskHolds(at, where)`.
A fact reaches no mask, so the record holds it at its own level (section
4.8). The step and the joiner name the machine: each opens the record with
the driver's half and reads the fact where the task is, `where_from`, and
the step moves the record on with the fact of the next invariant,
`moved_record`.

`prepare` gives the driver's half at `.Fresh` in `Words`, with the mirror's
name, which the program names, and the record's name and fact as `fact`,
which the parent keeps for `ended`. `.Spawn` carries the half to the
driver, the first step takes it, each `Parking` gives it back at
`.Parked`, and the task's end gives it at `.Ended` in `Joinable`, which the
promise keeps until `ended` takes it. A promise names its task by the
mirror: `Promised(mirror, head)` and `Child(mirror, head)`. A member of a
group has a record of its own, `MemberRecord`, which its seat keeps with
its name, `MemberKept`.

**A request that waits in the mail.** A driver that cannot answer a request
at once may leave it in the mail and call the system again later through
the mail's address. A `match` on the address of the request's operation
reads its tag, the call reads the plain fields in their cells, and it takes
out only the tokens it needs, which it gives back (sections 2.6, 2.10).
After a call that would block, the request in the mail is the request
asked, but a read: the call gives the buffer back at what it left in it, so
the read is written back over its operation with the buffer's access at
that content, `before` and `full` with it. `Laid(asked, now)` of
`driver.lus` says that the read `now` in the mail is the read `asked` so:
the same, or one with the same descriptor, buffer and size whose buffer is
at another content. A join and a wait for the next member of a group are
the request asked but for their token, the `Promised` or the loan that the
look at the end word or at the group's `waiter` took and gave back: a token
a call gives back is not the token the request held (2.10), so the request
in the mail holds the one given back. `JoinLaid(asked, now)` and
`JoinNextLaid(asked, now)` say so. The reply is to the request asked,
built from the tokens of the one in the mail, and is written over the mail
when it comes.

An async body gives its child a cell of its frame, an `alloca` whose scope
holds the join (above), or a cell from a `Heap` it opens from its `Host`, as
any body does (section 4.2). The driver sees the address of the cell either
way. A request carries the header's address, the `key` and `Promised`
apart, the fields of a `Child`.

**The end of a spawned task.** A spawn is answered while the child may
run, so what the parent holds is a promise of the task's end, not the
ended cell: the header's `waiter` word, atomic, under a permanent
`.Atomic` invariant. The word is `1` once the task ended, and nothing
writes it after; `0` is no one waiting; any other value is the waiter's
own, a join's key or a group's address, below bit 63. Bit 63 is the stop
(below), so a waiter writes its value by a compare and exchange from what
it finds, and keeps the bit; `1` stays final, so a task that ended is never
stopped. The child's end, `finish`, is one
compare and exchange to `1`, and the value it replaced tells its driver
whom to wake; a waiter's, `meet`, is one exchange of its value over `0`,
or finds `1`. The ended cell rides in the invariant's content under the
view of the write of `1`, so a join that reads `1` has seen it, and
`collect` takes it out. Two ghost tickets, one for each side, refute a
side's step done twice (section 4.10). Every step but the two instructions
moves tokens, so the protocol is the same on one thread and on two. A
`Child` holds no bytes beyond the header's address and the key, and its
tokens are used once, so a task that is never joined is LUS4001. A
`Future`, a `Child` and a `Group` are each used once, and a cell that
holds one cannot end, static memory included (section 4.2): so no task
outlives the scope that holds its promise, with no rule of scope and no
count at run time. A function that returns with a task running says so in
its result type: it gives the `Child`. `Task(F, arguments, at, mirror)` is
the same `Child` named by the cell: `Child(mirror, at.header.pointer)`.

`Fresh(at)` and `Ended(at)` are what the root of `block_on` holds before
its first step and at its end; a spawned task's are `Started(at)` and
`Closed(at)`, which leave the header to the promise. The header's `link`
word is laid as a `Lane`, the handle of the thread that runs the task
where a driver made one, `.None` where it made none, as a union of section
2.10. A driver that performs each request at once hands `run` a word,
`Spawning`, `.Here` or `.Apart`: whether the task's own spawns run to
their end on its thread or each on a thread of its own, since `run` is
made where the task is prepared, which names no driver.

**Groups.** A group of tasks of one machine lives in a cell the program
gives, `GroupCell(F, n)`, at `n` seats, one at least: a front, then `n`
seats, each a `TaskCell(F = F)` at any arguments. The front is the head and
two masks, `live` and `ended`, each `group_words(n)` words, ⌈n/64⌉: seat `s`
is bit `s mod 64` of word `s / 64`. `ended` is followed by its marks,
`mark_levels` words: levels of a word for each 64 words of the level below,
up to a level of one word, so one word where the masks have 64 words or
fewer. Its bytes are 24, 16 for each word of the masks, 8 for each word of
marks, and `n` times the size of the seat: a front of 48 bytes for 64
seats or fewer, and of 252,024 for a million. The program allocates the
cell once, at the `n` it gives, and nothing allocates after.

```
public GroupHead = type { public GroupHead(waiter: u64, start: u32, count: u32, held: u32, low: u32) };
public GroupFront = type (n: Natural) {
    public GroupFront(head: GroupHead, live: Array(u64, group_words(n)), ended: Array(u64, end_words(n))),
};
public GroupCell = type (F: Machine, n: Natural) {
    public GroupCell(front: GroupFront(n), seats: Array(TaskCell(F = F), n)),
};
```

`live` has a bit for each seat that holds a member, and is the truth: a
ghost list of the seats, `members`, says what each holds and keeps the
accesses of the free ones, and each word of `live` is the mask of its 64
seats in that list. `ended` is a hint: a member sets its bit at its end
with one `fetch_or` on its word (section 4.10), but the answer comes from
the seat's own end word, so a wrong bit costs one look. Bit `b` of word `k`
of the first level of marks is set where word `64 k + b` of `ended` may
have a bit set, and each level marks the one below it the same way. Where
the word it set a bit in was zero, the member sets that word's mark, and
goes up while the word it marked was zero; it does so before it reads
`waiter`. A look clears a mark whose word reads zero, reads the word again,
and sets the mark back where it is no longer zero. The marks are a hint as
`ended` is, and nothing is proved of them. `start` is the seat
the next look begins from, so answers go round the seats, and a member that
ended is answered within `n` answers. `count` is the number of seats in use
at run time, at most `n`; `held` is the number of members where the masks
have more than one word, and stays 0 where they have one; `low` is the
first word of `live` that may have a free seat. `waiter` is `sleeper`, `1`,
where the program may sleep on the group, and `0` where no one does.
`Group(F, n, at, members)` is a token; `n` is a key wherever a group is
named, since the cell's layout reads it.

A look reads words: `place` the words of `live` from `low`; `next` and
`join_next` the word of `ended` and of `live` at `start`, then the marks
from there round the words to the next word with a bit set, then that word.
A group of 64 seats or fewer has one word, and each look is one word; for
more, a look reads a few words of marks a level, about three levels for a
million seats, and one that finds nothing reads every level once, never
every word. Where the start's word has nothing, `join_next` takes whether a
seat is live from the word of `live` where there is one, and from `held`
where there are more.

A group lives in plain functions and request builders, and the program
writes each `await`, but for the wait for an end, `join_next` of
`group.lus`, an async function generic in `F`. It awaits a request only. A
function of the library that awaits a `Future(F, arguments)` cannot be one,
since its state would hold the future, which has no layout at a generic
`F`.

- `open_group(at, count)` takes the empty cell and `count`, which is `n`,
  and gives the `Group`. It writes the front, both masks at zero, and none
  of the seats.
  `close_group(group)` asks `AllFree(members)`, no seat holding a member,
  and gives the cell back empty: a group closed with a live seat is
  refused.
- `place(fut, group)` takes the lowest free seat, from the words of `live`
  with `not`, `count_trailing_zeros` and a compare with `count`, and prepares the member
  there. Where every seat is live it gives `.Error` with the future and the
  group back, and waits for nothing: a seat is free again only once the
  program that holds the group has answered its member with `next` and
  given it back with `release`, so a wait in `place` would wait on itself.
  Nothing is prepared before a seat is found, so `place` is its own
  question of room, as `room` is a loop's: the program that finds the
  group full joins a member, releases its seat and places again. The
  program awaits `member_spawn(...)`, the `.Spawn` request, and `placed`
  puts the promise in the seat. The program proves nothing of the seat.
- The program awaits `join_next(at, group, bound)`, which gives the group
  back and names no seat. It looks first, as `next` does, at the `and` of `ended` and `live`
  over the words (`ended_mask`): where a member ended that `next` has not
  answered, or no seat is live, it ends at once and asks nothing. Otherwise it sets
  `waiter` to `sleeper` and looks again (`armed_mask`), each at seq_cst,
  and where that look finds none either it awaits `wait_next(head,
  bound)`, the `.JoinNext` request, which waits until a member may have
  ended. The request lends the driver the group's right to `waiter`
  (`lend_waiter`, a `WaiterLoan`) and its reply gives it back
  (`unlend_waiter`): a driver that steps the members on its own thread
  writes its own key there as it parks the wait (`park_waiter`), where the
  word still holds `sleeper`, and a member that ends reads it and hands it
  to the driver in its last step (`Stepped.Ended`), which wakes that task
  and no other. So no order of the calls misses a member that ended: the program
  may wait before it looks, or after `next` said `.NotYet`. Then
  `next(group)` looks, clears the bit it answers with one `fetch_and` on
  its word, and gives one of four: `.Answered`, with the seat, its cell, the access to its
  result at `.Initialized(value)` and the `Host` at `.Joined(did)` in front;
  `.NotYet`, no member ended; `.Drained`, no seat is live, which a read of
  every word of `live` at zero says, with `AllFree`; `.Threaded`, a member that ran on a thread of its own, or
  that set its bit there and has not written its end word yet, which
  the program joins with `driver.join(task, forever)` and gives back with
  `rejoined`.
- `release(group, seat)` takes the seat back at `.Uninitialized`, once the caller
  has moved the result out, and frees the seat: its bit of `live` clears,
  and `low` is at the seat's word at most.
- `stop_all(group)` sets the stop bit of the end word of every live seat,
  word by word of `live`, through the side of the word the group holds. The program then awaits
  `cancel_all(head)`, the `.CancelAll` request, so a driver wakes what the
  members have parked.

The words that members write, `waiter` and each word of `ended`, are
sequential cells in two invariants of the group. The words of `ended` are
as many as the words, a list `.Sequential(cells)` cannot spell, so their
invariant's kind is `.Atomic` (section 4.8). `waiter` is in one of its
own, `WaiterWord(head, wid)`, one cell of a shape that names no size, so a
driver generic in the group opens it at a wait. A member holds the address
of the group's front in its run word, which names no machine, and a half
of the group's remaining right, the `Stake` of each invariant and the
`Seen` of `waiter` and of each word of `ended`, and gives it back through
its end. A group
keeps no driver's key for a seat: `.Threaded` joins with key `0`. A member's
machine stands in the type of the group's cell. Its `start` and its `step`
take tokens, so it stands there whether its step ends or not (section 2.8):
a member whose loop is `unbounded`, as a connection handler that serves
until its peer closes, is placed as any other, and so is the program's own
loop of joins.

The trace of a group is what the program did in its order: one `.Spawned`
for each member, one `.Joined(did_i)` for each answer, with `did_i` the
trace of the task of seat `i`. Tasks of two machines are two groups, or
one group of an async function that dispatches to either. What a group
does when a member fails is the program's: "the first failure stops the
others" is a `stop_all` where a result is `.Error`, then `next` until
`.Drained`.

**Bells.** A bell is a word that one side waits on and another rings,
across tasks, threads and drivers. A program allocates it as any cell and
makes its two tokens: `Listen`, the right to wait on it, and `Ring`, the
right to ring it, which holds the access to its cell, so the cell is whole
again only when both come back.

```
public Bell = type { public Bell(state: u32, pad: u32, waiter: u64) };
public Listen = tracked type (ev: Pointer(Bell)) { Listen };
public Ring = tracked type (ev: Pointer(Bell)) { Ring(state: ghost Bell, access: Access(ev, state)) };
public Rung = ghost type (ev: Pointer(Bell)) { Rung };
```

`make_bell` and `end_bell` make the two tokens and end them. `ring_bell`
rings it. A thread waits on it with `wait_bell`, which asks `Blocking`
(section 4.2), and a task with `.Notify`. `Rung(ev)` says that the bell
rang; only a wait gives it, and its constructor is private. A bell is rung
any number of times, and a wait takes one ring: `state` is `0` with no ring
to take, `1` with one, and `2` while a waiter sleeps, in 32 bits, then 4
bytes of padding and the waiter word. A ring swaps it to `1`, and makes a
system call only where it was `2`: where `waiter` is `0` a thread sleeps on
the word, and the ring is a futex wake; where it is not, it is the doorbell
of a loop asleep in its poller (`poller.lus`), and the ring rings it. A loop
that runs several tasks on one thread parks a task that waits on a bell and
never sleeps on the word: at each pass it takes a ring that is there,
`take_ring`, and only before it sleeps in its poller does it mark the bell
`2` with its doorbell, `arm_bell`, and take the mark back when it wakes,
`disarm_bell`. So a ring from a task of the same loop costs no system call.
A wait takes a ring that is there by a compare and
exchange of `1` for `0`, and otherwise sleeps until a ring, which it takes:
two rings with no wait between them are one. So a side that waits on a
condition looks at it after it is woken, as a channel does (below).
`wait_bell` and `ring_bell` are externs, written in C.

**Channels.** A channel of `channel.lus` carries messages of a type `T`
from one sender to one receiver, across tasks, threads and drivers. It is
Lamport's ring of `n` cells with a count on each side, each a rising cell
(section 4.10), and a bell for each side. The program allocates it as any
cell, `Channel(T, n)`, and `make` gives the two sides, each a token used
once, and the `Listen` of each bell:

```
public Channel = type (T: linear Type, n: Natural) {
    public Channel(
        sent: u64, shut: u64, rx_waits: u64, count: u64, tail: u64, last: u64, tx_cap: u64, tx_sleeps: u64,
        tx_pad: Array(u64, 16),
        got: u64, tx_waits: u64, taken: u64, head: u64, closing: u64, limit: u64, rx_cap: u64, rx_sleeps: u64,
        rx_pad: Array(u64, 16),
        rx: Bell, tx: Bell, slots: Array(T, n),
    ),
};
```

- `n` is the capacity, which the caller chooses. It is a key wherever a
  function's code reaches the cell, `n: constant Natural`, since the cell's layout
  reads it (section 2.15); `make` takes it at run time too, as `capacity` with
  `Equal(natural(capacity), n)` and `NaturalLess(0, n)`. The first eight words are the
  sender's: its count `sent`; `shut`, which it writes from `0` to `1` at
  the close; the receiver's flag `rx_waits`, which the sender reads at
  every message; its own copy of its count, its place in the ring, `last`,
  the count it closed at, its copy of the capacity, and whether its own
  flag is set. The next eight are the receiver's, the same way: `got`, the
  sender's flag `tx_waits`, its copy of `got`, its place, `closing`, whether
  it found the close, `limit`, its copy of `last`, its copy of the
  capacity, and whether its own flag is set. 128 bytes that nothing uses keep the words of the two sides on
  cache lines of their own. Then come two bells of 16 bytes and the `n`
  cells: nothing is allocated per message, and a message is written once
  and moved out once.
- `try_send(at, item, waiting, sender)` gives `.Sent`, or the item back,
  `.Full`, where the ring is. `try_receive(at, waiting, receiver)` gives `.Got`
  with the message, `.Empty`, or `.Ended` where the channel is closed and
  every message was received, which ends the receiver. Each is a plain
  function that waits on nothing. A send loads `got` at `.Acquire`, writes
  the cell after the last message with a plain store, and publishes it by
  a store of `sent` at `.Release`; a receive loads `sent` at `.Acquire`,
  moves the message out with a plain load, and frees its cell by a store
  of `got` at `.Release`. Then each fences at `.Sequential` and loads the
  other side's flag (below). On x86_64 and arm64 none of these but the
  fence is a locked instruction or a barrier.
- `waiting` says what a side does where it finds the ring full or empty:
  `.Spins(next)`, it tries again after a yield, with `next` its count of
  tries; `.Sleeps`, it waits on its bell. `waiting_after(spins)` gives
  `.Spins` while `spins` is below `spin_turns`, 32, then `.Sleeps`, and a
  side counts from `0` again after a message. The flags are an
  eventcount, and each has one writer, the side that sleeps on it. A side
  that is to sleep sets its flag, `rx_waits` or `tx_waits`, from `0` to
  `1` by a compare and exchange, fences at `.Sequential`, looks at the
  ring again in the same call, and awaits its bell, `.Notify`: the
  receiver on `at.receiver_bell`, the sender on `at.sender_bell`. After each send, each
  receive and the close, the other side fences at `.Sequential`, loads
  that flag at `.Relaxed`, and rings the bell where it is set. Of two
  fences at `.Sequential` one is first, so either the second look of the
  side that sleeps finds the message or the other side finds the flag: no
  wake is lost. A side clears its own flag by a store of `0` when it next
  sends or receives. A ring before the wait is taken by the wait (above),
  and a side that is woken tries again. A channel whose sides do not sleep
  makes no ring, and a message costs each side a fence and a load of a
  flag.
- `close(at, sender)` takes the sender and gives `Closed`, the right to end
  the channel from its side: it writes its count in `last` and publishes
  the close by a store of `1` in `shut` at `.Release`. No message is sent
  after it. `end` takes `Closed`, `Drained`, which only `.Ended` gives, and
  the two `Listen`, and gives the cell back `.Uninitialized`.

What the proofs say: an `.Atomic` invariant holds the three rising cells,
the two flags, and two chains of cells. A flag of `0` is `.Open` and any
other value `.Held`, so the side that set its flag holds the `Turn` of its
write, and its store of `0` gives the `Turn` back. The messages, from the receiver's
count to the count sent, each in the cell of its slot, under the stamp of
the write of `sent` that published it. The free cells, from the count sent
to `n` past the receiver's count, each under the stamp of the write of
`got` that freed it. A side that read the other's count has seen every
write of a value up to it (`risen`, section 4.10), so it takes the cell of
its next position out of its chain, writes or moves it with plain
instructions, and adds it to the end of the other chain under the stamp
of its own store. The slot of a position is `slot_of(n, p)`, a step that
wraps to `0` at `n`, with no division. While a side holds a cell, tickets
of ghost state say so (section 4.9), so the other side never takes it. The
close publishes the count sent as two halves of the access to `last`: the
receiver takes one once it read `shut`, and once its count reaches it,
takes the other from the stage, and the two agree, so the counts are
equal. A stage beside the cells says whether the channel is open, shut,
seen or drained, with two marks: the receiver's `Drained` holds the mark
the stage held until the drain, so `end` finds the counts equal, no
message left and every cell free, and gives the array back empty: no
message is lost, and a message of class `linear` left in the channel cannot
be. `abandon` ends a channel whose two sides one holder has, where the
task that was to take one could not be made: with both halves of each part
it cancels the invariant, lets the messages left go, for a `T` of class
`free`, and gives the cell back. `reclaim` does the same from `Closed` and a
`Receiver` that stopped before it found the channel drained. Each clears
the flags that are set first, and so does `end`. A side keeps
what its thread has seen of its own last write as a `Sees` (section 4.10),
so a task may take it as an argument.

A message is of a type that holds no mask, whose depth is below the level
of the invariant: `make` asks `NoMask(T)` and `NaturalLess(depth(T), 1)`, which the
checker decides where `T` is known (sections 3.8, 4.8). A number, an
address, a record of them is one, and so is an `Access` with its address: a
receiver that took the message holds the access, under the view of the
sender's store of `sent`, which its load acquired, so a buffer goes from one task to another, on any thread, with no
copy. A receive moves the message out whole, so `try_receive` asks
`Solid(T)`, which the checker decides where `T` holds no array (section
3.1).

**`inline`.** `inline` of `inline.lus` performs every request at once, on
the thread that asks, with the blocking call of `system.lus` and the
thread's `Blocking`: `perform`, whose kind is a key, and the stepping loop
`drive` are in `driver.lus`, and `inline`'s `block_on` is `drive_root` at
`.Here`. At each `.Wait`, `drive` takes the request out of the mail the step
handed up, performs it by its kind, and writes the reply over it there
(`perform_in`). A read
waits with `wait_until` up to its deadline before it runs; a write and an
accept run first and wait so only where they fail with `.WouldBlock`, then
run again. Reaching the deadline ends the request `.TimedOut`. Its `Loop` is `Idle`, a `free type` of one
constructor, which has no bytes and counts as `linear`. `.Spawn` runs the child
to its end inside the perform, through its `run`, so the header is unused
and `inline` keeps no list; `.Join` and `.JoinNext` are answered at once,
and `.Cancel` finds a task that has ended. A `.Notify` waits on the bell
with no deadline, and on a bell that no one else can ring it waits for
ever: liveness is the program's. A program on `inline` links the C of the
bell.

**`workers`.** `workers` of `workers.lus` runs each spawned task on a
thread of its own. Its `block_on` is `drive_root` at `.Apart`, so it and
`inline` are one loop but for that word, and `workers.lus` holds only
`open`, `close`, `block_on` and the record. The root runs on the thread of
`block_on`. `.Spawn` starts a thread with `threads.start`, whose function
steps the child to its end, its first step included, and performs each of
its requests with that thread's `Blocking`, at `.Apart`, so the child's own
spawns start threads too. The handle of the thread lies over the header's
`link` as a `Lane`, `Option(Thread(Exits))` with `Exits = Result(Unit,
Exited)`: the thread gives its end or the stop of the program, and the
ended cell goes through the end word. Where no thread can be made, the
child runs to its end on the thread that asked, as `start` does (section
4.2). A `.Join` with `until` at `never` is `threads.join`, with the
`Blocking` of the thread that joins, then a meet of the end word, which
finds it ended. A `.Join` with a deadline looks at the end word every
millisecond until the task ended or the clock reads `until`, then answers
`.TimedOut` with the promise back: `threads.lus` has no wait with a
deadline, and `system.lus` makes no descriptor a thread could wake
another through. For the same reason a stop reaches a task on `workers` at
its next request, and a request it is blocked in runs to its end or its
deadline. A `.JoinNext` sleeps on the futex of the group's `waiter`
word while it holds `sleeper`, `__ulock_wait` on macOS, for a tick of a
millisecond at most and to the deadline at most, and answers, and the
program looks again. A member at its end sets its bit of `ended` with a
`fetch_or` at seq_cst, then loads `waiter`; where it finds `sleeper` it
swaps in `0` with a compare and exchange, and the one whose swap took it
wakes the word. Against the program's store and look, at seq_cst too,
no end is missed: where the look found no bit, the member's load comes
after the store. The sleep and the wake are system calls on the word's
address, which load it atomically to compare or read nothing. A member
of `inline`, or one a loop steps, makes no wake: no thread sleeps on the
word there. A member that ran on a thread of its own is joined with
`join` at `forever`.

**`evented`.** `evented` of `evented.lus` runs the root and every task
spawned while it runs on one thread, over epoll or kqueue, chosen by `match
target`, edge-triggered, through `poller.lus`. Its `Loop` holds the
poller's descriptor, the doorbell of the bells, and the tables of the
loop, made once by `open`: the seats, and no table of descriptors. The seats are five arrays of `tasks` cells (Seats,
above), written in order from the first and never wiped: the cells below
the count of seats used hold seats and the rest are empty, so a run sets up
nothing it does not use, and empties at its end only the cells it used. A
seat holds what steps a task, its cell, its step and its header, and,
while the task's request waits, the kind of the request, the address of the
mail of that kind, where the request lies, the access to the mail and the
answer the task will read;
four arrays of words hold the seat's link on the ring of seats to visit,
its mark, its deadline and an entry of the stack of freed seats. The loop's
counts are in one cell, and its functions take that cell's address. A
yield is answered where it lies in its mail, its bound read there
and the mail emptied in place (`asked_yield` of `driver.lus`); any other
request is begun where it lies, and stays there while it waits: the loop
calls the system again through the mail's address (A request that waits in
the mail, above), and writes the reply over the request when it comes
(`reply_in`, `answer_written`). A spawned task sits in a seat and is
stepped through its cell and its step; the key of a spawn is its seat, and `.Cancel` checks the header's address in the seat
before it acts. The root is stepped through `step_machine`, its mail in
its frame, and its requests and replies go the same way. When the root
ends, the tasks still live are stepped to their ends before `block_on`
returns: a member of a group the root did not join is collected from the
group by a later root.

The key of a registration is the task that waits on the descriptor, `1`
for the root and the seat and `2` for a spawned task, in its low 32 bits,
and the descriptor's number in its high 32; its interest is the side the
task waits on: a request takes the descriptor's `Open`, so one task waits
on a descriptor at a time. The poller gives the key back with the event,
so the loop wakes the task with no table, and a descriptor of any number
is served. A read, a write or an accept is called at once; where it would
block, the descriptor is registered with the task's key and side,
modified where it is there and added where it is not, and the call made
again when it is ready. The task's mark holds the descriptor it waits on,
and an event wakes it only where that is the descriptor of the key: a
registration keeps the key of the last task that waited on the
descriptor, and a change of it is no readiness of another. An event is a
hint all the same: a read, a write or an accept woken is called again and
waits again where it would block, and a connect woken writable is made
only where the socket has a peer (`connected`, `getpeername`), and waits
again where it has none. The
language gives a driver no hook at `close_descriptor`, and an `Open`
carries no identity of the open file, so a number reused after a close
would otherwise be taken as registered: the cost is one `epoll_ctl` per
park on Linux, and none for a call that does not block. A `.Notify` takes a
ring that is there, and otherwise parks the task with the mark `on_bell`:
at each pass the loop looks at the bell of every such task and queues the
ones that rang, whose step takes the ring, so a ring from a task of the same
loop costs no system call. Before the loop sleeps in the poller it arms
those bells with its doorbell, an eventfd on Linux and a user event of
kqueue, which a ring from another thread rings, and it takes the arms back
once it is awake (Bells, above). A program on `evented` links the C of the
bell, as one on `inline` does. The loop steps the tasks on its ring a pass
at a time, each that was queued when the pass began, then the root where it
can run. At the end of a pass it waits on the poller, until the nearest
deadline, only where no task is queued and the root cannot run; it looks at
the poller without waiting where a request waits on it or on a deadline and
61 tasks were stepped since its last look; and it makes no call otherwise.
A `.Yield` is answered at once, and its task goes to the back of the ring,
after every task queued before it. `.Spawn` puts
the child in a free seat; a `.Join` of a task that has not ended parks the
joiner, whose key it writes in the end word, keeping the stop bit. A
`.JoinNext` writes its key in the group's `waiter` where that holds
`sleeper`, and waits until a member of that group ends and hands the key
back; it is answered at once where the word no longer holds `sleeper`, or
where no task is live, and the program then looks with `next`. An end
visits no other seat: only a spawn that waits for a seat is woken by any
end. An end before the wait is seen by the look of `join_next`, since no
task runs between the look and the wait. A stop reads the end word before each request; a
request already parked is woken by `.Cancel`, which sets the bit and wakes
the task at its key, or by `.CancelAll`, which wakes every stopped task
parked, and ends `.Cancelled`.

**`ring`.** `ring` of `ring.lus` runs the root and every task spawned
while it runs on one thread over io_uring, Linux only, through
`uring.lus`, which reaches the kernel with `syscall` and `mmap`, with no C
library. Its `open` gives `.None` on macOS and on a kernel before 6.1. Its
`Loop` holds the ring, the counts of its two queues and the right to its
regions. Its seats, their tables and its deadlines are those of `evented`,
with no registration, and one more word of each seat, in a table of its
own: its flight, what the kernel holds of the seat's request. A read and a write are each an entry of the ring, and
a `.Ready` a poll of the descriptor; the key of an entry is who asks, `1`
for the root and the seat and `2` for a spawned task. An accept and a
connect make their call first, as on `evented`, and where it would block
wait for readiness by a poll, then call again, so the connection is made by
the call of `system.lus`. A request in the kernel stays in the task's mail
with its tokens, the `Access` of its buffer included, from the entry to its
completion, and only that completion answers it: the loop reads the fields
an entry needs and the result of a completion through the mail's address,
as `evented` does (A request that waits in the mail, above). No call before
the completion gives a buffer back, so a request on `ring` waits as it was
asked.
A stop or a deadline of it writes an entry that cancels it by its key; its
completion then answers it, with `-ECANCELED` as `.Cancelled` or
`.TimedOut`, a read as stopped with its buffer as the kernel left it, or
with the result that came first: the bytes that came, the count written.
The completion of the cancel is read and dropped. A sleep, a yield and a
deadline of a request the loop answers itself write no entry. The loop goes
a pass at a time and its tables and seats are kept and written as
`evented`'s are. The entries a pass writes go to the kernel in one
`io_uring_enter` at its end, which waits until a completion comes or the
nearest deadline only where no task is queued and the root cannot run; it
looks without waiting where an entry is to be handed over, a request is in
the kernel or a request has a deadline, and otherwise makes no call. The kernel posts a completion, and writes the buffer of
a read, only inside that call. A `.Notify` parks the task as on `evented`,
and the loop looks at the parked bells at each pass. The doorbell of `ring`
is an `eventfd` that no poller watches, `open_lone_doorbell` of
`poller.lus`, made by `open`: the kernel holds a read of it, of key `0`,
for the whole of a run, written at its start and again each time it comes,
and its completion ends a wait in the kernel. Before the loop sleeps it
arms the parked bells with that doorbell as `evented` does, so a ring from
another thread wakes it at once, and one from a task of the same loop is
seen at the next pass with no call. At the end of a run the loop rings the
doorbell itself and waits for the read, so between two runs the kernel
holds nothing of the loop's. A program on `ring` links the C of the bell.

**The trace of a task.** A task has a `Host` of its own (section 4.2):
`prepare` forks it from the spawner's, and `block_on` from its caller's;
`ended` and `block_on` join it. The root's step takes its `Host` from
`block_on`, as `step_machine` does. A spawned task's `Host` stays among the
task's tokens in its invariant: the step a `.Spawn` carries takes them out
at each run and puts them back, and names no `Host`, so a driver that steps
a spawned task holds none of it. So
`done` at a step is everything the task did before it, the same on every
driver, and a join gives `.Joined(did)` with `did` the whole trace. The
driver's own calls, the start and the join of a thread, the poller's wait,
the ring's submission, are in the driver's trace and not in a task's. The
driver's `Host` travels beside the task's set aside, in an `Aside(done)`
(section 4.2): two `Host`s in one scope would make the search for one
ambiguous (LUS4020). `perform`, `drive` and `run` take it and give it
back, and `drive_root` sets the caller's aside.

**Asynchronous is not concurrent.** A call of an async function builds a
future and runs nothing (section 2.5). Whether two tasks run at once is the
driver's choice, never the body's: on `inline` each task runs to its end
inside its spawn, on `workers` each runs on a thread of its own, and on
`evented` and `ring` the tasks of one thread take turns at their requests.
The same body runs on each, and names none. Two operations at once are two
tasks.

## 5. Compilation

What is left in the program is what is of class `free` or `linear` at the instance.
Every binder held at `ghost` or `tracked` is erased, with every erased
definition and every tracked function. After that:

- inductives get a fixed layout: the fields in the program in the order they
  are declared, laid out as a C struct, which is what the address of a field
  relies on (section 2.10). Each field sits at the next offset that its
  alignment divides, and the size is rounded up to the largest alignment, as
  the C compiler of the target does. A type with one constructor has no tag;
  `Decision` is one tag; a tuple is its fields in the program, in order. A field
  held at `ghost` or `tracked` has no representation, and every other field
  takes the bytes and the alignment of its own layout. A field whose type
  is not known at the arguments, where it waits on an erased value, has the
  class it has under the parameters of its type as they are declared, where
  that class is `tracked` or `ghost`: such a type is a member of `tracked Type`
  or `ghost Type` at every argument, so it has no byte at any. `A.Owned(instance,
  buf, 1)` of a `ArrayList` whose `A` is erased is such a field (section 4.7). A field of no size
  (section 3.3) takes no byte and keeps its alignment: `Array(u64, 0)`
  aligns the record as a `u64` does, as a C array of no element, and one
  at alignment 1 moves no other field. A type of class `ghost` or `tracked`
  has no byte, and neither has a type of no constructor. A `Pointer(T)` is one
  word whatever `T` is, the address of a cell, so a record may hold the
  address of its own type. An `Array(T, n)`
  is `n` times the layout of `T`, with the alignment of `T`. An
  `MachineInteger(sign, width)` has as many bits as its width, whatever its sign,
  and its alignment is its size. A `Float(precision)` is the layout of the
  unsigned integer of its width, `.Scalar(.Number(.No), 4, 4)` or
  `.Scalar(.Number(.No), 8, 8)`: its bytes are those of its bits, the lowest
  first. A `Vector(sign, width, lanes)` is `.Scalar(.Number(.No), size,
  align)`, whatever its sign: `size` is `count(lanes)` times the bytes of the
  width, from 2 to 512, and `align` is the lesser of `size` and 16, the
  alignment `malloc` gives on every target of the backend, so that `placed`
  holds of a vector on the heap. Its bytes are the digits of
  `vector_bits(v, count(lanes))`, lane 0 lowest. A vector whose width or
  count is not a constructor has no layout the checker knows: `layout` of it
  is stuck, and `size` of it an atom of 3.1. A `Pointer(T)` is aligned to the word, and
  `Unaligned(T)` is the layout of `T` at alignment 1.
  `Byte` is one byte, at alignment 1: the byte type `b8` where the LLVM in
  use has it, and `i8` with no `noundef` where it has not (section 2.10). A
  `Thread(R)` is one word, and a function value, a code address, one word
  aligned to the word, whatever its type names: a field of a function type
  has that layout where the types of its binders are stuck. A record or a tuple with no field in the program left
  has the size 0 and the alignment 1.
  `size(T)` of `memory.lus` is the size in bytes that this layout gives `T`,
  padding included (section 2.10);
- a type of several constructors of which every one but one has a field of
  a type of no constructor is laid out as that one alone, a record with no
  tag: no value holds a field of a type of no constructor, so the others are
  never built. Only the declared constructors of the head of the field's
  type are read, never its indices: a type whose indices leave no
  constructor at an instance is not a type of no constructor here.
  `Result(T, Exited)` has the layout of `T` (section 4.2),
  `Result(u64, Exited)` is one `u64`, and `Result((host: Host(_)), Exited)` has
  no byte. A value of another constructor is unreachable code, and so is
  the branch of a `match` that takes it;
- a type that needs a tag (section 3.3) has one of two shapes: the niche
  shape where it applies, which is always the smaller, and the tag shape
  everywhere else, and wherever its definition says `#[tagged(W)]`
  (section 2.2);
- the tag shape has its tag at offset 0: the number of the constructor, its
  place in the declaration counted from 0, as an unsigned integer. The
  fields in the program of each constructor are laid out as a struct of
  their own. The tag is the smallest of 1, 2, 4 and 8 bytes that holds the
  number of the last constructor, or `W` under `#[tagged(W)]`, and every
  struct starts at the same offset, `start`: the first after the tag that
  the largest alignment among them divides. The bytes between the tag and `start` are padding. The
  alignment of the type is the largest of the tag's and theirs, and its size
  is `start` plus the largest of their sizes, rounded up to the alignment. A
  type whose constructors have no field in the program is the tag alone.
  `Decision(P)` is one byte; a type of three constructors of one `u32` each is a
  tag of one byte and the `u32` at 4, 8 bytes. The tag shape keeps the tag
  in bytes no field covers, so a `match` on an address reads it through the
  shell of a cut (section 2.10), where the niche shape keeps it in a field
  the cut gave out: `#[tagged(W)]` is for a type whose tag is read that
  way, as the `State` of an `async` function is by its step (section
  4.11). `Slot = type { Empty, Full(at: Pointer(u64)) }` is one word, `.Empty` the
  zero; under `#[tagged(u8)]` it is a tag of one byte and the address at
  8, 16 bytes. Where a type is laid out with no tag, one constructor alone
  or no tag at an instance (below), `#[tagged(W)]` adds none;
- the niche of a scalar is the values its type never holds, as a range of
  valid values `lo ..= hi` that may wrap: an address of a `Pointer` or a
  `Thread` is never 0 (`1 ..= 2^64 - 1`), and the tag of the tag shape never
  holds a number past the last constructor (`0 ..= n - 1`). A `Byte` and a
  code address hold every value, and so does an integer, but where a proof
  says otherwise: a field `f` of a constructor of a named `type`, of an
  unsigned integer type, with a field of the same constructor held at `ghost`
  whose type is written in the declaration as `NaturalLess(natural(f), c)`,
  `NaturalLessOrEqual(natural(f), c)`, `NaturalLess(c, natural(f))` or `NaturalLessOrEqual(c, natural(f))`, `c` a numeral, holds
  only the values those fields leave, `0 ..= c - 1`, `0 ..= c`,
  `c + 1 ..= 2^b - 1` or `c ..= 2^b - 1` of its `b` bits, and those of
  several such fields at once, and none where they leave no value. Nothing
  else is read: a bound that is no numeral where the type is declared, as a
  parameter of the type, says nothing, since a layout is the same at every
  value of what is erased. A tuple type takes no niche from its proofs: it
  is the same type at every term conversion makes it, and
  `(f: u64, ok: NaturalLessOrEqual(natural(f), 16))` is the type a parameter `size` gives at
  `16` in `(f: u64, ok: NaturalLessOrEqual(natural(f), natural(size)))`. The niche of a layout is the
  niche of one of its scalars, at its offset: of a record, the niche of its
  field that leaves the most values out, the first among those that leave
  as many; of an `Unaligned(T)` that of `T`; of the tag shape its tag; of
  the niche shape its scalar with the values it takes (below). An array and
  a type that needs no tag have none;
- the niche shape applies where every constructor but one takes no byte, and
  that one, `held`, has a niche that leaves out at least as many values as
  there are other constructors. It is the record of `held` alone, with every
  record at offset 0: its alignment is the largest among the records, and
  its size that of `held` rounded up to it. Each other
  constructor is a value its niche leaves out, written in the scalar of the
  niche, and nothing else: with `k` other constructors, the values taken are
  the `k` just below `lo`, counting down and wrapping, and the `j`-th other
  constructor in the declaration, from 0, is `low + j` below `2^(8 width)`,
  where `low` is `lo - k` below `2^(8 width)`.
  Any value that is not taken is `held`. The scalar then holds `low ..= hi`,
  which is its niche for a type that holds this one. `Option(Pointer(T))` and
  `Option((at: Pointer(T), access: Access(at, .Uninitialized), allocation: Allocation(at)))` are
  one word, `.None` the zero: a `Pointer` is never zero, since its number is
  above zero and its cell ends below `2^64`, so no address computed inside
  the cell wraps to zero (section 2.10). A `Thread` is the address of a
  block `malloc` gave, and `spawn` gives `.Error` where it gave none. With
  `Error` of 20 constructors and `Other(number: i32)`, a tag of one byte and
  the `i32` at 4, `Stopped = Failed(error: Error) | Cancelled | TimedOut` puts
  `.Cancelled` and `.TimedOut` at 254 and 255 of the tag of `Error`, and
  `Result(Unit, Stopped)` puts `.Ok` at 253: each is 8 bytes;
- a type of several constructors that needs no tag, one whose indices leave
  one constructor at each instance (section 3.3), is laid out as a type with
  a tag, less the tag: the fields in the program of each constructor are a
  struct of their own at offset 0, and its size is the largest of their
  sizes, rounded up to the largest of their alignments. An index is erased,
  so the layout is the same at every index, and `size` of the type is a
  closed number wherever its other parameters are. A value of it in the
  program is held whole, as its bytes (below);
- a some-type is a tuple type in the core, which has no form of its own for
  it: it is told by its last field, `self` (section 2.13). The parameters
  left out are erased, so a value of `ArrayList(T = u64)` has the layout of a
  `ArrayList`;
- every `Type` binder is monomorphized, and so is every key (section 2.15)
  and every binder whose type is a function type to `Type`, a family such as
  the `Family` of `cast`: they are erased at the call, and the layout of
  what depends on them is fixed once they are known. A type that mentions a
  variable of the program mentions an erased value the layout cannot depend
  on, so two instances that differ only there are one. Monomorphization goes
  from `main` outwards. `main` (section 4.2) is the C `main` of the program:
  the `Host` is a token, so it receives nothing, and it returns 0. A `main`
  that gives an `Exited` gives nothing in the program, and never gets there:
  `exit` ended the process with its status;
- a generic definition is compiled once per instance, and at an instance a
  binder has the presence its class gives there: one whose type is of class
  `ghost` or `tracked` once the instance is known is erased there. A body that
  matches on, reads or stores a binder whose type is of class `ghost` at the
  instance is refused at that instance (LUS6008), naming the definition, the
  argument and the binder: give the type parameter the class `free` or `linear`, or
  match on a type with a tag. `Option(NaturalLess(i, n))` has no tag; `Maybe(NaturalLess(i,
  n))` has one. A binder whose type is `tracked` at the instance is a token
  there. A mention of a token is nothing, so no instance is refused for
  one;
- polymorphic recursion is rejected (LUS6004): a definition may not call
  itself, directly or through its cycle, at an instance that is larger at
  every position and strictly larger at one, and a chain of instances that
  grows past a fixed depth is refused the same way, which is what makes
  monomorphization terminate. Keys count in an instance as its `Type`
  arguments do;
- the type of every binder of class `linear` or `free` has a layout once the `Type`
  arguments and the keys are known, and it is an error when it does not
  (LUS6002). Five shapes have none: a type that is stuck on an erased value,
  like `Slot(n)` where `Slot` matches on a `n: Natural` to choose between two
  types; a field in the program whose type mentions a `Type` that the same
  constructor or tuple binds, like `value` in `Any(T: Type, value: T)`; an
  `Array(T, n)` as a local, a field or a tuple entry whose `n` is not
  closed, "`Array(u64, natural(count))` has no layout here: `count` runs;
  allocate it"; a type that holds a value of itself, or of a type of its
  cycle of forward declarations, in a field in the program that is not
  behind a `Pointer`, like `List(T)` or `Natural` in the program: a record holds the
  address of its own type and never the type. The same holds of a type that
  holds itself at a larger type, `Nest(T)` holding `Nest(Pair(T))`: its
  layout would never end; and a type whose size is `2^64` bytes or more,
  like `Array(u64, power_of_two(61))`: no cell of it ends below `2^64` (section
  2.10), so a `Pointer` to it has no value. Such a type is refused wherever the
  build lays it out, behind a `Pointer` too: a field step into it needs the
  offsets of its layout, and `size_word` and `align_word` of it the
  numbers of its layout. A declared type of class `free` or `linear` has the layout
  the backend's table gives it (section 2.2): `MachineInteger`, `Float`, `Vector`, `Byte`, `Pointer`,
  `Array`, `Unaligned` and `Thread` are in it, and `Text` is in it with no
  size of its own. No other declared type is in it. This is also what lets
  `cast` compile to its argument: `Family(from)` and `Family(to)` have the
  same layout, because a layout cannot depend on an erased value;
- the backend lays out every type it compiles by its own code. Where
  `layout` of the type computes (section 2.10), the two are compared: the
  size, the alignment, the offset of each field in the program, the width
  of a tag and where the fields start after it, and of the niche shape the
  constructor held, the offset and the width of the niche and the values
  taken. A difference is a fault of the compiler (LUS9003), and
  nothing is built: a proof would speak of another layout than the one that
  runs;
- `match` is a jump on the tag. A `match` on an address loads the tag from
  the cell, at offset 0, or the scalar of the niche of a type of the niche
  shape, and jumps (section 2.6): on a value taken to the constructor it
  names, and on any other to `held`. Its fields are not read. The address of the
  field of a constructor in a cell, `p.f.pointer` in the branch of that
  constructor, is the address of the cell plus the offset where the records
  of the constructors start and the offset of the field in the record of
  its constructor (section 2.10). A `match` on a key compiles to the branch
  taken, since the key is closed in the instance. A `match` that rule 5 of
  1.3 allows on a value that is not in the program compiles to its branch,
  and one with no branch is unreachable code;
- a call in tail position to the enclosing definition, or to a definition of
  the same cycle of forward declarations, is a jump. The stack only grows
  without bound through recursion, and these are all the recursive calls
  there are, so state machines written as mutually recursive functions run
  in constant stack. The backend picks one calling convention for the cycle
  (`tailcc` in LLVM). The jump asks that the callee gives back in place the
  same fields of its result as the caller does (below): where the two
  functions of a cycle do not, the tail call is an ordinary call and uses the
  stack. A tail call reuses the frame: the cell of every local
  with an address has ended before it (section 2.10). In a `function` a
  recursive call anywhere else is an ordinary call and uses the stack. In a
  `loop` it is an error;
- a `loop` is compiled in place: the state variables are registers, the top
  of the body is a label, and a `self`, or a call to the loop's label, moves
  the new values into the registers and jumps. There is no call and no
  closure. `fuel` is gone, and so is every state held at `ghost` or `tracked`;
- a read is one load for each leaf of its type, and a write one store for
  each: a record is read and written field by field, at the offset of each.
  `read` and `move_out` of `memory.lus` are loads, `write` is a store, and
  their forms at an index the same at the offset of `i` cells (section
  2.10). A field step is
  a constant offset, and `index` and `slice` are an addition. A step through
  a `Pointer` that is held in memory is a load of that word first;
- a value of a type of several constructors is its tag and the leaves of
  its constructor. A write of one stores those and no other byte: the rest
  of its size is padding, as the bytes of a member of a C union that was not
  the one assigned are. A read of one from a cell reads the tag, then the
  leaves of the constructor it names, or every leaf that any constructor
  keeps, where those of another constructor are bytes that hold nothing. In
  registers such a value has a slot for each leaf that some constructor
  keeps, and a slot that its constructor leaves alone holds nothing, LLVM's
  `poison`, which a store writes as nothing. So a parameter, an argument or
  a result is not said `noundef` at such a slot; it is at the tag and at a
  slot where every constructor keeps a leaf that is itself always defined.
  A type of the niche shape is the record of `held` in memory, and its tag
  and slots in registers; a type of one word is the address or zero, and is
  defined whole;
- a local is a register, or a slot of the frame from its binding when it is
  a local with an address (section 2.10): `x.pointer` is the address of the
  slot. The slot is dead after the `}` of its local. Its address is still a
  word: it is returned, stored and passed to a tail call as any word is, and
  nothing loads or stores through it, since no access to it is left. A field
  path on a record in a register is a register or a move. Taking a record
  apart and putting it back produce nothing;
- an array value of more than 4096 leaves is held in memory: its leaf is the
  address of a slot of the frame that holds it. A read of it from a cell is
  a new slot and a `memcpy` into it, a write of it into a cell a `memcpy`
  from its slot, and a call passes the address. Nothing writes the slot after
  the instruction that makes it. A read or a write of a register is a loop of
  one load and one store for each leaf, in order, volatile on the side of
  the register (section 4.2). A function gives one back as C's `sret` does:
  the caller makes a slot for each such leaf of the result and passes its
  address after the arguments, the function copies the array into it, and
  the value of the call holds the caller's slot. One in a parameter given
  back in place stays in its cell (below). A call through a function value
  is the same. The held array of a state of a `loop` is in one slot of the
  frame for the whole loop, which every jump to the top writes the next
  value into: by `memmove` where one is written, and through a new slot
  each first where several are. A function of a recursion cycle takes such
  a binder in a slot that the frame which entered the cycle owns, and after
  its binders the slots of the binders of the other functions of the cycle:
  a call that enters the cycle copies the array into a new slot and makes
  the others, and a tail call writes the next value into the slot of the
  function it goes to, as a loop does. Where a function of the cycle has a
  `Type` binder or a key, each instance is a function of its own (section
  2.15), and the other functions an instance takes the slots of are the
  instances it reaches by tail calls, at whatever type arguments: the
  program is walked once to meet them, and lowered with them known. A
  thread gives one back in its block: the entry
  passes the place of the result there as the slot, and `join` copies it
  into a new slot before it frees the block; `spawn` copies one of the
  state into the block, where the thread reads it. A constant that holds one
  is in read-only
  static data with every leaf, and a mention of it is its place there, which
  nothing writes. A type of two constructors or more one of whose
  constructors holds one is held whole the same way: its value is the
  address of a block that holds its tag and its fields as its layout says. A
  `match` on it loads the tag from the start of the block, and a field its
  branch names is read from the block, a held array where it lies; a field
  the branch does not name is not read. A type of several
  constructors that needs no tag is held whole too, whatever its fields: no
  byte of it tells its constructor, so a value of it moves as its bytes
  alone, where it is stored, copied, passed or given back. Its block holds
  the fields of its constructor at offset 0 and no tag. A constructor value
  makes a new slot and stores its fields there, and a `match`, which takes
  the value apart only where its indices leave one constructor (rule 5 of
  1.3), reads the fields of that one its branch names from the block. A
  record whose fields together have more than 4096 leaves is held whole
  too: its value is the address of a block laid out as its struct, the
  record value makes it by a store of each field at its offset, and a field
  is read at its offset, alone. A type of several constructors whose
  constructors together hold more than 4096 scalars is held whole the same
  way: a variant in registers holds its tag and every scalar of every
  constructor, a variant inside counted so too, so such a variant has no
  place in registers. A struct that C takes or gives back may hold any of
  these, and it crosses as its bytes, laid out as above: the caller hands
  over the block of a value held whole, or writes the value into a new
  slot of the frame, and C gets a copy of those bytes. One that C gives back comes into a new slot
  of the frame, and a value held in memory inside it is its place there.
  A `public` function C calls reads such a struct in the block C hands over,
  which nothing writes while the call runs, and a value held in memory
  inside it is its place there. It writes one it gives back into the block
  C passes for the result, as it writes into the slot of a caller of the
  program.
  A copy of such a block is dropped where the two blocks can be one. A
  copy into a slot that nothing writes after it, from a block that nothing
  writes while the slot is read, makes the slot that block: a cell filled
  once and only read is the block it was filled from, and a read of it is
  the cell. A copy into one field of such a slot, as the held array of a
  record cell, makes that field the block the same way, where no other
  address of the slot reaches the field: the rest of the slot stays. A
  copy that is the last use of a slot of the frame makes the
  slot it fills that slot. A copy of a slot of the frame into the slot of
  the result, the only one given back there, makes the slot the caller's
  from the start: `[e; n]`, a record or the result of a call is made where
  the caller reads it. A block is known not to change where it is static
  data, a held parameter, which nothing writes while the call runs, or the
  cell of a binder given back in place or a slot of the frame whose
  address the function hands to nothing that may keep it, and where no
  write of the function touches it in between;
- a parameter in the program that the result names, a bare name after `->`,
  is given back in place: in registers when it has at most two words,
  through its address when it has more. Nobody else sees a value used once
  between the call and the return, so nothing is copied. A value of class
  `free` of any size is copied by `f(x)`, and `f(at = x.pointer)` passes one word.
  A call through a function value, and a call from C, use the plain
  convention: the binder goes as its leaves and comes back as its leaves.
  The function value is the address of a function of that convention, which
  makes the cell and calls the one that gives the binder back in place;
- a token is nothing. A call of a tracked function produces no code, and
  neither does the search of section 4.6: it runs in the checker, where each
  statement stands, and finding, cutting, mending, splitting and joining a
  token leave nothing in the program. An `Access`, an `Allocation`, a `Heap` and
  a `Host` are absent from every frame and every prototype;
- a call to a total definition whose result has no size, and whose body
  reaches no `external`, produces no code. Neither does building or taking
  apart a value of no size. A fact, `.Initialized`, `contents` and a `Region`
  produce nothing;
- `[e; n]` in the program is a loop of `n` stores of `e`, and a call of
  `memset` where `e` is a literal whose bytes are one byte. It is written
  into the cell it fills, or, as a value of more than 4096 leaves, into a new
  slot of the frame. `[.Uninitialized; n]` is nothing;
- a function value is a code address. A lambda (section 2.5) is a closed
  top-level function and its value is the address of that function; there is
  no struct of captures, and nothing is allocated;
- a call through a function value is an indirect call. The optimizer makes
  it direct when it sees the target, as in C. The language does not promise
  it, except through a key: a field of an instance given as a key, `ord.less`
  with `ord: constant Ord(T)`, is the function the instance names, and the call
  is a direct call of it (sections 2.15, 4.7);
- a `match` on a top-level definition whose value is a constructor, as
  `target` of `std.target` (section 6), is the branch of that constructor:
  no other branch is code, and nothing is read at runtime;
- a mention of a top-level definition that is not a function is its value
  form (section 2.15), as operands: an immediate, the address of a string, a
  record of constants, a code address, or the address of a data symbol. It
  is never a call. A declared value, `UART0`, is a data symbol, and a
  constant offset on it is an address constant. A cell of static memory is a
  data symbol that holds the value it starts with (section 2.2);
- `.pointer` of a constant is the address of its value in read-only static data,
  where every value form is emitted, once. A string literal is the address
  of its bytes there. A function whose result is `constant` produces no code:
  the checker runs it, and what code that runs receives is its materialized
  value (section 2.15);
- a field path on a module is the field: `array_list.push` is `push` of `array_list.lus`,
  and the backend sees no module. A `public` definition whose value is a field
  of another module, `public ArrayList = std.array_list.ArrayList;`, is that definition under a
  second name, not a call. In the root module, a `public` definition whose
  value names a function of the program, by its name or by a field path,
  is the symbol of that function under a second name: an alias, at the same
  address. One whose value names a declared symbol, `public say = puts;`, is no
  symbol of its own: the C name is the symbol;
- `device.read` is one volatile load for each leaf of its type, and
  `device.write` one volatile store for each (section 4.2);
- `alloca` is a variable-length array: the cell of a local whose length
  runs. The block that contains it saves the stack pointer where the cell
  starts and restores it at its `}`, in a loop body at the end of each turn,
  so the cells end with the block, as the cell of a local does (section
  4.2);
- an atomic instruction of `atomic.lus` is the instruction of the target for
  its order (section 4.10), on the cell of a `u64` at its address. `share`
  and `unshare` are tracked functions, so an atomic cell has the layout of
  the cell it was made from. `load` is an atomic load and `store` an atomic
  store. `compare_exchange` is one compare and exchange with its two orders,
  which exchanges whenever the value is the one expected, and gives the
  value that was there and whether it exchanged. `read_modify_write` is one add or one
  subtract in place, by its key `operation`, and gives the value that was there.
  `fence` is a fence. The orders are those of C11: `.Relaxed`, `.Acquire`,
  `.Release`, `.AcquireRelease` for `acq_rel` and `.Sequential` for
  `seq_cst`;
- an instruction over a sequential cell is the same instruction at
  `seq_cst`: `sequential_load` is the load, `sequential_store` the store,
  `sequential_compare_exchange` the compare and exchange with `seq_cst` for both
  outcomes, `sequential_read_modify_write` the add or the subtract.
  `sequential_share` and `sequential_unshare` are tracked functions, and a `SequentialCell` has
  no bytes;
- a read whose order does not acquire never passes a later store. It is a
  read at an order with `Reads(order)` at `.No` (section 4.10): a `.Relaxed`
  load, and the read of an `read_modify_write` and of a `compare_exchange` at `.Relaxed`
  or at `.Release`, where `order`, `success` or `failure` is one of the
  two. On Arm, POWER and RISC-V the compiler puts a
  branch on the value read right after each such instruction. The branch is
  written in assembly, so the optimizer neither drops it nor moves a store
  over it. On x86 nothing is put;
- an instruction at `.Sequential` over a `Cell` is the instruction at
  `seq_cst`, with no barrier: it gives what `.Acquire` gives of a read and
  what `.Release` gives of a write (section 4.10), which `seq_cst` of C11
  gives. On arm64 it is `ldar`, `stlr`, `casal` or `ldaddal`;
- on arm64 a write of a sequential cell is `stlr`, and a later store may be
  done before it. So an instruction that writes a sequential cell is
  followed by a full barrier, a `seq_cst` fence, `dmb ish`: `sequential_store`,
  `sequential_read_modify_write`, and `sequential_compare_exchange` whether it exchanged or not. On x86 such a store is an exchange, and nothing is put;
- on arm64 a read of a sequential cell is `ldar`, and a plain load before
  it may be done after it. So an instruction that reads a sequential cell
  is preceded by an `acquire` fence, `dmb ishld`: `sequential_load`,
  `sequential_compare_exchange` and `sequential_read_modify_write`. On x86 no
  load passes a load, and nothing is put;
- `free` values are copied bit by bit, and values of class `linear` are moved. No
  reference counting, no garbage collector: if a function does not give a
  value of class `linear` back, it passed it to someone who ended it;
- an erased function and a tracked function produce nothing (section 2.2).
  Neither is ever a symbol, declared or defined. The root module is the file
  named on the command line of `lus build` or `lus run`, the one that holds
  `main`. A `public` definition of it that runs is a symbol, unless it has a
  `Type` binder or a key: then it has no one C type and is not a symbol. Its
  C prototype is read as that of a declared symbol is (below). One that
  takes or gives an array by value or a code address has no C prototype,
  and is not a symbol either. A `public`
  definition that is not a function, a constant, is no data symbol: a
  mention of it is its value form;
- a declared function that runs and is mentioned in the program is one of
  two things:
  - an **instruction**, when the backend has it in its table. It is lowered
    in place, after monomorphization, so it may use the size of `T`. The
    table has the externs of `machine.lus` that the operators stand for,
    lowered per width and sign, with their checked and wrapping forms. It
    has the three conversions, lowered per pair of types: to a wider type a
    zero extension where the source is unsigned and a sign extension where
    it is signed, to a narrower type a truncation, and to a type of the
    same width nothing. `checked_convert` adds the compares of the value
    with the bounds of the target. It has the operations called by name,
    each an instruction or an intrinsic of LLVM at the width: `not` an `xor`
    with all ones; `count_ones`, `count_leading_zeros` and `count_trailing_zeros` are `llvm.ctpop`, and
    `llvm.ctlz` and `llvm.cttz` told that zero is no poison, so at zero
    they give the width; `swap_bytes` is `llvm.swap_bytes`, which LLVM has of whole
    pairs of bytes, so of a `u8` it is the operand; `reverse_bits` is
    `llvm.reverse_bits`; `machine_integer_minimum` and `machine_integer_maximum` are `llvm.umin`, `llvm.smin`,
    `llvm.umax` and `llvm.smax`; `rotate_left` and `rotate_right` are
    `llvm.fshl` and `llvm.fshr` of the operand with itself, which read the
    count modulo the width; `wide_product` is a multiply at twice the width of
    the two operands extended with zeros, cut into its two words, an integer
    type that never crosses a call; `sum_with_carry` and `difference_with_borrow` are two of
    `llvm.uadd.with.overflow` or `llvm.usub.with.overflow`, the second on
    the carry as a bit, and the carry out is the `or` of their two bits,
    the shape the code generator makes one add with carry of. It has the
    operations of `floats.lus`, each an instruction or an intrinsic of LLVM
    with no flag, so none reads or changes the floating-point environment:
    `to_bits` and `from_bits` a `bitcast`, which changes no bit; `negation`
    `fneg`, `absolute` `llvm.fabs` and `copy_sign` `llvm.copy_sign`, which LLVM
    states on the sign bit alone; `is_negative` an `icmp` of the bits with
    zero; the tests of a class `llvm.is.fpclass`, which reads the bits
    whatever the treatment of subnormal numbers; `decide_before`, `decide_before_or_same` and
    `decide_same` `fcmp olt`, `ole` and `oeq`, false where either is a NaN, and
    `not_equal` `fcmp une`, true there;
    `to_integer` `llvm.fptosi.sat` or `llvm.fptoui.sat` by the sign of the
    integer, which round towards zero, saturate, and give zero of a NaN
    where a plain `fptosi` gives poison; `from_integer` `sitofp` or
    `uitofp` by the sign of the integer, which round to the nearest, ties
    to even, in the default environment of LLVM; `to_precision` `fpext` to
    a wider precision, which keeps the value, `fptrunc` to a narrower one,
    which rounds to the nearest, ties to even, and no instruction to the
    precision of its operand; `sum`, `difference`,
    `product` and `quotient` `fadd`, `fsub`, `fmul` and `fdiv`, and
    `square_root` and `fused_multiply_add` `llvm.sqrt` and `llvm.fma`, each
    correctly rounded where its result is no NaN. No instruction has a
    flag, so LLVM fuses no product into a sum, reorders nothing and keeps
    every bit, and the build tells the code generator to fuse nothing
    either: a fused multiply-add is where the program names one.
    It has the operations of `simd.lus`, on the vector type `<n x iW>` of
    LLVM, each one instruction or intrinsic with no flag: `add`, `sub` and
    `mul`; `and`, `or`, `xor`,
    and `not` a `xor` with every bit set; `shift_left`, and `lshr` or `ashr` by the
    sign, whose counts are proved below the width; `llvm.umin`,
    `llvm.smin`, `llvm.umax` and `llvm.smax` by the sign; `llvm.fshl` and
    `llvm.fshr` with the operand twice for the rotations; `llvm.ctpop`,
    `llvm.ctlz` and `llvm.cttz` with zero not poison, `llvm.swap_bytes`, the
    operand itself on lanes of one byte, and `llvm.reverse_bits`;
    `extractelement` and `insertelement`, at an index proved below the
    count; `shufflevector` of `a` and `b`, whose mask is the constant vector
    of `i32` of the indices of the key; `load_lanes` and `store_lanes` a
    `load` and a `store` of the vector type at `align 1`, and their aligned
    forms at the alignment of the vector, each at the address of cell `i`,
    as `read_at` and `write_at` reach it; and `llvm.vector.reduce.add`, `.and`, `.or`, `.xor`, and the
    `umin`, `smin`, `umax` and `smax` forms by the sign. Three are two
    instructions of LLVM, side by side, since LLVM writes them so: `splat`
    is `insertelement` into `poison` then a `shufflevector` of the mask of
    zeros; a comparison is `icmp ult`, `slt` or `eq`, which gives
    `<n x i1>`, then `sext` to the type of the operands; `select` is `icmp
    slt` of the mask with zero, then `select`. What a target makes of each
    depends on its features: most are one instruction of NEON on arm64, and
    some are several of SSE2 on x86-64, whose baseline has no comparison of
    unsigned lanes and no shift by a count per lane. Of
    `memory.lus` it has the loads and stores above;
    `decide_address_equal` and `decide_address_not_equal`, a comparison of two words; `address`, which is `ptrtoaddr`
    where the LLVM in use has it and `ptrtoint` where it has not, the same
    number; `with_address`, a byte offset by the difference of the two
    numbers; `expose` and `from_exposed`, `ptrtoint` and `inttoptr`. The
    allocators are in it: `allocate` is a call to `malloc` with `size(T)`, and
    a null is `.None`; `allocate_array` is a call to `malloc` with the size in
    bytes, the product checked; `resize_array` is `realloc`, and on failure
    the block stays where it was; `deallocate`, `deallocate_array` and `deallocate_libc` are
    `free`; `move_array` is `memmove` of `count` cells. An allocation of
    size 0 calls `malloc(0)`, and a null is `.None`. `copy_bytes` is
    `memcpy`, and `freeze_bytes` a load, a `freeze` and a store. `retype`
    gives the word it is given, and so do `bytes_of` and `value_at`, which
    are it, `bytes.number` and
    `bytes.value` the eight bits they are given, `bytes.pack` and
    `bytes.unpack` the value they are given, and a read of an integer
    over the bytes of an address is a plain load. A load and a store of a
    leaf of an `Unaligned(T)` are at alignment 1. Where a `Byte` is `i8`,
    `bytes.value` is a `freeze` of those bits, which is no instruction.
    `prophecy.resolve` is in the table and emits nothing: its `value` is
    computed, and not used. `puts` and `exit` are calls to the C functions
    of those names. `spawn` and `join` are lowered per state and result
    over `pthread_create` and `pthread_join`, with one block from `malloc`
    for each thread. The block holds the handle that the system gives the
    thread, the code address of `run`, the state, and the place of the
    result. `spawn` allocates it, and the `Thread(R)` is its address: the
    new thread runs `run` on the state and stores the result in the block.
    `join` waits for the thread, loads the result and frees the block.
    Where `malloc` or `pthread_create` fails, `spawn` frees the block and
    gives the state back, `.Error`. The atomic instructions and the two of
    `device.lus` are above;
  - an external **symbol** with the C calling convention, when it is not:
    anything a program declares. It receives its arguments in the program
    and nothing about the erased ones, so it cannot depend on the size of a
    `T`. Its C prototype has its binders in the program that have a size, in
    order, and its C result is the fields in the program of its result. An
    unsigned integer of `N` bits is `uintN_t`, a signed one `intN_t`, and a
    `Byte` an `unsigned char`. A `Pointer(T)` is `T *`, and a `Pointer(Text)` is
    `char *`. An `Unaligned(T)` by value crosses as `T`, and a record with
    such a field as the packed C struct. An array by value crosses in no
    way: C has none, and a parameter written `T a[n]` is a `T *`. A binder
    in the program or a result of type `Array(T, n)` is an error
    (LUS6010): the program passes the address, or the array in a record,
    which crosses as a C struct. A code address crosses in no way either:
    the function it names has the convention of the program, not C's, so
    C could not call it. A binder in the program or a result whose type
    holds a function that runs, on its own or in a field, is an error
    (LUS6011). An `f32` is C's `float` and an `f64` its `double`, on its
    own or in a field. A float crosses where the C convention of the
    target puts it, which the backend follows: on its own in a vector
    register on both targets. A record crosses by the rules of the target
    for a struct, its floats among its fields. On x86-64 System V each
    eight bytes of a record of 16 bytes or less is of the SSE class where
    every scalar in it, of every constructor of a union, is a float, and
    of the INTEGER class otherwise; an SSE word goes in a vector register,
    as `double`, `<2 x float>` or `float`, and an INTEGER word in an
    integer register. A call has six integer registers and eight vector
    ones, counted apart: a record that does not find a register for each
    of its words goes through memory whole, or, of one word with no
    integer register left, on the stack as an integer of its size. On
    arm64 a record of one to four floats of one type and nothing else, a
    homogeneous aggregate, crosses in that many vector registers whatever
    its size, an argument as `[n x float]` or `[n x double]` and a result
    as the struct of them; any other record crosses as it does with no
    float, in words. A variant with a tag is never a homogeneous
    aggregate. A vector crosses in no way: a binder
    in the program or a result whose type holds a `Vector`, on its own or
    in a field, is an error (LUS6015), and a program passes the address of
    a cell that holds it. Tokens and erased
    binders are absent. So `external fill: function (n: u64, buffer:
    Pointer(Array(u64, natural(n))), old: ghost Array(u64, natural(n)), access:
    Access(buffer, old), value: u64) -> (access: Access(buffer, [value;
    natural(n)]));` is `void fill(size_t, uint64_t *, uint64_t)`. The symbol
    is the name written after `=` in the declaration, or else the name of
    the extern (section 2.2). A symbol has one C type: two `external`
    declarations of one symbol with different arguments in the program, or
    one generic `external` called at two `T` with different layouts, are an
    error (LUS6006). An erased function, a tracked function and an
    instruction of the table are not symbols and are exempt.
    What crosses is laid out as above: a tuple is a C struct of its fields
    in the program, and a variant is laid out in the tag shape or the
    niche shape above.

    A declaration written with `...` is a C function that takes more
    arguments than it names, as `integer open(constant char *, integer, ...)`. Its C
    type is what stands before `...`, followed by `...`, and the binders
    after `...` are what each call passes after them: the call is written
    with the type of the function, `call i32 (ptr, i32, ...) @open(...)`,
    and the code generator of the target puts those arguments where it
    passes the arguments of `...`, on the stack on Apple arm64 although
    registers are left, in the next registers on x86-64, with `%al` the
    count of vector registers used. One declaration names one shape of
    call, and several declarations may name one symbol with `= "open"`:
    they agree on what stands before `...` and on the result, and each
    passes what it names after it, nothing included (LUS6006 otherwise).
    Before `...` stands at least one binder that crosses to C, and what
    stands there and the result are scalars. A binder written after `...`
    crosses to C: a token, an erased binder or a value of no size there is
    an error, and so is an integer narrower than 32 bits, a `Byte` or a
    variant, which C promotes to `int` before such a call, an `f32`, which
    C promotes to `double`, and a struct, which each target passes there in
    its own way: write a `u32`, an `i32`, a wider integer, a `Pointer` or an
    `f64`, which `to_precision(x, precision = .Double)` makes of an `f32`
    with no rounding (LUS6013). An `f64` there goes where the target passes a `double`
    of `...`: on the stack on Apple arm64, and in the next vector register
    on x86-64, where `%al` is a bound of the count of vector registers the
    call fills, which the code generator sets from the type written at the
    call. A binder the checker adds for a `_` there is erased, and is no
    error.
    A declared C function is called and never a function value: its address
    has C's convention, and a function value the program's (LUS6014). A
    function of the program that calls it is one.

  The table is in the backend, and nothing else about a declaration is
  outside the source. Where a symbol is defined is not a part of it: the
  linker finds it in the C library of the target, or in what `lus build`
  and `lus run` are given to link with the program, a library by `-l NAME`
  in the directories `-L DIR` adds, and C files, objects and static
  libraries by their paths, in the order they are given. No C header is
  read: each C function and type the program uses is declared in its source
  by an `external`, which is what the checker trusts.

**What the optimizer is told.** Nothing of aliasing is read off a signature.
A right follows the token, and `noalias` of LLVM follows where a pointer
came from: an address is copied, so the two come apart. The compiler works
the attributes out from the body, after the checker accepted it.

For a parameter `p` of type `Pointer(T)`, an address is *made from* `p` when it
is `p`, a binding of such an address, a field of one, or what `index`,
`slice`, `at_cell` or `at_offset` give for one. The accesses *of* `p` are the
parameters whose type is an `Access` or a `Shell` at an address made from
`p`, and what a read, a write or a move of the checker gives back for
accesses of `p`. The cut of a record gives accesses of `p` for its shell and
for the cells of its fields, and not for a token the record holds.

- `p` is `noalias` when it has an access, and:
  every read and write at an address made from `p` takes an access of `p`,
  and every use of an access of `p` is at an address made from `p`;
  a move of the checker that takes one takes no other access beside it;
  a callee that takes one takes all of its own at an address made from
  `p`, in a parameter of which all of this holds;
  no access of `p` is stored, frozen, freed, ended, sent to another thread,
  given to a call through a function value or to a declaration that is not
  of memory;
  and no address made from `p` is stored, or given where it runs to a
  function value, to a declaration that is not of memory, or to a callee
  in a parameter of which this does not hold.
- It is `readonly` too when no `write` or `move_out` takes an access
  of `p`, here or in a callee. An access held at a part below 1 is never
  written through, so this holds of it.
- It is `dereferenceable`, for the size of `T`, when it is `noalias` and one
  of its accesses is a parameter of type `Access` at `p` itself, and the size
  is known where the function is compiled. The function then holds the
  access from entry to exit, so the cell is there. Nothing is said of an
  address with no access: it may be one past the end of an array, or the
  address of a cell that was freed.
- `nonnull` is written on every `Pointer` a function takes, and on what it gives
  back when that is one `Pointer`.

A function that calls itself, alone or through others, says nothing of the
parameters the cycle goes through. A `Frozen` says nothing: it is a fact,
and the access a read finds from it is not one of `p`. Nothing is said of
an address that is a field of a parameter or a result.

Each of these is only as true as the checker, and none changes what a
program means. `lus build --no-attributes` drops them.

The attributes a definition is written with (section 2.2) are written on
the definition of each of its functions: `inline` as `alwaysinline`,
`noinline` as `noinline`, `cold` as `cold`. They come from the source and
not from a proof, so `--no-attributes` keeps them. `tagged(W)` is no
attribute of LLVM: it is the layout of the type, above.

## 6. System library

All of it is `external` declarations plus definitions. The library is in
`std/`, under the root `std`; the programs are in `examples/`.

The names the checker knows (section 2.11) and the externs of the backend's
table (section 5) are names of these files under the root `std`. A file of
a program named like one of them, `app.memory`, is not the library: its
`external`s are C symbols, whatever their names.

**The target.** A run checks and builds for one machine, the target:
`arm64-apple` or `x86_64-linux`, given by `--target` to `lus check` and
`lus build`, and this machine when it is not given (`lus run` builds for
this machine alone). Under the root `std` the module `std.target` is one
the compiler writes for that machine, held in no directory:

```lus
public Target = free type { public Arm64Apple, public X86_64Linux };

public target: Target = .Arm64Apple;   // or .X86_64Linux
```

What differs between the machines, a size, a constant, the layout of a C
struct, is a `match` on `target`, and the run checks the branch of its
machine. A constant is computed by the checker, `constant match target {
.Arm64Apple { 6 } .X86_64Linux { 1 } }`. A type is a `match` too; where a
body builds a value of a type that differs, the type is a function of a
`Target`, `AddressOn(machine: Target)`, and the body a `match` on `target`
whose expected type is `AddressOn(target)`: each branch is then checked at
the type of its own machine (section 2.6), so one run checks every branch.
A file with its own `target.lus` under `std` is not read: the module is
the compiler's.

| File | Contents |
|---|---|
| `prelude.lus` | `Unit`, `Empty`, `Not`, `absurd`; `Equal`, `symmetry`, `transitivity`, `congruence`, `cast`, and the forms of the two that the checker writes, `congruence_with` and `cast_with` (section 3.4); `Option`, `Result`, `Decision`, `Maybe`, `Bool`; `NoSize`, `Splits`, `Objective`, `Capturable`, `NoMask`, `depth`; `Natural`, `natural_sum`, `truncated_difference`, `half`, `power_of_two`, `natural_product`, `natural_total_quotient`, `natural_total_remainder`, `natural_difference`, `natural_quotient`, `natural_remainder`, `Bitwise`, `bitwise`, `natural_minimum`, `natural_maximum`, `ones`, `leading_zeros`, `trailing_zeros`, `reverse_digits`, `rotation`, `NaturalLessOrEqual`, `NaturalLess`, `decide_natural_equal`, and the lemmas of the order, `zero_is_at_most_every_natural`, `successor_keeps_less_or_equal`, `natural_less_or_equal_is_transitive`, `dropping_successor_keeps_less_or_equal`, `predecessor_keeps_less_or_equal`, `predecessor_keeps_less`, `less_chain_gives_successor_less`, `less_gives_successor_less_or_equal` and `difference_with_successor_is_one_less`, and of the counts of bits, `ones_are_at_most_width`, `leading_zeros_are_below_width` and `trailing_zeros_are_below_width`; `Integer`, `signed_difference`, `integer_negation`, `magnitude` and its law `magnitude_same`, `integer_sum`, `integer_difference`, `integer_product`, `integer_total_quotient`, `integer_total_remainder`, `integer_quotient`, `integer_remainder`, `floored_quotient`, `modulo`, `integer_minimum`, `integer_maximum`, `IntegerLessOrEqual`, `IntegerLess`, `decide_integer_equal`; `Comparison`, `Or`, the traits of operations `Order`, `DecidableOrder`, `PartialOrder`, `DecidableEquality`, `Addition`, `Subtraction`, `Multiplication`, `Division` and `Remainder`, the instances of the table at `Natural` and `Integer`, `order_of_natural` to `remainder_of_integer`, the entries of `decide` at `Natural` and `Integer`, `decide_natural_less`, `decide_natural_less_or_equal`, `decide_integer_less` and `decide_integer_less_or_equal` beside the two of equality, `decide_not`, `decided_is_double_negation`, `InPlaceDecider`, and `Less`, `LessOrEqual`, `sum`, `difference`, `product`, `quotient`, `remainder`, `minimum` and `maximum` (section 4.7); `Accessible`, `every_natural_below_is_accessible`, `every_natural_is_accessible`, `Lexicographic`, `lexicographic_accessible`, `lexicographic_pairs_are_accessible`; `List`, `length`, `append`, `replicate`, `take`, `drop`, `with_last`, `set_nth`, `nth`, `element_ignores_bound_proof`, and the lemmas of lists, `prepend_same`, `append_with_empty_right_is_itself`, `append_is_associative`, `equal_tails_give_equal_appends`, `append_with_empty_left_is_itself`, `append_prepend_front`, `length_of_append_is_sum_of_lengths`, `appending_one_adds_one_to_length`, `length_of_replicate_is_count`, `length_of_take_is_count`, `length_of_take_is_minimum`, `length_of_drop_is_difference`, `setting_element_keeps_length`, `replicate_splits_at_any_point`, `taking_left_length_gives_left`, `dropping_left_length_gives_right`, `take_then_drop_rebuild_list`, `take_of_replicate_is_shorter_replicate`, `drop_of_replicate_is_shorter_replicate`, `take_past_end_is_whole_list` and `drop_past_end_is_empty`; `Byte`, `Scalar`, `Layout`, `layout`, `size_of`, `align_of`, `Rep`, `ScalarRep`, `rep`, `rep_cells` (section 2.10); `Array`, `Content`, `equal_initialized_give_equal_values`, `array_length`, `AllFull`, `OnSide`, `FilledRep`, `Full`, `full_content_is_initialized_filled_value` (section 4.6), `Filled`, `Solid`, `contents`, `content_at`, `update`, and the lemmas of contents, `update_writes_its_index`, `update_keeps_other_indices`, `append_keeps_left_contents`, `append_shifts_right_contents`, `every_content_of_replicate_is_value`, `contents_hold_initialized_elements`, `take_keeps_contents_below_count`, `drop_shifts_contents_by_count`, `update_keeps_length`, `contents_keep_length`, `update_inside_items_sets_element`, `writing_next_cell_appends_item` and `writing_next_spare_cell_appends_item`; the thirteen lemmas of the content of a piece of an array (section 2.10), `take_of_longer_take_is_take`, `drop_of_take_is_take_of_drop`, `drop_twice_is_drop_of_sum`, `drop_one_more_is_drop_of_successor`, `drop_at_index_starts_with_its_content`, `one_cell_at_index_is_its_content`, `three_pieces_rebuild_list`, `pieces_around_cell_rebuild_list`, `pieces_around_new_value_are_update`, `update_after_cell_moves_into_pieces`, `writing_own_content_changes_nothing`, `second_update_overwrites_first` and `equal_contents_give_equal_arrays`; the steps of `Filled` (section 3.1), `either`, `either_no_gives_both_no`, `has_array`, `representation_without_array_is_filled`, `value_without_array_is_filled`, `type_without_array_is_solid`, `held`, `FilledCells`, `prepend_keeps_cells_filled`, `append_keeps_cells_filled`, `contents_of_solid_type_are_filled`, `replicate_of_filled_is_filled`, `take_keeps_cells_filled`, `drop_keeps_cells_filled`, `update_with_filled_keeps_cells_filled` and `content_of_filled_cells_is_full`. Every lemma has its proof. `std.prelude`, always in scope |
| `machine.lus` | `Sign`, `Width`, `bits`, and `MachineInteger`, the one former of the integer types, with its eight definitions `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32` and `i64`; `natural` and `integer`, with `integer_natural`, `integer_low`, `integer_high`, `range_low`, `range_high`, the bounds `integer_range_low` and `integer_range_high`, and `integer_injective`; `unsigned_value_is_below_power_of_two`, `equal_naturals_give_equal_unsigned` and `equal_nonnegatives_give_equal_naturals`, proved; `pattern`; `Arithmetic`, `natural_operation`, `integer_operation`, and the formers of what an operation owes and gives, `Is`, `Fits`, `Under`, `Misses`, `MachineIntegerLess`, `MachineIntegerLessOrEqual`, `NotZero`, `Divides`, `DivisionMisses`, `Counts`, `Shifts`, `ShiftMisses`, `shift`, `ShiftedRight`, `Complement`, `Minimum` and `Maximum`; the externs that the operators stand for, `machine_integer_sum`, `machine_integer_difference`, `machine_integer_product`, `machine_integer_quotient`, `machine_integer_remainder`, `and`, `or`, `xor`, `shift_left`, `shift_right`, `less`, `less_or_equal`, `equal` and `not_equal`; the wrapping forms `wrapping_sum`, `wrapping_difference` and `wrapping_product`; the checked forms `checked_sum`, `checked_difference`, `checked_product`, `checked_quotient`, `checked_remainder`, `checked_shift_left` and `checked_shift_right`; the conversions `convert`, `checked_convert` and `wrapping_convert`; the operations called by name, `not`, `count_ones`, `count_leading_zeros`, `count_trailing_zeros`, `swap_bytes`, `reverse_bits`, `machine_integer_minimum`, `machine_integer_maximum`, `rotate_left`, `rotate_right`, `wide_product`, `sum_with_carry` and `difference_with_borrow` (section 2.11). `std.machine`, always in scope; the instances of the table at the integer types, each a function of the sign and the width, `order_of_machine_integer`, `decidable_order_of_machine_integer`, `decidable_equality_of_machine_integer`, `addition_of_machine_integer`, `subtraction_of_machine_integer`, `multiplication_of_machine_integer`, `division_of_machine_integer` and `remainder_of_machine_integer` (section 4.7) |
| `floats.lus` | `Precision`, `width_of`, `exponent_bits`, `fraction_bits`, and `Float`, the one former of the float types, with its two definitions `f32` and `f64`; `bits_of`, with `to_bits`, `from_bits` and `equal_bits_give_equal_naturals`; the fields `sign_place`, `sign_bit`, `unsigned_bits`, `exponent_field`, `fraction_field` and `exponent_top`; `Class` and `class_of`; `negation`, `absolute`, `copy_sign` and `is_negative`; `is_nan`, `is_infinite`, `is_zero` and `is_subnormal`; `order_key`, `Ordered`, `Before`, `BeforeOrSame` and `Same`, with `decide_before`, `decide_before_or_same`, `decide_same` and `decide_not_same`; `bias`, `significand`, `scale`, `truncated`, `saturated`, `round_up` and `rounded`, with `to_integer` and `from_integer`; the value and the rounding, the outcomes of the arithmetic, with its six externs, and `converted_outcome`, with `to_precision` (section 2.11). `std.floats`; the instances of the table at the floats, each a function of the precision, `addition_of_float`, `subtraction_of_float`, `multiplication_of_float` and `division_of_float` (section 4.7) |
| `rounding.lus` | the error of a rounding, proved (section 2.11): `unit_roundoff`, `half_least`, `least_normal`, `point_of`; `rounding_error_is_bounded`, `normal_rounding_error_is_relative`, `representable_rational_rounds_to_itself`, `float_value_rounds_to_itself`, `small_integer_rounds_to_itself`, `rounded_fraction_is_rounded_rational`; of each of `sum`, `difference`, `product`, `quotient` and `fused`, the lemmas `_rounded`, `_error` and `_error_normal`, and `sum_error_is_always_relative` and `difference_error_is_always_relative`; `small_integer_sum_is_exact`, `small_integer_difference_is_exact`, `small_integer_product_is_exact`, `small_integer_fused_multiply_add_is_exact`; `sterbenz_difference_is_exact`; `half_unit_in_last_place`, `root_midpoint` and `square_root_midpoint`, with `integer_square_root_bounds_number`; and the lemmas they stand on, of `length_of`, `binary_logarithm`, the digits kept and their value. `std.rounding` |
| `simd.lus` | `Lanes`, `count`, and `Vector`, the one former of the vector types, with its sixteen definitions of 128 and 256 bits, `u8x16` to `i64x2` and `u8x32` to `i64x4`; `lane`, with `lane_bound` and `vector_injective`; `value_of` and `vector_bits`; the values of a statement, `integer_before`, `natural_same`, `mask_lane`, `top_set` and `pick`; `splat`, `extract` and `insert`; `shuffled`, `indices_below` and `shuffle`; `wrapping_sum`, `wrapping_difference`, `wrapping_product`, `lanes_minimum` and `lanes_maximum`; `and`, `or`, `xor`, `not`, `shift_left`, `shift_right`, `rotate_left`, `rotate_right`, `count_ones`, `count_leading_zeros`, `count_trailing_zeros`, `swap_bytes` and `reverse_bits`; `lanes_less`, `lanes_equal` and `select`; `sum_lanes`, `bits_lanes`, `least_lanes` and `greatest_lanes`, with `reduce_sum`, `reduce_and`, `reduce_or`, `reduce_xor`, `reduce_minimum` and `reduce_maximum`; `cell_bits`, `load_lanes`, `load_lanes_aligned`, `store_lanes` and `store_lanes_aligned` (section 2.10). `std.simd` |
| `memory.lus` | `Pointer`; `Part` and `Above`, `part_top`, `part_bottom`, `part_fraction`, `part_sum`, `part_half`, `part_product`, `PartLessOrEqual`, `PartLess`; `Access`, `Shell`, `Piece`, `Frozen`; `read`, `move_out`, `write` and their forms at an index, `read_at`, `move_out_at`, `write_at`; `size`, `align`, `retype` with its three laws, `retype_same`, `retype_retype` and `address_retype`; `at_cell`, `at_offset`, `index`, `slice`, and the three laws of addresses, `offset_of_offset`, `cell_of_offset_range_is_shifted_cell` and `offset_whole`, and `address_offset`, the law of their numbers; `decide_address_equal`, `decide_address_not_equal`, `address`, `with_address`, with `with_address_same`, `with_address_twice` and `moving_back_to_own_number_restores_address`, `Exposed`, `expose`, `from_exposed`; the moves of the checker, `forget`, `forget_at`, `spread`, `gather`, `split_part`, `join_part`, `split_allocation`, `join_allocation`, `cut`, `mend`, `as_cell`, `as_array`, `freeze` and `thaw`, and the five facts, `bounded`, `apart`, `held_ranges_do_not_overlap`, `agree`, `below_frozen` and `placed` (section 4.6); `Aligned`; `Region`, `heap`, `heap_instance`, `Heap`, `Allocation`; the trait `Allocator` and its one instance `malloc` over `allocate`, `allocate_array`, `resize_array`, `deallocate`, `deallocate_array`, with `HeapState`, `HeapAllocation` and `HeapFits`; `size_word` and `align_word`; `move_array`, `leak`, `alloca`; `libc` with `deallocate_libc`; `static`; `checker_heap` and `close_checker_heap`, the state of `malloc` in the checker's memory (section 2.15); the order of parts and its entries of `decide`, `decide_part_equal`, `decide_part_less` and `decide_part_less_or_equal`, and the instances of the table at `Part`, `order_of_part`, `addition_of_part` and `multiplication_of_part` (sections 2.12, 4.7) |
| `effects.lus` | `Text`, `Event`, `Host`, whose index is the trace, `puts`, `fork_host`, `join_host`, `Aside`, `set_aside`, `take_back`, `put_back`, `open_heap`, `close_heap`, `Blocking`, `Exited`, `exit` (section 4.2) |
| `system.lus` | the operating system over its C functions, which are not `public`: `Error`, `number_of`, `error_of`, `last_os_error`; `Descriptor`, `Open`, `Opened`, `close_descriptor`; `Purpose`, `Creation`, `open_file`; `Came`, `Wrote`, `read_bytes`, `write_bytes`; `Kind`, `FileStatus`, `file_status`; `Instant`, `Duration`, `never`, `Clock`, `now`, `after`, `elapsed`, `Woken`, `sleep`, `sleep_until`; `Variable`, `environment_variable`; `descriptor_number`; `Endpoint`, `loopback`, `socket_tcp`, `connect_tcp`, `listen_tcp`, `local_endpoint`, `Accepted`, `accept_connection`, `receive_bytes`, `send_bytes`, `set_nonblocking`, `OnPeer`, `shutdown_write`; `Readiness`, `Interest`, `wait_readable`, `wait_writable`, `wait_until`; `Stopped` (below) |
| `io.lus` | async functions over the requests of `driver.lus`: `read_exact`, `write_all` and `read_line`, which return their progress, and `Short`, why a loop ended before its count (below) |
| `orders.lus` | the builders of `Order`: `list`, `pair`, `by_key`, `reversed`, and `partial`, the `PartialOrder` of an `Order` (section 4.7) |
| `decidable_orders.lus` | the builders of `DecidableOrder`: `pair`, `by_key`, `reversed`, `from`, and `equality`, the `DecidableEquality` of a `DecidableOrder` (section 4.7) |
| `classical.lus` | `Nonempty`; `choice`, its one `external`; `excluded_middle`, proved from it. No file of `std/` imports it (section 3.9) |
| `stream.lus` | the trait `Stream`, with `Open`, `read`, `write` and `flush` (section 4.7); `of_file`, `of_socket`; `Span`, `Memory`, `Held`, `hold`, `release`, `of_memory`; `write_all`, `Failure`, `copy` (below) |
| `array_list.lus` | `ArrayList`, with its allocator in its type, and `new`, `size`, `get`, `set`, `grow`, `push`, `clear`, `deallocate`, `lend`; `capacity` and `length_field_counts_items`, which say what a caller outside the file may prove of the capacity and the length; `reserve`, room for many pushes at once, which `push` keeps since it keeps the capacity; `decide_order`, the `Comparison` of the items of two vectors read in place, in the order `orders.list` of their items (section 4.7) |
| `chain.lus` | a linked stack: `Node`, whose next node is an `Option(Pointer(Node))`; `Holds`, a `tracked type` that holds the access and the token of its allocator, `A.Owned(instance, …)`, of each node, and whose constructor each function writes; and `Stack`, with its allocator and its instance in its type, and `empty`, `push`, `pop`, `drain`, `free` |
| `threads.lus` | `Thread(R)`, `spawn`, `join`; `Running`, `start`, `finish` (section 4.2) |
| `driver.lus` | the requests a task makes and their replies, `Operation`, `Bound`, `Request`, `Reply`, `Wake`, `Step`; the kind of each operation, `OperationKind`, and its operation, reply and mail, `OperationOf`, `ReplyOf`, `MailOf`, `Asking`, `ask`; the mail of a stop that holds it in its state, `asked`, `operation_at`, and the cut of the state, `stated`; a request by its kind where the code does not show it, `Kinded`, `kinded`, `ReplyKinded`, `split_request`, `reply_ref`, `reply_cast`, `reply_access`, `reply_emptied`; a function that builds each request, `sleep_until`, `yield_now`, `notify`, `accept`, `connect`, `ready`; the frame and the cell of a task, `Frame`, `NoSlots`, `Header`, `TaskCell`, `OwnOf`, `AfterOf`, `Own`, `After`, `Slot`, `emptied`, `Fresh`, `Ended`; `Machine`, `Future`, `start_machine`, `step_machine`; `perform`, `drive`, `drive_root` and `tick`; `Driver`, `Loop`, `open`, `close`, `block_on`, `Joinable`, `Started`, `Closed`, `prepare`, `spawn`, `spawned`, `join`, `cancel`, `ended`, `forever`, `join_forever_gives_joined`, `Joined`, `GaveUp`, `Stoppable`; the promise of a task's end, `Child`, `Task`, `Promised`, `Words`, `Lane`, `Exits`, `no_thread`, `unlaid`, `promise`, `finish`, `meet`, `collect`, `join_ended`, `joining`, `Spawning`; `GroupHead`, `GroupFront`, `GroupCell`, `group_words`, `mark_levels`, `end_words`, `Group`, `AllFree`, `open_group`, `close_group`, `place`, `member_spawn`, `placed`, `ended_mask`, `armed_mask`, `sleeper`, `wait_next`, `next`, `rejoined`, `release`, `stop_all`, `cancel_all`; `Bell`, `Listen`, `Ring`, `Rung`, `make_bell`, `end_bell`, `wait_bell`, `ring_bell` (section 4.11) |
| `group.lus` | `join_next`, the wait of a group for the end of a member, which looks at the group first (section 4.11) |
| `inline.lus` | the driver `inline`, which performs every request at once on the thread that asks, and runs a spawned task to its end inside its spawn (section 4.11) |
| `workers.lus` | the driver `workers`, which runs each spawned task on a thread of its own (section 4.11) |
| `evented.lus` | the driver `evented`, which runs the tasks of one thread over epoll or kqueue, through `poller.lus` (section 4.11) |
| `poller.lus` | epoll and kqueue over their C functions, chosen by `match target`: `Poller`, `Polls`, `open_poller`, `close_poller`, `Interest`, `.Readable`, `.Writable` or `.Both`, `Event`, `blank`, `add`, `modify`, `remove`, `wait`, `Caught`, `Happened` with its bits `readable`, `writable`, `hung_up`, `failed` and `happened`; the doorbell that wakes a loop, an eventfd or a user event of kqueue, `Doorbell`, `Rings`, `Clears`, `open_doorbell`, `open_lone_doorbell`, `door_word`, `ring_doorbell`, `clear_doorbell`, `close_doorbell` (section 4.11) |
| `ring.lus` | the driver `ring`, which runs the tasks of one thread over io_uring, through `uring.lus`, Linux only (section 4.11) |
| `uring.lus` | io_uring through `syscall` and `mmap`, Linux only, chosen by `match target`: `Ring`, `Mapped`, `Queue`, `pending`, `room`, `open_ring`, `close_ring`; `Entry`, `read_entry`, `write_entry`, `poll_entry` with `poll_in` and `poll_out`, `cancel_entry`, `submit`; `enter`; `Completion`, `reap`, `posted`, `error_of_result`; `landed`, what the kernel stored into the buffer of a read (section 4.11) |
| `invariant.lus` | `ThreadId`, `first`, `Kind`, `Invariant`, `Stake`, `Permanent`, `Bound`, `Below`, `Mask`, `Opened`; `Owed`, `Runs`, and `create`, `open`, `close`, `cancel`, `make_permanent`; the moves of the checker `split_stake`, `join_stake` and `open_permanent` (section 4.8) |
| `logical.lus` | `Name`; `Algebra`; `Own` with its six moves, `make`, `cut`, `join`, `valid`, `update` and `forget`, and `copy`; `Law`, `Admits`, `algebra`, `Token`, `start`, `step`, `duplicate`; `Variable`, `variable_join`, `variable_join_is_associative`, `variable_join_is_commutative`; `counter_sum_is_associative`, `counter_sum_is_commutative`; `Agreed`, `agreed_join`, `agreed_join_is_associative`, `agreed_join_is_commutative`, `agreed_join_of_equal_is_known`, `agreed_join_of_different_is_clash`, `agreed_without_clash_gives_equal`, `agreed_join_with_itself_is_itself`; `AtLeast`, `at_least_join`, `at_least_join_is_associative`, `at_least_join_is_commutative`, `zero_is_unit_of_at_least_join`, `at_least_join_with_itself_is_itself`; `Joins`, `variable_joins`, `count_joins`, `agreed_joins`, `at_least_joins`, `equal_unit`; `Positive`, `equal_positive`, `Key`, `positive_successor`, `positive_of_natural`, `positive_of_integer`, `equal_positives_give_equal_naturals`, `positive_key`, `natural_key`, `machine_integer_key`; `Node`, `Map`, `option_join`, `option_join_is_associative`, `option_join_is_commutative`, `map_join`, `map_join_is_associative`, `map_join_is_commutative`, `nothing_is_unit_of_map_join`, `map_join_with_itself_is_itself`, `map_lookup`, `map_singleton`, `lookup_in_empty_map_is_none`, `lookup_in_join_is_join_of_lookups`, `lookup_in_singleton_at_key_is_value`, `lookup_in_singleton_elsewhere_is_none`, `map_insert`, `map_delete`, `map_find`, `lookup_after_insert_is_value`, `insert_leaves_other_keys`, `lookup_after_delete_is_none`, `delete_leaves_other_keys`, `maps_with_same_entries_are_equal`; `VariableMap`, `VariableSet`, `Multiset`, `AgreedMap`, `AgreedSet`, `agreed_map_join_with_itself_is_itself`, `agreed_set_join_with_itself_is_itself` (section 4.9) |
| `prophecy.lus` | `Prophecy`, `new`, `resolve` and `end` (section 4.9) |
| `trade.lus` | `Trade`, `make`, `use`, `AtomicUpdate` (section 4.9) |
| `atomic.lus` | `MemoryOrder`, `Reads`, `Writes`; `Stamp`, `View`, `time_at`, `none`, `join`, `ViewLessOrEqual`, `In`, `Sees`, `Acquires`, `Releases`, `At`, `Pending`, `Released`, with their moves, among them `sees_introduction`, `sees_elimination`, `sees_forget` and `acquires_none`; `fence`; `Phase`, `Write`, `view`, `Cell`, `Seen`, `Turn`, `Wrote`, `TurnOf`, `share`, `unshare`, `split_seen`, `join_seen`, `whole_seen`, `wrote_last`, `turn_last`; `Did`, `Carries`, `Acquired`, `Exchanged`; `load`, `store`, `compare_exchange`, `ReadModifyWrite`, `read_modify_write_value`, `ReadModifyWriteFits`, `read_modify_write`; `SequentialCell`, `sequential_share`, `sequential_unshare`, `swapped`, `sequential_load`, `sequential_store`, `sequential_compare_exchange`, `sequential_read_modify_write`; `RiseCell`, `rise_share`, `rise_unshare`, `rise_whole_seen`, `rise_turn_last`, `rise_below`, `risen`, `rise_load`, `rise_store` (section 4.10) |
| `bytes.lus` | `number`, `piece`, `value`, `value_number`, `value_piece`, `low_byte`, `natural_low_byte`, `digits`, `machine_integer_bytes`, `pieces`, `address_rep`, `scalar_word`; `fit`, `length_of_fit_is_count`, `cells_bytes`, `choice`, `pick`, `Pick`, `is_held`, `niche_number`, `serialize`, `to_bytes`, `length_of_bytes_is_size`, `content_bytes`; `both`, `BoundedScalar`, `OnCells`, `BoundedRep`, `Bounded`, `held_bounded`, `whole`, `ReadCells`, `Reads`, `Valid`, `from_bytes`, `Kept`, `Alone`, `Exact`, `from_to_bytes`; the reading back of the bytes of a value, `at_most`, `at_most_yes_gives_at_most`, `equal`, `equal_yes_gives_equal`, `both_yes_gives_each_yes`, `all_cells`, `sized`, `apart_in`, `laid_apart`, `take_of_fit_is_shorter_fit`, `fit_of_fit_is_shorter_fit`, `drop_of_empty_fit_is_empty_fit`, `drop_of_fit_is_fit_of_drop`, `fit_within_left_ignores_right`, `fit_to_own_length_is_itself`, `fit_to_exact_length_is_itself`, `drop_of_left_length_is_right`, `length_of_digits_is_count`, `shorter_window_still_matches`, `window_of_fit_part_matches_part`, `window_matches_after_prefix`, `window_matches_first_part`, `window_matches_second_part`, `window_holds_at_equal_bounds`, `length_of_serialize_is_size`, `cells_read_from_their_window`, `niche_value_reads_from_window`, `value_reads_from_its_window`, `serialized_value_reads_back`, `layout_apart` and `to_bytes_reads_back`; the bytes that are those of a value, `Blank`, `PadCells`, `PadsIn`, `Pads`, `fit_of_nothing_is_uninitialized`, `fit_past_left_fits_right`, `take_of_sum_is_two_takes`, `exact_windows_join`, `exact_window_then_blank_is_exact`, `exact_window_holds_at_equal_bounds`, `part_and_blank_fill_room`, `cells_are_exact_window`, `niche_value_is_exact_window`, `value_is_exact_window`, `read_and_padded_bytes_are_serialize` and `read_and_padded_bytes_are_to_bytes`; `bytes_of`, `value_at`, `value_at_of_bytes_is_itself`, `bytes_of_value_at_is_itself`, `address_of_bytes_is_address`, `bytes_keep_alignment`; the four moves of the checker `as_bytes`, `as_full_bytes`, `as_value` and `as_uninitialized`; `copy_bytes`, `numbers`, `length_of_numbers_is_length`; the steps of a proof of `Valid`, `from_numbers`, `bytes_from_numbers`, `address_as`, `address_as_number`, `address_as_pieces`, `take_commutes_with_numbers`, `slice_commutes_with_numbers`, `numbers_read_as_integer`, `numbers_at_read_as_integer`, `number_at`, `number_at_reads_as_byte`, `pieces_of_retyped_address_are_same`, `retyped_address_is_bounded` and `retyped_smaller_address_keeps_bound`; `freeze_bytes`, `Plain`; an array of a `Plain` type, `same_bytes_hold_for_shorter_count`, `same_bytes_hold_past_prefix`, `same_bytes_hold_at_equal_bounds`, `cells_read_alike_from_same_bytes`, `room_splits_at_middle`, `start_plus_gap_is_end`, `part_fits_in_rest_of_room`, `rest_of_room_splits_at_part`, `part_ending_inside_starts_inside`, `end_is_start_plus_gap`, `offset_moves_past_sum`, `niche_value_reads_alike_from_same_bytes`, `value_reads_alike_from_same_bytes`, `rep_cells_keeps_length`, `first_window_fits_room`, `regrouped_windows_fit_room`, `window_fits_in_rest_of_list`, `equal_gives_at_most`, `numbers_read_as_cells`, `when_sized`, `when_sized_of_yes_is_yes`, `array_of_whole_is_whole`, `all_cells_fit_room`, `read_cells_make_valid_array` and `array_of_plain_is_plain`; `Unaligned`, `unaligned_size_is_size`, `unaligned_alignment_is_one`, `pack`, `unpack`, `unpack_pack`, `pack_unpack`, `packing_keeps_bytes`, `every_address_is_aligned_for_unaligned` (sections 2.10, 3.5 and 4.6) |
| `device.lus` | `Device`, `read`, `write`; the moves of the checker `split_device`, `join_device`, `cut_device`, `mend_device`, `as_cell_device` and `as_array_device`, which are definitions (sections 4.2 and 4.6) |
| `linked_list.lus` | a doubly linked list of `u64`: `LinkedList`, with its allocator and its instance in its type, and `empty`, `deallocate`, `push_front`, `pop_front`, `push_back` and `pop_back`. `previous` and `next` are plain addresses, an `Option(Pointer(Node))` each. The access and the token of the allocator of every node are in a list that the header holds `tracked`, so the header is two words and a node three |
| `mutex.lus` | a mutex over a flag and a cell. The flag is an atomic cell whose rule makes 0 `.Open` and every other value `.Held`. Its `Cell` is in an `.Atomic` invariant, with what the mutex protects, a token of some type `P`, under the view of the write of 0, while the mutex is free, and a ticket while it is taken. `issued(tickets)`, the `Law` of the tickets, a counter at or below `tickets`; `Tickets(book, tickets, count)`, a `Token` of `count` tickets; `rule`, the rule of the flag; `Guarded`, what a state of the flag guards; `Inside`, the content of the invariant; `Guard`, the `Turn` of the flag with the `In` of the write that took the mutex; `make`, which takes the number of tickets and gives them all; `lock`, a compare and exchange at `.Acquire` in a loop, which takes a ticket and the thread's `Blocking` and gives the `P`, the guard and the `Blocking`; `unlock`, which takes the guard and the `P`, gives the ticket back, and is a store at `.Release`; `cancel`, which takes the whole `Stake`, the whole `Seen` and every ticket, and gives the access to the flag back, with `Equal(state, 0)` and the `P` (section 4.10) |
| `arc.lus` | `Arc`, a shared handle over a block of a count and a value. The count is an atomic cell whose value 0 is `.Final` and whose every other value is `.Open`, in an `.Atomic` invariant with the count of the handles in ghost state. A handle holds a part of the `Stake`, of the `Seen` of the count, of the access to the value and of the `Allocation`, so the value is objective and `new`, `clone` and `drop` owe `Objective(T)` (section 3.8). `new`; `clone`, a load at `.Relaxed`, then a compare and exchange at `.Relaxed` in a loop with a checked add, which gives `.None` where the count is full; `get`; `drop`, a subtract at `.Release`, and on the last handle a fence at `.Acquire`, a `cancel`, an `unshare` and a `deallocate` (section 4.10) |

`hello.lus` in `examples/` is a `main` that prints two lines. `heap.lus`
opens the heap, and makes and frees a `ArrayList`. `binary_search.lus` is binary search
over an array behind an address, generic in `T` with a `DecidableOrder` as a
key, next to `binary_search.c`, the same program in C copied unchanged from
Rosetta Code. The C file is what the compiled loop is measured against.

| Program | What it shows |
|---|---|
| `widths.lus` | one use of each integer type, of each operator and of each conversion (sections 2.11 and 2.12) |
| `floating.lus` | one use of each operation on floats, with proofs that rest on what `to_bits`, `from_bits`, `absolute`, `copy_sign` and `less` give, and several on literals (section 2.11) |
| `error.lus` | the error bound of a sum, Sterbenz's exact difference and the one rounding of a fused multiply-add, proved of floats the program reads, with the lemmas of `rounding.lus` (section 2.11) |
| `lanes.lus` | one use of each operation on vectors, with proofs that rest on one lane: of a splat, of a sum in either order by `vector_injective`, of a reduction, of a mask, of a vector literal, of a sum with a vector constant, of a shuffle, of a load from an array, of a store loaded again by `vector_injective`, and of the counts that `shift_left` and `shift_right` owe; aligned loads and stores where a test of the address allows them (section 2.10) |
| `counter.lus` | a counter in a cell of static memory (section 2.2) |
| `table.lus` | a table that the checker builds, read from two functions (section 2.15) |
| `exposed.lus` | an address that goes through a number and comes back (section 2.10) |
| `tagged.lus` | a tag in the low bit of an address, proved free (section 2.10) |
| `words.lus` | a `u64` read as eight bytes, and read as a `u64` again (section 2.10) |
| `files.lus` | C's files, through two declared functions (below) |
| `two_halves_sum_to_whole.lus` | the two halves of an array, summed by `main` and by a thread it makes, and by `main` alone where `spawn` gives the state back; a sum that does not fit stops the program from the thread that finds it (section 4.2) |
| `flag.lus` | a flag that one thread sets when it ends, and that another waits for (section 4.10) |
| `mutex_counter.lus` | two threads that add one to a counter, under a mutex with a ticket for each; main, with both tickets back, ends the mutex with no test (section 4.10) |
| `arc_shared.lus` | one value, shared by four threads through an `Arc` (section 4.10) |
| `slots.lus` | a table of slots held through a map in ghost state, whose capacity is a parameter of its `Law`, and a setting agreed on (section 4.9) |

The pattern for machine operations is always the same: a proof of "no
overflow" as an erased argument, and a tuple result carrying the equality
with the mathematical operation. Where the proof is not available, a checked
variant returns a `Result`, whose `.Error` carries the refutation. The
externs of `machine.lus` are generic in the sign and the width of their
operands, which are keys (section 2.15): each is declared once, finds its
keys from the type of an operand, and is lowered per sign and width
(section 5).

The pattern for memory is in sections 2.10, 4.2 and 4.6: an address, the
access to its cell, and the `Allocation` that frees it. A program that uses C's
files declares an opaque type, held behind a `Pointer`, and the token that
closes it:

```lus
(Pointer, Access) = std.memory;
(Event, Host, Text) = std.effects;

external File: ghost Type;
external Open: function (file: Pointer(File)) -> tracked Type;

external fopen: function (
    done: List(Event),
    host: Host(done),
    path: Pointer(Text),
    path_bytes: ghost Text,
    path_read: Access(path, path_bytes, part = _),
    mode: Pointer(Text),
    mode_bytes: ghost Text,
    mode_read: Access(mode, mode_bytes, part = _),
) -> (host: Host(append(_, done)), path_read, mode_read, made: Option((file: Pointer(File), open: Open(file))));

external fclose: function (done: List(Event), host: Host(done), file: Pointer(File), open: Open(file))
    -> (host: Host(append(_, done)), status: i32);
```

`File` is a `ghost Type`: the program handles none of its bytes, and holds no
access to it. `Open(file)` is the right to close the file, and `fclose`
takes it, so a file is closed once and a file left open is the usage error
of 1.1. In C the two are `FILE *fopen(constant char *, constant char *)` and `integer
fclose(FILE *)`: the tokens are absent, and `made` is one word (section 5).

`errno` is a cell of the thread, whose address a function of the system
gives, `__error` on macOS and `__errno_location` on Linux. Each is declared
under its symbol, `target` picks the machine's, and the cell is read as any
cell is. The read takes the `Host` the failing call gave back, so no effect
comes between the two, and nothing else runs there: the language calls
nothing it was not asked to. A declared tracked function ends the access:
the cell stays the thread's.

```lus
(Event, Host) = std.effects;
(Pointer, Access, read) = std.memory;
(target) = std.target;

external error_cell_of_macos: function (done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), at: Pointer(i32), number: ghost i32, access: Access(at, .Initialized(number))) = "__error";
external error_cell_of_linux: function (done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), at: Pointer(i32), number: ghost i32, access: Access(at, .Initialized(number))) =
    "__errno_location";
external error_cell_done: tracked function (at: Pointer(i32), number: ghost i32, access: Access(at, .Initialized(number)));

error_number = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done)), number: i32) {
    (at) = match target {
        .Arm64Apple { error_cell_of_macos() }
        .X86_64Linux { error_cell_of_linux() }
    };
    (got) = read(at);
    error_cell_done(at);
    (number = got)
};
```

A `match` on `target` is the branch of the machine (section 5), so a
program calls one of the two, and the other is no symbol it links.

**The system.** `system.lus` declares the C functions of the system it
uses, `open`, `read`, `write`, `close`, `fstat`, `clock_gettime`,
`nanosleep`, `getenv`, `socket`, `setsockopt`, `bind`, `listen`, `accept`,
`connect`, `getsockname`, `send`, `receive` and `poll`, under their C names
and not `public`; what it exports is named in full words. A record that C
fills whole where it succeeds, the `struct stat` of `fstat`, the `timespec`
of `clock_gettime` and the `sockaddr_in` of `accept` and `getsockname`,
goes in as an empty cell from `alloca`, and the extern gives its cells back
with a fact that they are full where the call succeeded. Each call takes the
`Host` and gives it back with what it did in front (section 4.2). `read`
writes its event in its type, `Host(.Prepend(.Read(descriptor, fresh), done))`
with `fresh` the bytes it read, and every other call gives `Host(append(_,
done))`. A call that fails gives `.Error` of an `Error`,
the `errno` it left read by `last_os_error` with the `Host` it gave back.
`Error` has one constructor for each code it names, and `.Other(number)`;
`number_of` and `error_of` go between a name and its number on the
machine. The library declares no C function that formats: a number or a
value is written as text by a function of the language.

A file and a socket are a `Descriptor` with an `Open(file, waits)`: the
right to use it, which `close_descriptor` takes, at the mode the call that
opened it set. `Waits` says how a read or a write of it waits: `.Never` on
no other party, as a regular file, whose read takes the time the disk takes;
`.Blocking` until a peer acts, the other end of a socket, a pipe or a
terminal, which may never act; `.NonBlocking` not at all, failing with
`.WouldBlock` where it would wait. A call on a descriptor asks, beside its
`Open`, `May(waits)`: the `Blocking` of `effects.lus` at `.Blocking` and
`Unit` otherwise. A wait of `milliseconds` asks `Forever(milliseconds)`:
`Blocking` where it is `-1`, with no bound, and `Unit` where the clock ends
it. Each comes back.

```
public Waits = ghost type { public Never, public Blocking, public NonBlocking };
public Open = tracked type (file: Descriptor, waits: Waits) { Open };
public Opened = type (waits: Waits) { public Opened(file: Descriptor, open: Open(file, waits)) };
public Accepted = type (waits: Waits) {
    public Accepted(file: Descriptor, open: Open(file, waits), peer: Endpoint),
};
public Stopped = type { public Failed(error: Error), public Cancelled, public TimedOut };
public May = function (waits: Waits) -> tracked Type {
    match waits {
        .Never { Unit }
        .Blocking { Blocking }
        .NonBlocking { Unit }
    }
};
public Forever = function (milliseconds: i32) -> tracked Type {
    match milliseconds < 0 {
        .Yes { Blocking }
        .No { Unit }
    }
};
```

`open_file`, `connect_tcp` and `listen_tcp` give an `Opened(waits)`, the
descriptor with its `Open` at the mode the call set, and
`accept_connection` an `Accepted(waits)`, which holds the peer's
`Endpoint` too. `open_file` and `connect_tcp` open at `.Blocking`.
`socket_tcp`, `listen_tcp` and `accept_connection` take the mode of the
socket they give, `mode`, a `constant` binder, since `Waits` is erased: a call
writes `mode = .NonBlocking`. A socket waits on a peer, so its mode is
never `.Never`: each takes `OnPeer(mode)`, `Empty` at `.Never` and `Unit`
otherwise, which the checker finds. `accept_connection` gives the connection
at `mode`, whatever the listener's: on Linux `accept4` sets it, and on
macOS `fcntl` sets it after, always, since there `accept` passes the
listener's mode on. On Linux every socket the library makes is closed on
`exec`. `socket_tcp` gives a socket for a `.Connect` request of
`driver.lus`, and the `.Accept` request gives an `Accepted(.NonBlocking)`,
so the connection is the descriptor of the next request.
`set_nonblocking` takes an `Open` at any mode and gives it back at
`.NonBlocking`, or at its old mode with the `Error` where the system
refuses; the flag belongs to the open file, so every descriptor that
shares it is changed. `shutdown_write` ends the sending half of a socket
and keeps the reading one: a peer that has sent all it will says so and
still reads the answer. `wait_until(file, interest, until)` waits in `poll`
until the descriptor is ready for what `Interest` says, `.Readable` or
`.Writable`, or until the monotonic clock reaches `until`, and `never` waits
with no end; a peer may never act, so it asks `Blocking`. It is how
`inline` performs a request with a deadline (section 4.11).
A read, a write, a status and a wait take the `Open` and give it back. A
request of `driver.lus` that gives no value gives a `Stopped`: the error of
the system, `.Cancelled` where the task was stopped, or `.TimedOut` where
the request reached its deadline (section 4.11). A buffer is a
`Pointer(Array(u8, n))` with `size: u64` and `Equal(natural(size), n)`. `read_bytes`
and `receive_bytes` take the whole access to a buffer that is `Filled`,
and give it back at some content `after` with `Filled(after)`, the bytes
that came, `fresh`, with `NaturalLessOrEqual(length(fresh), n)` and `Equal(take(length(fresh),
after), contents(fresh))`, and on `.Ok` a `Came(fresh)` whose `count` is
`length(fresh)`. `write_bytes` and `send_bytes` read the first `count`
cells of a `Filled` buffer through any part of its access, and on `.Ok`
give a `Wrote(count)`, whose `written` is at most `count`. The two pairs
have one shape.

**Time.** A time is a `u64` of nanoseconds on a clock: `Instant` and
`Duration` are names of `u64`, a point and a length, for the signatures
that read them. `now(clock)` reads `.Monotonic`, which never goes back, or
`.Calendar`, the time since 1970, which the system may set back; a time
no `u64` holds, a date before 1970, is `.Error`. A deadline of
`driver.lus` is an `Instant` of the monotonic clock. `never` is the largest `u64`, the deadline of a wait that
has none; 584 years of nanoseconds fit below it. `after(now, duration)`
is the `Instant` a `Duration` after another, `never` where the sum does not
fit, and `elapsed(earlier, later)` the `Duration` between two, `.None`
where `later` is before `earlier`. `sleep(duration)` sleeps on the thread
for a `Duration`, and `sleep_until(until)` until the monotonic clock
reaches `until`. The clock ends either wait, so neither asks `Blocking`. A
signal that wakes one early ends it: `sleep` gives `Woken`, the error and
the time left, and `sleep_until` gives `.Interrupted`, and the same call
with the same `until` waits for the rest. A deadline becomes the two fields
of a `timespec` only at the call of the system, by a division by a
constant.

**`io.lus`.** `read_exact` reads until a buffer is full, `write_all`
writes until the first `count` bytes are sent, and `read_line` reads until
a `delimiter`, each a loop of requests under one bound. Each returns its
progress beside its `Result`, the count done, the buffer and its access and
the `Open`, in every outcome: a stop or a deadline in the middle leaves the
count that went, so no byte is lost and the caller goes on from there. A
loop ends with `.Ok`, or with a `Short`:

```
public Short = type { public Closed, public Full, public Stopped(why: Stopped) };
```

`.Closed` is a call that moved no byte of a count that is not zero, the
end of the stream or a write of none; `.Full` a buffer full with no
delimiter; `.Stopped` a request that was stopped or reached its deadline.
`read_line` starts from the `held` bytes a read before left in the buffer,
scans only the new ones, and leaves the bytes after the line in the buffer,
up to the count it gives, for the next. Each turn of the loops moves the
count up or leaves, so they end by a measure the checker finds (section
2.14).

`environment_variable` gives a `Variable` whose value is `Frozen`, read as
a literal is (section 4.6). A send to a socket whose peer is gone is
`.BrokenPipe`: the program does not stop on `SIGPIPE`.

**Streams.** `stream.lus` is the trait `Stream(T)` of section 4.7, with
three instances: `of_file`, whose `read` and `write` are `read_bytes` and
`write_bytes`; `of_socket`, whose are `receive_bytes` and `send_bytes`;
and `of_memory`, over an array the program owns. The types of `read` and
`write` are those of `read_bytes` and `write_bytes`, with the handle and
its token in the place of `file` and `open`, so what they give is stated
once, in the trait. The trait is generic in the mode of waiting: a file
and a socket are used at the mode they were opened at. `write_all` and
`copy` take the mode of each stream as a key, as they take the instance:
a loop holds what the mode asks, which has a layout only where the mode
is known (section 5). `flush` sends the bytes a stream keeps; none of the
three keeps any, and theirs gives `.Ok`. A stream is not closed through
the trait: a file is closed by `close_descriptor`, and an array is given
back by `release`.

A `Memory` is the size of an array, its address, and the address of a
`Span`, a cell of two places in the array: `start`, where a read takes
bytes, and `end`, where a write puts them. `hold` makes its `Held`, the
right to use it, of the access to the `Span`, with `start` at most `end`
and `end` at most the size, and of the whole access to the array, every
cell full; `release` gives them back. A `Held` is at `.Never`, the mode
of a regular file: its operations wait on no other party. A read takes
the bytes from `start` on, up to `end` and as many as the buffer holds,
and none where `start` is
`end`: the end of the stream. A write puts what fits from `end` on, and
where nothing fits it is `.NoSpaceLeft`. Nothing moves the bytes back to
the front.

`write_all` writes the first `count` cells of a buffer in as many writes
as the stream takes, and gives `written`, at most `count`, and a `Result`
whose `.Ok` holds `Equal(natural(written), natural(count))`. A write that takes no
byte of what is left is `.NoSpaceLeft`. `copy` moves bytes from one stream
to another through a buffer the program gives, at most `limit` of them:
each turn reads into the front of the buffer, by `slice`, at most what the
limit leaves, and gives what came to `write_all`. So the bytes left under
the limit go down at every turn, and the copy ends. It gives `moved`, with
`NaturalLessOrEqual(natural(moved), natural(limit))`, where it fails too, and `.ReadFailed` or
`.WriteFailed` of the `Error` that stopped it. It does not flush. Each is
compiled once per instance, or pair of instances, and every call in it is
direct.

## 7. References

Theory the core follows:

- Atkey, *The Syntax and Semantics of Quantitative Type Theory*, LICS 2018.
  Semiring on binders; types in the erased fragment.
- McBride, *I Got Plenty o' Nuttin'*, 2016. Origin of `{0, 1, w}`.
- Brady, *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021. QTT as
  the core of a real language; resources without linear types.
- Theocharis and Brady, *Type Theory With Erasure*, 2026. Erased universe,
  match on erased data only in erased positions, non-interference theorem.
  Rule 5 of section 1.3 is not covered by it.
- Letouzey, *Extraction in Coq: An Overview*, CiE 2008. Singleton
  elimination: a match on a proof whose type has one constructor with only
  proof fields extracts to its branch. This is rule 5.
- Krishnaswami, Pradic and Benton, *Integrating Linear and Dependent Types*,
  POPL 2015. A type mentions specification terms only, which is what rule 6
  of section 1.3 keeps.
- Diaconescu, *Axiom of Choice and Complementation*, Proceedings of the
  AMS, 1975. Excluded middle from choice, as section 3.9 proves it.

- Nelson and Oppen, *Fast Decision Procedures Based on Congruence Closure*,
  JACM 1980. Section 3.2.
- Nieuwenhuis and Oliveras, *Proof-Producing Congruence Closure*, RTA 2005.
  How the closure of 3.2 gives back a proof.
- Pugh, *The Omega Test*, CACM 1992. A complete procedure for the
  inequalities of 3.1.
- Besson, *Fast Reflexive Arithmetic Tactics: the Linear Case and Beyond*,
  TYPES 2006. An untrusted search and a checked certificate, as in 3.1.
- Bursuc et al., *A benchmark for vericoding: formally verified program
  synthesis*, arXiv 2509.22908, 2025. The numbers in `rationale.md` 3.2.

Libraries the streams of section 6 follow:

- Rust, `std::io::Read` and `std::io::Write`:
  https://doc.rust-lang.org/std/io/trait.Read.html and
  https://doc.rust-lang.org/std/io/trait.Write.html; `std::io::copy`:
  https://doc.rust-lang.org/std/io/fn.copy.html; `Cursor`:
  https://github.com/rust-lang/rust/blob/1.90.0/library/std/src/io/cursor.rs.
- Zig 0.15, `std.Io.Reader` and `std.Io.Writer`:
  https://ziglang.org/download/0.15.1/release-notes.html, and
  https://github.com/ziglang/zig/blob/0.15.1/lib/std/Io/Reader.zig and
  https://github.com/ziglang/zig/blob/0.15.1/lib/std/Io/Writer.zig.

Systems the tokens come from:

- Lattuada et al., *Verus: Verifying Rust Programs using Linear Ghost
  Types*, OOPSLA 2023. `tracked`, the class of what is counted and is not in
  the program, and `PointsTo`, the token of a cell, which `Access` is here
  (sections 1.1 and 2.10).
- Xi, ATS. Views `T@L`, `array_v` as iterated separating conjunction.
- Boyland, *Checking Interference with Fractional Permissions*, SAS 2003.
  Many readers of one cell or one writer: a part of an access reads, and the
  whole one writes (section 2.10).
- Pulte, Makwana, Sewell, Memarian, Sewell and Krishnaswami, *CN: Verifying
  Systems C Code with Separation-Logic Refinement Types*, POPL 2023. A token
  found by its address, with no backtracking (section 4.6).
- Fromherz et al., *Steel: Proof-Oriented Programming in a Dependently Typed
  Concurrent Separation Logic*, ICFP 2021. The requests that one candidate
  answers are taken first (section 4.6).
- Jacobs et al., *VeriFast: A Powerful, Sound, Predictable, Fast Verifier
  for C and Java*, NFM 2011. The address as the input of a token, and a loop
  that frames what its invariant does not cite (sections 4.6 and 2.14).
- Müller, Schwerhoff and Summers, *Viper: A Verification Infrastructure for
  Permission-Based Reasoning*, VMCAI 2016. The frame of a loop, and what a
  `Trade` avoids (sections 2.14 and 4.9).
- Pottier and Protzenko, *Programming with Permissions in Mezzo*, ICFP 2013.
  A permission that comes back unless said otherwise, which section 2.5 does
  not take.
- Jung, Krebbers, Jourdan, Bizjak, Birkedal and Dreyer, *Iris from the
  Ground Up: A Modular Foundation for Higher-Order Concurrent Separation
  Logic*, JFP 2018. Ghost state as an algebra, invariants, and the part that
  is given up, which `Frozen` is (sections 4.6, 4.8 and 4.9).
- Dang, Jourdan, Kaiser and Dreyer, *RustBelt Meets Relaxed Memory*, POPL
  2020. iRC11, the logic of the memory orders: what a thread has seen, a
  token under the view of a write, and what a fence turns (section 4.10).
- gpfsl. iRC11 and its machine, ORC11, in Rocq: the atomic cell that section
  4.10 states the instructions of.
- Compass. Specifications of libraries under the memory orders, over iRC11
  (section 4.10).
- PulseCore. Invariants by level, with no later modality (sections 3.6 and
  4.8).
- VerusBelt. Where the rule of an open invariant has to be checked (section
  4.8).
- Protzenko et al., *Verified Low-Level Programming Embedded in F\**, ICFP
  2017. Specifications erased at extraction.
- Davies and Pfenning, *A Modal Analysis of Staged Computation*, JACM 2001,
  and Kovács, *Staged Compilation with Two-Level Type Theory*, ICFP 2022.
  `constant T` is a value of the earlier stage (section 2.15).
- Austral. Consumption rules and token sequencing without GC.
- Clean. `World` as uniqueness token.

## 8. Errors

What each error carries is part of the reference. Every error has a code
that never changes and is never used again. The first digit is the phase:
0 syntax, 1 names and modules, 2 types, 3 holes, 4 usage, 5 recursion,
6 layout, 7 the kernel. A code that starts with 9 says nothing about the
program: it is a limit of the compiler. The table lists every code. It
grows with the compiler, and the compiler has a test that reads it. A code
that is retired keeps its row, marked retired, with what it was.

An error writes a term so that it resolves where the error stands, and so
that a type it writes out to declare checks where it is copied: a name the
file binds from another module is written bare, a name of a module the file
binds to a name is written behind that name, `memory.Access`, and any other
name of another module is written behind the module's whole path,
`std.memory.Access`, which every file reaches through its root (section
2.9).

An error writes a term as the program writes it, in the one spelling
(section 2.12): a call that an operator stands for is written as the
operator, `i < n`, `x + y`, `a == b`, `a != b`, in `{ }` where what stands
around it would bind otherwise; `natural(x)` and `integer(x)` are written `x` where
the place reads `x` so; and a literal of `Integer` is written as its number.
A dump of the core, `lus dump core`, writes every call by its name.

| Code | Error | What it shows |
|---|---|---|
| LUS0001 | syntax error | The token that was found and the tokens that could come there. `(name)` in a value where no tuple type with a field `name` is expected is the grouping error under this code, "write `{ e }`": the checker reports it, where the expected type is known (section 2.13). |
| LUS0002 | a character that starts no token | The character. |
| LUS0003 | a string is not closed | The opening quote. A string ends on the line it starts on. |
| LUS0004 | an unknown escape in a string | The escape. |
| LUS0005 | a statement that is not allowed here | What the statement is, and whether this is the top level or a block. `public` in a pattern below the top level is one. So is a pattern binding at the top level whose value is no module: "bind a module, or take the value apart inside a body" (section 2.9). |
| LUS0006 | retired | Was "an import after a definition". There is no `import` (section 2.9). |
| LUS0007 | nesting is too deep | The place where the depth passes 256, and what counts as a level. |
| LUS1001 | retired | Was "a binding takes the name of a module". A module is a value, and a binding may hide one (section 2.9). |
| LUS1002 | a path from a root reaches no file | The path, the name that was not found, and the directory that was looked in: "`std` has no `array_list`". A path whose last name is a folder: "a path from a root ends in a file". A file that is there and cannot be read: the file and why. |
| LUS1003 | modules form a cycle | The modules along the cycle. |
| LUS1004 | unknown name | The name, where it was looked for, and up to three names that are close to it. `self` outside a function or a `loop`, and `Self` outside a `type`, are unknown there. So is a name of the library that a form of the language stands for, when the run does not have it: the extern of an operator and the fuel of a recursion (the prelude and `machine.lus`), `Pointer` of `memory.lus` for `.pointer` and a write through an index, `List` of the prelude for a list or array literal, and `cast` of the prelude for a token found by a proof of its argument (section 4.6). The error names the form in a note. |
| LUS1005 | a name is not pub | The name, its module, and where it is defined. A constructor that its type's module does not export, written where the type is expected: "`.ArrayList` is a constructor of `ArrayList` that `std.array_list` does not export: build it with a function of `std.array_list`". |
| LUS1006 | a forward declaration has no definition | The name. |
| LUS1007 | a name is defined twice | The name and the first definition. A name that one pattern binds twice: "give each variable its own name". |
| LUS1008 | retired | Was "a module is used as a value". A module is a value (section 2.9). |
| LUS1009 | a definition and its forward declaration disagree on pub | The declaration. |
| LUS1010 | a module or a root where a type or a value is asked | The path: "a module has no type: bind it, or reach a field"; "a root is the head of a path, not a value". |
| LUS1011 | a `public` signature mentions a private name | The `public` definition or constructor, and the private definition its type mentions: "`make` is `public` and its type mentions `Secret`, which is not". |
| LUS1012 | a label is never mentioned | The label, and the `function`, `type` or `loop` it names. `self` or `Self` names the innermost one. |
| LUS1013 | a root that is not a directory, two roots with one name, one directory under two names, or a name that is a file and a folder | The `--root` arguments, or the path. |
| LUS1014 | an unknown attribute | The name, and the attributes there are: `inline`, `noinline`, `cold`, `tagged` (section 2.2). |
| LUS1015 | an attribute that does not fit where it stands | The attribute, and why: it stands before what is not a definition of a `function` that runs, it takes no arguments, it is written twice, `inline` stands beside `noinline`, or the list `#[]` is empty; `tagged` stands before what is not the definition of a `type` that needs a tag, has no argument, has one that is not `u8`, `u16`, `u32` or `u64`, or has a width that does not hold the number of the last constructor. |
| LUS2001 | type mismatch | Both types in normal form, as they are written, implicit arguments left out, and the first argument where they differ. When the two would print the same, that argument by name on both sides: "expected `ArrayList(items, T = u64)`, found `ArrayList(items, T = Text)`". When section 3.4 was tried, the equation it could not prove, with what LUS3001 and LUS3002 show. When a scrutinee was abstracted, the entry of the context that stayed unrefined. A pattern of a shape no value of the type takes, an operand of an operator that is no integer, and a constructor whose written result is not the type it belongs to are the same error: what was found. A function whose trace its body finds, given where its events are asked (section 2.3): "write the trace in its signature". |
| LUS2002 | cannot infer | The expected type of the hole, the unknown that stayed open, and each equation that still waits on it. For a binder left out, "cannot infer `name`; write `name = ...`", with the hypotheses that each unify where several propositions do (section 2.3). A tuple whose fields give no type: "`one` and `two` hold the same value, which the type of `access` names", or "`bytes` holds an expression that a later field's type names", with the tuple type the fields would make, to declare (section 2.13). A loop whose every exit names a value bound inside it: "the loop's type is the type of an exit that names nothing bound inside the loop", with the type the first exit makes, to declare where the loop is bound (section 2.13). |
| LUS2003 | unreachable branch | The earlier branch that covers it. When no branch covers it and the indices rule the constructor out, the two indices that cannot be equal. When no constructor of the type fits there at all, that the `match` takes no branch. |
| LUS2004 | retired | Was "ambiguous constructor". A constructor is `.name` in the type the place expects, or `Type.name` (section 2.3). |
| LUS2005 | retired | Was "cannot decide whether a constructor fits". An index equation that no rule decides is a hypothesis of the branch (section 2.6). |
| LUS2006 | universe levels form a cycle | The definitions along the cycle, each with the use that put it there. |
| LUS2007 | retired | Was "a path on a permission whose stored value is not taken apart". There are no permissions (section 2.10). |
| LUS2008 | wrong number of arguments | The explicit parameters, by name, and how many arguments came. The same for the parameters of a lambda, the fields of a tuple value, the arguments of a `type` with parameters, and the fields a pattern takes by position. |
| LUS2009 | no binder of that name | The name, and the binders of what is called: "`name` is not a binder of `f`". In a pattern, the fields of the constructor or of the tuple: "`name` is not a field of `.Some`". A name that the binders of a lambda or the entries of a pattern give twice is the same error. |
| LUS2010 | a value that is not a function is called | Its type. |
| LUS2011 | a value has no such field | The type, and its fields when it has any, the closest first. A module shows its `public` names: "`memory` has no `Hepa`". A tuple pattern of one entry that names no field of the tuple shows the closest field. A step goes through an address, so `.dereference` before a field or an index is "write `p.x`: the step goes through the address", and `.dereference` on what is no `Pointer` is "`x` points to nothing". An index on a value with no cells: its type. In an erased position a path through an address names no content, and an index step is such a path: the content is named through the access. A field of a variant whose access states no constructor: "`p` holds a `Seat`, of several constructors: `match p` to reach a field" (section 2.10). |
| LUS2012 | a block has no value, and one is expected here | The block, the `;` or the binding it ends with, and the type that is expected. The fix is to drop the `;` of the last expression, or to add an expression. Where a tuple type of class `tracked` is expected a block with no value is accepted: no field of it is named, and its fields are found (section 2.7). |
| LUS2013 | a match on a value whose type has no constructors to look at | The type, and whether it is declared with `external`, or what it is when it is not a declared type: a function type, `Type`. A `match` on an address whose cell holds no `type`, or a `type` whose constructors refine an index: the type of the cell; or whose content holds a value that is no name, no path and no constructor: that value (section 2.6). |
| LUS2014 | a constructor has no branch | The constructors that fit and have none, each as the branch to write, with its fields named. A `match` on a tuple with no branch: a tuple has one. |
| LUS2015 | an integer literal does not fit | The literal, the integer type that is expected, and the lowest and the highest value it holds. |
| LUS2016 | an operator cannot be used here | The reason: an operator of the machine in a position that runs, where nothing binds it in front. In a type and in an erased argument an operator is a proposition, a function of a number, or its extern's call where it stands (section 2.12), and none of these is this error. |
| LUS2017 | a declaration writes bare `Type` | The declaration: "declare the class", `ghost Type`, `tracked Type`, `linear Type` or `free Type`. |
| LUS2018 | a prefix that does not fit, says nothing, or stands inside a larger type | The prefix, the type it stands on, and its class: `free Heap` and `linear Heap` do not fit, `tracked Heap`, `free u64` and `ghost Natural` say nothing, `tracked u64` says "write `ghost u64`", `Option(ghost Thread(R))` stands inside a larger type. So are `linear function` and `free function`, `ghost function` on a function that its result erases already, a binder of a type known to be used once in a `ghost function` that does not write `ghost`, `ghost` or `tracked` at the head of a result, a mark before `type` that a field used once does not allow, `constant` on a value form, on a term of class `ghost`, a proof or a `Natural`, or inside `constant`, `ghost` on a key, the type `constant T` anywhere but at the head of the type of a binder or of a result, and what is chosen at compile time anywhere but on a definition at the top level or a declared function: a key, a result `constant U`, or a `Type` or family binder of a function that runs, on a lambda, a local function or a function a definition gives back, but a result `constant U` on a local function a block binds by its name; such a local function that names a local of the scope: "`f` names `n`, a local of the scope: give `n` to it as a binder"; and a binder or a result in the program of a type that holds a function type with one (section 2.15). The type `constant T` on a key and at the head of a result stands on a type of any class: `-> constant Unit` is no error (section 2.15). The key of an async function after a parameter that is not one: "the key `T` of an async function stands after a parameter that is not one", fix "move `T` before the parameters that are not keys" (section 2.5). |
| LUS2019 | a class argument does not fit | The argument, its class, and the class the binder asks for: a `T: free Type` given a type that is not `free`, a `T: linear Type` given a type that is not in the program, a `P: tracked Type` given one that is. A binder written `linear` whose type at the call is not in the program: "`x` is written `linear`, so its type is in the program at each call" (section 1.2). For a `match` where a sort is expected, the branch whose class the sort does not hold (rule 2 of 1.3). The result type of an async function that is a token alone: "the result of an async function is a value its frame holds, and this type holds no value of the program", fix "give the token back beside a value, `-> (value: T, token: P)`, or keep it outside the task and give the task what it needs" (section 2.5). |
| LUS2020 | an entry is not written as the callee asks | The entry and the rule: "missing `name = ...`" for a binder that runs, "`base` comes before `count`", "`T` is erased; write it after `capacity`", "write `name`", "write `name = name`", "write `.Yes`", "`new` takes its arguments by name: write `capacity = 16`", "`natural_less_or_equal_is_transitive` takes its arguments by position". An entry that a call gives twice: "write it once". The fix of entries out of order writes them in order; of an entry by name for a positional binder, the entries with its value in its place; of `name = name`, `name`; of a bare name for an implicit binder, `name = name`; of `.Yes()`, `.Yes`. Each of these leaves the call checked as it is written. |
| LUS2021 | a hole in a runtime position | The hole, and the value unification gives: "write `head` here". A hole stands in an erased position only. A token is never a hole: the search finds it, or the call names it. |
| LUS2022 | a default on a binder the call cannot leave out | The binder and its type: "`u64` runs; a value that runs is written at the call", `= _` included, or "`Access(...)` is a token; a token is found where the call stands, or written there" for `= e` on a token. The fix takes the default off. At a call, a default that does not fit there: the binder and its value. An implicit binder may have a default (section 2.3). |
| LUS2023 | a tuple type where a value is expected | The list: "a tuple value writes a field as `name = value`". |
| LUS2024 | an unknown constructor | The constructor, and the constructors of the type. Where a tuple type is expected, `.None` for one: a tuple type has no constructors. |
| LUS2025 | a constructor with nothing to give its type | The constructor: write `Type.name`, or declare the type of the binding. |
| LUS2026 | a catch-all that covers one constructor | The catch-all and the constructor: "`_` covers only `.None`; write `.None`", "`other` covers only `.Prepend`; write `.Prepend(_, _) as other`". |
| LUS2027 | a block has a value, and none is expected here | The expression, and the function or the branch that expects none. The fix is a `;`, or a `-> T` on the function. A binding of a call that has no value: the call, which "has no value". |
| LUS2028 | a closed computation without `constant` | The subterm: "`crc_step(crc = 255)` depends on nothing: write `constant crc_step(crc = 255)` for the checker to compute it, or give it an input". |
| LUS2029 | a `constant` is stuck | The head that stopped it, and what it is: "stuck at `input`, a parameter", "stuck at `puts`, an extern with no equation", "stuck at `spin`, which may not end", "stuck at `machine_integer_quotient`, whose divisor is zero": an operation whose operands do not meet what it owes. It is the one error of such an operation: its hole is not reported (section 2.15). The value of a top-level definition is computed by the checker, and one that is stuck is this error: "call it from a function" (section 2.2). So is a call of `memory.static` that is not the value of a top-level definition: "stuck at `static`". |
| LUS2030 | a key or a constant given a term that is not closed | The key and the variable of the program the term mentions: "`n` is a key: give it a constant". For an instance, the instances of that type in scope: "`ord` is a key: give it an instance, `ord = ord.of_u64`". For a binding of type `constant T`, the binding: "`k` is a constant: give it a closed value". |
| LUS2031 | a declared value that nothing can give | The declaration or the definition, and its type. A declared or top-level value of class `linear` or `tracked`: each mention would be a fresh value used once, from nothing; a module that hands out a resource writes a function. A declared value of class `free` whose type is no `Pointer(T)`: each mention would be a load from a symbol; "declare its address". A declared value of type `Empty`: it would prove anything (section 2.2). |
| LUS2032 | a binding takes a name already in scope | The name and where it was bound: "`x` already exists: write `mutable x = e`". There is no shadowing (section 2.7). |
| LUS2033 | a function the checker runs has a binder in the program that is not `constant` | The function and the binder: "`f` runs in the checker: write `x: constant u64`" (section 2.15). |
| LUS2034 | a write to a constant, or a call the checker runs, on a path that depends on the input | The write or the call, and the `match` on a value of the program or the loop that runs around it (section 2.15). |
| LUS2035 | a computed value that cannot reach runtime code | The value and what it holds: a token or an address of the checker's memory, in a value that code that runs receives or outside what the checker runs (section 2.15). |
| LUS2036 | a tuple value where a type is expected | The list: "a tuple type names its fields: `(a: u64, b: u64)`" (section 2.13). A bare entry of a result that names no parameter is the same error: the entry, and the parameters (section 2.1). |
| LUS2037 | a parameter and a field of a type share a name | The `type`, the parameter or the index, and the field. A parameter left out is reached by its name, as a field is, and so is an index (section 2.4). |
| LUS2038 | `.pointer` or an index on what is no place | The expression: "keep the value in a variable first". A place is a variable held at `linear` or `free`, a field or an element of a place, or the `.dereference` of an address. An index step reaches its element through the address of the array, so `f(x)[i]` is this error as `f(x).pointer` is (section 2.10). |
| LUS2039 | a part written with a zero | The literal: in `m/n` neither number is zero (section 2.11). |
| LUS2040 | a write to a top-level definition | The name: "`limit` is a top-level definition, and nothing writes it: bind a local, `limit_now = limit;`" (section 2.7). |
| LUS2041 | a mention of `main` | Where `main` is named: a call of it, `self` inside it, or its name as a value or in a type. Nothing names `main` but its definition (section 4.2). |
| LUS2042 | a `match` on an `Exited` | The scrutinee: "an `Exited` is never taken apart: give it back, in the result of the function, up to `main`" (section 4.2). |
| LUS2043 | an `await` where no async body stops | One text for each cause, with the line of the `await`, then why and the fix as code: outside an async function, "`await` outside an async function: `name` is not `async`", fix "write `name = async function (...) -> T { ... }`, or await in an async function that calls it"; inside an expression, "the task stops here, and what is evaluated before it would be kept with no name", fix "bind it first: `x = e.await;` in front of the statement, and read `x` where the `await` stood"; in a lambda or a local function, "a lambda is a code address with no state of its own, so it cannot stop", fix "await before the lambda and pass the value in"; in the start value of a loop's state, "the loop has not begun, so no turn of it can stop", fix "bind it before the loop: `first = e.await; loop (x: T = first) { ... }`"; an async function that awaits itself, "`ping` awaits itself, through `pong`: its frame would hold a slot for its own frame, which has no size", fix "write the recursion as a loop over an explicit stack of the work left" (section 2.5). A part of the function not checked because another part failed is not listed, and a failed build of the parts is reported once. |
| LUS2044 | what lives across an `await` cannot be kept | One text for each cause, naming the value, the field and the line of the `await`, once, then why and the fix: a token in a field that nothing after the `await` names, "`held` cannot live across this `await`: its field `held.listen` is a token that nothing after it names", fix "name `held` after the `await`, which keeps it whole, or take it apart before it"; a value whose type names what the driver gives, "`same` cannot live across this `await`: its type names `done`, which the driver gives again at each step", fix "use `same` before the `await`, or make it again after it from what the driver gives there"; a request that names it, "this request names `host`, which the driver gives the step again where it resumes"; code after a loop that awaits that names what the loop binds, "the code after the loop at line 6 names `count`, which the loop binds", fix "give the `count` of the loop another name"; a request that names a fact a pattern left out, "this request names the `proof` that `.Yes` leaves out at line 18, which has no name", fix "name it where it is bound, `.Yes(proof = below) = i < n`, and leave the argument that reads it out" (section 2.5). |
| LUS2045 | data taken out of a proof | The proposition, and what was taken out of it: "this `match` on a proof of `Reach(a, b)` gives a `Natural`: which constructor proved a proposition is no data, so it gives a proposition or refutes", and "this reads data out of a proof of `Holds(xs)`: only a field that is a proposition is read". The fix is a `ghost type` for the data (rule 4 of 1.3). |
| LUS2046 | a second spelling of what an operator, a name or the table writes | What to write and why: "write `a + b`: `+` is the spelling of `natural_sum(a, b)`", "write `a < b`: `<` is the spelling of `Less(a, b)` at `u64`", "write `a < b`: `decide(Less(a, b))` is what `<` decides", "write `i`: `<` reads `i` by `natural`", "write `capacity`: where a `Natural` is expected, `capacity` is read by `natural`", "leave `decidable_order` out: the table gives `u64` that instance", "write `order.Less(a, b)`: the instance is passed, and its field is the relation", "write `Less`: this lambda is `Less` at `u64`", the text that replaces the call, the argument or the lambda, grouped in `{ }` where what stands around it would bind otherwise (sections 2.12, 4.7). The definition is checked as the name says, so every one is reported. |
| LUS2047 | a field of a proposition is not objective | The constructor, the field and its type, and the part of the type that is not objective, with what to write: declare the type a `ghost type`, or state the fact about the view value and hold the `In(v)` beside it, out of the proposition (section 1.3, rule 4). For a field whose type is a type parameter, the fix is the parameter `objective: Objective(T) = _` on the former, which a call leaves out (section 2.3). |
| LUS2050 | a `match` on a quotient whose type depends on the class | The `match`: its type at two related values is two types, so no proof can say that the two values give one (section 2.6). |
| LUS2051 | a lemma that states a rule is no rule of computation | The lemma, and why: its left side is no pattern over every parameter, its right side is not below its left side in the order of the rules, it overlaps another rule, named, or a pair it makes with a definition does not convert (section 1.5). |
| LUS2052 | an entry that leaving out gives as well | The binder: "`name` is what the checker finds here: leave it out" for a binder declared `= _`, "`name` is given its default: leave it out", "`name = _` asks what leaving it out asks". The checker tells it by checking the call again without the entry. The fix takes the entry out. A call inside one that has this error asks it again once that one is fixed (section 2.3). |
| LUS2053 | `= _` on a binder that nothing finds | The binder: no later binder and no result fixes it where unification inverts, and it is no proof, token or key the checker finds. The fix takes `= _` off (section 2.3). |
| LUS2054 | a binder left out whose declaration writes no `= _` | The binders a call or a lambda leaves out that it writes and that do not run. The call is checked as if each were `= _`. The fix writes `= _` at each declaration, in whatever file it stands (section 2.3). |
| LUS3001 | an arithmetic hole fails | The goal in normal form, the hypotheses that were read, by name, or by origin when they have none ("the proof of `i < n` bound by `_` at line N", the equation of a branch), and the counterexample: a number for each atom. A goal that is a function type to a proposition is decided under its parameters, and is shown as it was asked, with no parameter among the hypotheses: `NotZero(b)`, not the `Empty` left under them. A goal that 3.1 does not read as arithmetic: the goal and why. A `Lexicographic` that goes down by neither case: the counterexample of each (section 2.8). A list given as the content of an array: its length and the length the array owes. |
| LUS3002 | an equality hole fails | The two normal forms, the first place where they differ, and the hypotheses that were read, by name or by origin. When the place is an argument that something depends on (section 3.2), the message says so. For a request that fixes the content of an access: the content that is asked and the content of the access found, or the field of a record asked whole whose cell holds another value (section 4.6). A `Not` of an equality that congruence closure proves no difference of: the note that a lemma proves it. |
| LUS3003 | `NoSize` fails | The field that has a size, the two constructors whose results unify or may unify, or that the layout of the type is not known where the hole stands. |
| LUS3004 | retired | Was "cannot infer the measure". A recursion that no rule proves to end is LUS5005. |
| LUS3005 | `Valid` or `Kept` fails | The type, and the byte that no rule reads: a byte that is `.Uninitialized` at an integer, a byte not known to be a number at an integer, a number at a `Pointer`, a tag of no constructor, or the field that keeps the type from being whole (section 3.5). Of `Kept`, the byte that is not the value's: a piece at an integer, and below part 1 a full byte at padding. Where the length is what fails, what LUS3001 shows of `Equal(length(bytes), size(T))`. Where the bound of an address is, the address and the type it is read at. Where a field of the proof is not proved, its type. |
| LUS3006 | the depth of a type is not below a level | The type, the level, and the `Mask` that the type reaches, with the field it stands in, and what LUS3001 shows of the `NaturalLess(bound, level)` that failed. Where a part of the type is not computed, a type variable or an application of a variable, that part: the fact `NaturalLess(depth(P), level)` of it in scope decides it. A level of `0` is above no depth (section 3.6). |
| LUS3007 | `Objective` fails | The type, the token or the fact in it that is not objective, and the field it stands in: "the content holds an `Access`: put it under `At`". Where a part of the type is not decided, a type variable or an application of a variable, that part, and the fact `Objective(P)` or, for a capture, `Capturable(P)` that would decide it (section 3.8). |
| LUS4001 | usage of `name` does not match its type | The path (`vector.buffer`), the class of its type, the count that was found, and the branch or exit where it differs, with its line. A token left at a `}` with nowhere to go: an `Allocation` is a leak, a `Thread` was not joined, a `Future` was never awaited or spawned, "`fut` is a future that was never awaited or spawned", why "calling an async function runs nothing; the work starts where the future is awaited or given to a driver", fix "`x = fut.await;`, or `driver.spawn(fut, ...)`", a `Child` was not joined, a `Group` was not closed, a `Stake` was neither cancelled nor made permanent, an `Exited` was not given back (section 4.2). `[e; n]` with `e` of class `linear`: `e` is used `n` times. A token given where a value has to exist (rule 6 of 1.3). |
| LUS4002 | an erased definition is used at runtime | The definition, and the first thing in it that only works erased. An erased or a tracked function used as a value in a position that runs: it has no address. `x = .Uninitialized;`: a value of an erased type in a position that runs. |
| LUS4003 | a runtime match on an erased value | The value, its type and the class it is held at, and the constructors that fit its type. In a function that runs, a value that is erased or held `tracked` is taken apart only where at most one constructor fits (rule 5 of 1.3). |
| LUS4004 | a lambda or a local function captures a runtime variable | The variable, held at `free`, `linear` or `tracked`, and where the lambda mentions it. What a lambda needs of the program goes in as explicit state (section 4.5). It is for a lambda that runs: a lambda where an erased value is expected only mentions the variables of the enclosing scope (section 2.5). |
| LUS4005 | a read of a cell that is not full | The path, and where it was emptied: "`x` is uninit since line 12, where it was moved". When the content is stuck, what it is stuck on. When the value it holds may have an empty cell in it, the part that is not written out, or the cell that is `.Uninitialized`, and the type that may hold an array (section 3.1). Where the type holds no array but its layout is stuck, that the layout is not known: `Filled` of it does not compute, and only a fact in scope gives it (sections 2.10, 3.1). A record asked whole one of whose fields is `.Uninitialized`: that field. A step inside a cell that is not known to be full: the content of the cell (section 4.6). |
| LUS4006 | a cell that cannot die | The cell and what it holds, at `}`, at `deallocate` or at a write: "`x` holds a `ArrayList`: it cannot be dropped", "cannot be freed". A cell of static memory at the `}` of `main` that holds a content of class `linear` or a token (section 4.2). A write over a full content of class `linear` would drop it the same way. |
| LUS4007 | retired | Was "a write that breaks a later field". A field may be written while the others stand: the whole is checked where it is asked (section 2.10). |
| LUS4008 | two addresses neither the same nor apart | Where no candidate is proved at the address that is asked: that address, the address of a candidate that is not proved apart from it, and the counterexample of 3.1: "I do not know that `p` is `q`: `p = 16`, `q = 24`". For a content split on two indices, the side that fails, with its counterexample (section 3.1). |
| LUS4009 | retired | Was "a lend at a call does not match the parameter". There are no lends: a call takes an address, and the access to its cell is a token (section 2.10). |
| LUS4010 | retired | Was "a reader is written, moved out of, or consumed". There are no readers: a part of an access reads (section 2.10). |
| LUS4011 | retired | Was "a `mutable` leaves with a content it did not promise". The content a cell is left with is in the access the function gives back (section 2.10). |
| LUS4012 | retired | Was "a cell is used while it is lent". A cell is used through its access, and an access that went away is LUS4018. |
| LUS4013 | retired | Was "a stack address or a lend of a local leaves its frame". The access to the cell of a local ends at its `}` (section 2.10): LUS4018 and LUS4019. |
| LUS4014 | retired | Was "`alloca` inside a loop body". The cell of an `alloca` ends at the `}` of its block, in a loop body at the end of each turn, so the frame does not grow (section 4.2). |
| LUS4015 | retired | Was "a lend of something that is not a cell of the right kind". `.pointer` of what is no place is LUS2038. |
| LUS4016 | a `mutable` writes a value of another layout | A write `mutable x = e` on a local with no address whose `e` has another layout than the local: the two types, "`U` has another layout than `T`, the type of the local" (section 2.10). |
| LUS4017 | retired | Was "a lend type names no cell where it must". There are no lend types (section 2.10). |
| LUS4018 | there is no access here | The request, and where the token went: "there is no access to `b` here: `read_b` went to `spawn` at line 12, and comes back at the `join`". An access to the cell of a local that the result asks: "it went to the `}` of `x`" (section 2.10). A token of any other type that no candidate answers is the same error. So are a read through an address and a second `deallocate`, after a `deallocate` (section 4.6). So is a record asked whole one of whose fields is not here, and a cell asked `.Uninitialized` that holds a value. |
| LUS4019 | an access is not whole | The address, the part that is asked, and where each part went: "`data` needs part 1: 1/2 is here, 1/2 went to `keep_half` at line 8". The cell of a local whose access is not whole at its `}`. A content that is cut below 1 and holds a token with no part, and a split by part of an access whose type does not split: "the content holds a `Prophecy`" (sections 2.10, 3.7 and 4.6). Any other token that has a part and is asked whole: `unshare` asks the whole `Seen` (section 4.10). An empty cell taken as its bytes, or empty bytes taken as the cell, below part 1 (section 4.6). |
| LUS4020 | several tokens answer a request | The request and the candidates that answer it. The call names the one it means: `access = mine`. |
| LUS4021 | a call that takes or gives a value used once stands where nothing is counted | The call, and where it stands: a type, a binding written `ghost`, an erased function, the value of a top-level definition (section 2.2). A call through a function value that is not known is the same, unless the value is held at `ghost`, or is a binder its function's type calls through, and its type neither takes nor gives a value used once. So is a call of an action that runs in the body of a tracked function (rule 6 of 1.3), and an action or a function value that is not known given to a binder the type of the callee calls through: "what is given to `k` holds an action, or a function value that is not known, and the type of the callee calls through `k`", and an action its type does not show given to a key (section 2.15). |
| LUS4022 | a value that holds tokens is opened outside its module | The request, the content it would open, and the module that sees its constructor: "the access to the buffer is inside a `ArrayList`, which only `array_list.lus` opens". A `tracked` value that the search would open or build outside the module of its constructor is the same error (section 4.6), and so is a path to a field of a record in a cell outside that module. So is a cut or a mend by field of a `Device` there (section 4.6). The message names the token it is about: "the access to `p`", or "the `Device` of `p`" for a `Device`. |
| LUS4023 | tokens differ where paths meet | The token, and the two paths with what each leaves: the branches of a `match`, or a `self` of a loop against its entry, or an exit against its entry for a captured token that the value of the loop does not take. "Carry it as a state" for a token that a loop changes, and for a local with no address from outside that its body rebinds. "Give it in the value of the branch" for a content that names what only a branch has (sections 2.6 and 2.14). |
| LUS4024 | more than one instruction while an atomic invariant is open | The statement, and where the `Opened` that is still held there was given: the `open` of the `.Atomic` or the `.Sequential` invariant, or the binder of an `Opened` that came in as a parameter. The statement is a second atomic instruction, a call that runs, a read or a write of a cell, the frame of a local cell, a `match` on a value in the program, or a loop. The count is one for every such `Opened` held, and a tracked call that takes one and gives one keeps it. A call that runs and takes or gives such an `Opened` is refused where it stands, and a function that runs with one among its binders or in its result where it is declared: at the binder, or at the function. An `Opened` whose kind is not forced follows the rule. A call of a tracked or an erased function, a constructor, `prophecy.resolve`, a statement on an erased or a tracked value, a binding with a pattern that one constructor fits, a list literal, `x.pointer` of a local and the address of a field are not refused. A machine operation in an argument of the instruction is a call that runs (section 4.8). |
| LUS4025 | a mask, an open invariant or a `Blocking` is stored | The type of a field of a `type` that mentions a `Mask`, an `Opened` or a `Blocking`. A hole of `NoMask(S)` that fails, as the one `spawn` owes of its state, `invariant.create` of its content and `trade.make` of its kept part: the type and where the one it mentions stands in it. A function type and the `Give` and the `Get` of a `Trade` mention none (section 4.8). |
| LUS4026 | an order that its instruction does not admit | The instruction, the order the call gives, and the orders the instruction admits (section 4.10): a load or the `failure` of a compare and exchange at `.Release` or `.AcquireRelease`, a store at `.Acquire` or `.AcquireRelease`, a fence at `.Relaxed`. An order that is a key of the function the call stands in is judged where that function is called. |
| LUS4028 | a lambda captures a fact that is not objective | The variable, where the lambda or the local function mentions it, whether `Objective` says no of its type or does not decide it, and the part of the type that is not objective, with the field it stands in. A captured variable whose type `Objective` refutes or does not decide, of any class, is an `In`, an `Acquires`, a `Releases`, or a type that holds one in a field: the lambda takes the fact as a binder, and its caller gives it. Where the type is a type variable of any sort, an application of a variable or a call that does not reduce, the fact `Objective(P)` in scope allows the capture (sections 2.5 and 3.8). A lambda of a `ghost function` type whose result is objective captures any of them, and is never this error (section 2.5). |
| LUS4029 | an instruction that a sequential invariant does not admit | The instruction, and where the `Opened` of the `.Sequential(cells)` invariant that is held there was given. The instruction is one that takes an order, "an instruction over a `Cell`", a `fence`, or an instruction over a sequential cell whose address is not one of `cells`: "`other` is not one of the cells of the invariant". Under such an `Opened` the one instruction is `sequential_load`, `sequential_store`, `sequential_compare_exchange` or `sequential_read_modify_write` at an address that `cells` lists (section 4.8). |
| LUS4030 | a write in an erased position to a local bound outside it | The write and the local: "`x` is bound outside this erased position, where nothing runs: write the change as a statement, `mutable x = ...;`" (section 2.7). |
| LUS5001 | recursion is not structural | The call. The message says to write a `fuel`, or to write a `loop`. |
| LUS5002 | a call to a loop is not in tail position | The call, and what runs after it. Inside a lambda, `self` is the loop: a label on the enclosing `function` reaches it. |
| LUS5003 | something that may not end is in an erased position | The `unbounded` loop it comes from. A tracked function that may not end is the same error: a tracked function ends (section 2.8). |
| LUS5004 | a type mentions itself where it is not strictly positive | The field, the occurrence, and the function type or the former that puts it there; for a call of a definition inside its own body, the definition and the parameter it does not use positively (section 2.4). |
| LUS5005 | cannot prove that it ends | What was tried: the parameters for structural recursion, then each measure of section 2.14 with the counterexample of the best one. And the two ways out: write a `fuel`, or `unbounded` on a loop. |
| LUS6001 | a `ghost function` written to run handles a value with a size | The parameter or result, and why its type has a size. |
| LUS6002 | a runtime binder has no layout | The binder in the program, or the step that lays the type out, and the erased value its type is stuck on, the length that runs, or that the type takes `2^64` bytes or more: "`Array(u64, natural(count))` has no layout here: `count` runs; allocate it". |
| LUS6003 | retired | Was "a recursive call needs a new lambda type at every turn". A lambda captures no runtime variable (section 2.5). |
| LUS6004 | a definition calls itself at a larger type | The call, and the two instances, with their `Type` arguments and keys: the one being built and the larger one it asks for. A chain of instances of one cycle that grows past 256 is the same error: that depth is a limit of the compiler. |
| LUS6005 | `main` has the wrong type | Its type, and the ones it may have: `function (host: Host(.Nil)) -> (host: Host(_))`, `-> Exited` or `-> Result((host: Host(_)), Exited)`. A file built with no `main`: "the file has no `main`", at the start of the file. |
| LUS6006 | an `external` symbol has two C types | The two declarations, or the two instances of one generic `external`, and the C types each gives the symbol. An erased function, a tracked function and an instruction of the backend's table are no symbols. |
| LUS6007 | retired | Was "a function value with captures is stored or returned". A function value is a code address (section 5). |
| LUS6008 | an instance erases a binder the generic body reads or matches on | The definition, the argument and the binder: "give `T` the class `free` or `linear`, or match on a type with a tag". |
| LUS6009 | a declared type in the program that the backend does not know | The declaration: a declared `free Type` or `linear Type` has to be in the backend's table. A token is declared `tracked Type`, and an opaque C type `ghost Type`, held behind a `Pointer` (section 2.2). Every run reports it, whether or not the program holds a value of the type. |
| LUS6010 | an array crosses to C by value | The call and the `external`: "pass its address, a `Pointer(Array(..))`, or put the array in a record". |
| LUS6011 | a code address crosses to C | The call and the `external`: "C calls with its own convention, and a function of the program has another". |
| LUS6012 | retired | Was "a float crosses to C". A float crosses where the C convention of the target puts it (section 5). |
| LUS6013 | a C function with `...` takes what C does not pass there | The call, the `external` and the binder: one after `...` narrower than 32 bits, "C promotes it to `int` before the call: write `u32` or `i32`"; an `f32`, "C promotes it to `double` before the call: write an `f64`, which `to_precision(x, precision = .Double)` makes of it with no rounding"; a struct, "pass its address"; a token or a value of no size, "put it before `...`"; nothing that crosses before `...`; a struct before it or as the result (section 5). |
| LUS6014 | a declared C function is used as a function value | The mention and the `external`: "call it, or wrap the call in a function of the program" (section 5). |
| LUS6015 | a vector crosses to C | The call and the `external`: "no vector crosses to C: pass the address of a cell that holds it". |
| LUS7001 | the kernel refuses a definition the checker accepted | The definition, the term the kernel stopped at, and why, in one sentence. The program is not wrong: this is a bug in the compiler, and the message says so and asks for the file. |
| LUS9001 | retired | Was "this compiler cannot check this yet". The compiler checks every form of the language. |
| LUS9002 | a term is too deep for the checker | The definition. The checker stops at a depth of 10,000 and never overflows its stack. It stops at 10,000,000 calls evaluated for one definition too: a function that calls itself twice at each step is not deep, and does not end in years. The depth of a type (section 3.6) is read through at most 256 formers nested and 10,000 in all, a `type` read again at the same parameters not counted. A definition the kernel cannot finish within its own limits of depth and steps is this error too, at the definition: no rule was broken, so it is no LUS7001. So is a request that the moves of one statement left unanswered at their limit of 64 (section 4.6): what the request would be with no move, and the note that says the limit was met. A hole of 3.1 or 3.2 that is not proved where a limit of its reading bit is this error too, at the hole: the goal, and a note for each limit (section 3.1). It shows no counterexample and no difference, since a limit never answers that a goal does not hold. The lowering stops at types nested 256 deep by value, and at a value of more than 4,096 leaves outside a cell: "keep it in a cell and pass its address". |
| LUS9003 | an error inside the compiler | The definition, and what the compiler found wrong in its own data: a type whose layout the checker and the backend give apart is one (section 5). It is a defect of the compiler. A hole of 3.1 that passes the compiler's budget of work is refused under this code too, at 100,000,000 facts read over the integers or 10,000,000 over the rationals: it says nothing about the program. |
| LUS9004 | retired | Was "`pointer constant` of this content has no emitter yet". `.pointer` of a constant is the address of its value in read-only static data, whatever the value (section 2.15). |
| LUS9005 | the evaluation of a `constant` was cut short | The `constant`, and the limit that stopped it: 10,000,000 steps, 2,000 calls nested that are not in tail position, 2^24 cells and elements in the checker's memory, or a depth of 10,000. |
| LUS9006 | a goal or a request taken apart or built more than eight times | The goal of a read, and the pairs of indices whose equality was not decided, the last one being the ninth (section 3.1); or the request, and the scrutinees its address is stuck on; or the request, and the builds nested in it, when they are more than eight (section 4.6). Eight is a limit of the compiler; a lemma, a test that decides the indices, or a `match` on a scrutinee removes a split, and a constructor written at the call removes a build. A fact of two tokens that a goal reads and that the checker could not state in front of the statement, where it writes at most 64 moves, is under this code too. |

A failed hole also says what asked for it: the program wrote `_`, an operator
left it (with the operator), a loop owes the decrease of its measure, or the
checker tried a cast of 3.4. A hole that a limit of the compiler kept from
reading a hypothesis or a value (section 3.1) is LUS9002, even where a cast
asked for it, and a note says which limit: "the fields of `v.a.b.c` were
not read: a path is read 3 fields deep", "the value `f(x)` could not be
brought to normal form, so the closure did not read it". The error of a request that the moves of one statement
left unanswered at their limit (section 4.6) has the note "the checker wrote
64 moves in front of this statement, the most it writes for one, and
stopped: a limit of the compiler".

**What a run reports.** Every syntax error of every file. A file with a
syntax error is not checked further, and neither is a module that reaches
it. In a module that is checked, each top-level definition gives at most one
error, the first one the checker meets in it. The checker reads the
definition in order, and then judges what needs all of it: the holes of
section 3, and the closed computations of section 2.15 (LUS2028). A cast
of section 3.4 that stands before an error is judged before that error is
reported, and the error of the cast is the one reported when it has one.
A value used no time (LUS4001) is met where its scope ends, though the
error stands where it is bound, so a use too many met before that end is
the error reported.
A definition that failed keeps its declared
type, so the ones that mention it are still checked. A `type` declares its
type with its parameters: one that failed after them keeps the type they
give, with no body and no constructor, and a constructor of it is unknown
(LUS2024). With no declared type they are not checked, and the run lists
them as not checked. A module that reaches
a file with a syntax error, a module that was not found, or a module on a
cycle, is listed the same way: `not checked: NAME (imports NAME)` in the
text form, where `imports` is the word the command prints for "reaches",
and an object `{"not_checked": NAME, "because": NAME}` after the errors in
the JSON form. A definition is `not checked: MODULE.NAME (mentions NAME)`,
with the first name it mentions that has no type, and the same object.
Errors come in the order of the modules, a module after the ones it reaches
and ties by path, and inside a module by position. The same source gives
the same bytes. The exit status is not zero when there is any error. The
kernel (LUS7001) runs only on a run with no other error: it checks the
program that would be compiled, and a run with an error compiles nothing.

**Structured form.** `lus check --format json` writes one JSON object for
each error, one on each line, with the same content as the text. Here it is
for the loop of 2.14 with `mid` written where `mid + 1` is, on one line in
the real output:

```
{"code": "LUS3001",
 "error": "an arithmetic hole fails",
 "file": "examples/binary_search.lus",
 "start": {"line": 125, "column": 27, "offset": 5624},
 "end": {"line": 125, "column": 51, "offset": 5648},
 "message": "the measure does not go down",
 "data": {"asked_by": "measure",
          "goal": "truncated_difference(upper, mid) < truncated_difference(upper, lower)",
          "hypotheses": ["upper_ok", "the proof of `lower < upper` bound by `.Yes` at line 113"],
          "counterexample": {"natural(lower)": "0", "natural(upper)": "1", "natural(mid)": "0"}},
 "notes": [],
 "edits": []}
```

Lines and columns start at 1, a column counts bytes, and `offset` counts
bytes from 0. `data` has one field for each thing the table lists for that
code. A number that may pass `2^53` is a string. `notes` are further
positions, each with `file`, `start`, `end` and `message`: the earlier branch,
the path that reaches a module, the `unbounded` loop.

**Fixes.** An error of spelling, a second way to write what the language
writes one way, carries its fix where one edit makes it the first way and
keeps what the program means: `edits`, each with `file`, `start`, `end`
and `replacement`, the bytes from `start` to `end` that give way to the
replacement. An empty span inserts and an empty replacement deletes. The
edits of one error are applied together or not at all, and may stand in
another file than the error, as the `= _` that LUS2054 writes at a
declaration. The text form shows each as a line, `= edit: std/prelude.lus:48:34:
insert ` = _``, after the data. An error with no such edit, as "missing
`name = ...`", has none. `lus check --fix` applies them.
