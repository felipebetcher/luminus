# Luminus

A small dependently typed language with linear resources and zero-cost proofs.
This file is the reference. The `std/` folder holds the standard library and
`examples/` holds whole programs, all `.lus` files; the reference points to
them instead of repeating their code. The reasons behind the rules are in
`rationale.md`, under the same section numbers.

## 0. Principle

Two layers, and only the first is the language:

- **Core**: what the checker knows. Quantitative type theory (QTT) with the
  multiplicities `{0, 1, *}`, inductive types, `match`, blocks, definitions.
  Nothing here has runtime meaning beyond "call a function" and
  "build or take apart an inductive value".
- **Assumed**: everything that touches the machine (memory, effects, machine
  integers) enters as a name with a type and no body, `extern name: T;`. The
  type is what the checker assumes about it, and it also says what exists
  when the program runs: a `function` is a call or an instruction,
  implemented in C or in the backend; a `0 function` produces no code; a
  type has a layout when the backend's table gives it one and no size
  otherwise (section 2.2). The checker knows that a `Ptr` must be used
  exactly once and that `free` requires the cell it points to to be
  `.Uninit`, and it reads both from their types. This is the design of
  Verus (linear ghost permissions) and ATS (views): memory is a library.
  The one fact about memory in the theory is that a record in a cell
  occupies the cells of its fields (section 2.10).

The `extern` declarations are the trust boundary of a program. Everything
else in the source is checked.

The checker is trusted too, and it is more than the rules of section 1.
Five parts of it are named here so that nobody has to find them: closed
`Nat` values computed in binary (section 2.11), the equations of the
externs of `machine.lus` on literals (2.15), the rule for a record in a
cell (2.10), the checker of arithmetic certificates (3.1), and the
backend's table of instructions (section 5). A search that only proposes,
such as the one that finds a certificate or an equality proof, is not
trusted: what it proposes is checked.

## 1. Core theory

### 1.1 Multiplicities

Every type has a multiplicity, called its class: `0`, `1` or `*`. A
variable has the class of its type, whether it is a parameter, a field, a
binding or a loop state.

| Class | Written | Name | Meaning |
|---|---|---|---|
| `0` | `0` | erased | Exists only for the checker. Never present at runtime. |
| `1` | `1` | owned | Used exactly once at runtime. |
| `*` | `*` | copyable | Used any number of times, including zero. |

The class comes from the type (rule 2 of 1.3): `u64` is `*`, `Heap` is
`1`, `Nat` and every proof are `0`. So the types of a signature say what
exists when the program runs:
`function (T: 1 Type, items: List(T), vector: Vec(items), index: u64)`
takes two things at runtime, `vector` and `index`. A mark is written as a
prefix of a type, and only where the type does not already say it
(section 1.2).

`0` is not compile-time evaluation. A ghost value may depend on the input
of the program: the `items` of a `Vec` are whatever the program pushed.
What the checker knows is a second axis, at the end of this section.

The checker counts how many times each name is used in a body and compares
the count with the class of its type. Counts add across the body and
multiply by the position a use appears in:

```
 +  | 0  1  *          x  | 0  1  *
 0  | 0  1  *          0  | 0  0  0
 1  | 1  *  *          1  | 0  1  *
 *  | *  *  *          *  | 0  *  *
```

A `*` name satisfies any count. An owned name must reach exactly 1. An erased
name must stay at 0. There is one error for everything the older
"consumption rules" used to list (not consumed, consumed twice, branches
disagree): "usage of `name` does not match its type", with the class:
"usage of `vector` does not match its type, which is owned".

A name that holds a record is counted field by field (section 2.10), so the
error may name a path: "usage of `vector.buf` does not match its type".

A binder of a type with a size is a cell (section 2.10), and the three
classes are also what a read does to its content. Reading a `*` cell copies
the value and leaves the cell full. Reading a `1` cell moves the value out
and leaves the cell `.Uninit`. A `0` binder has no cell. So "used exactly
once" is "moved out once", and "never used" is "still full at `}`", which is
the error for a `1`.

**Known by the checker.** The class says how many times a value is used at
runtime. When the value is known is another axis: `const e` is computed by
the checker, and a key, `name: Const T`, is closed at every call
(section 2.15). The two axes cross in four combinations:

| | Class | Known by the checker | Example |
|---|---|---|---|
| a constant | `*` | yes | `limit = 4096;`, `const crc_step(crc = 255)` |
| a ghost | `0` | no | the `items` of a `Vec` |
| a resource | `1` | no | a `Heap` |
| a key | the class of its type | in the body; erased at the call | `n: Const u64`, `ord: Const Ord(T)` |

### 1.2 Where marks are written

Marks are inferred nowhere. A variable has the class of its type wherever
it is bound: a parameter, a constructor field, a binding, a loop state, a
scrutinee, a pattern variable, a lambda parameter. An owned binding that
nothing uses is the usage error of 1.1, at the binding.

A mark is written as a prefix of a type, and only where the type does not
already say what is meant:

- `0` before the type of a binder that has bits: a variable the checker
  reasons about and that is not in the running program. `stored: 0 T` in a
  signature, `x: 0 Option(Heap) = e;` on a binding. That is the whole use
  of `0` on an existing type. Inside a larger type it is an error:
  `Option(0 Heap)` says nothing that `0 Option(Heap)` does not, and one
  spelling is the rule. On the result of a function it is an error too:
  `0 function` says that (section 2.5).
- `1` before a type of class `*`: a copyable value that this binder
  consumes once.
- A mark before `Type`, `type` or `function`: a set of types (rule 2 of
  1.3), the class of a `type` (section 2.4), a function type of class `0`
  (section 2.5).

A mark equal to the class the type already has says nothing and is an
error: `1 Heap`, `* u64`. Before `type` a mark declares the class, and
section 2.4 says when it is accepted. A mark the type cannot have is an error: `* Heap`.
Section 4.6 has the table of what each prefix may stand on.

**What runs and what is erased.** A definition runs or is erased by the
class of its type (section 2.5):

- A result of class `0`, or a type: erased. Every binder is ghost, whatever
  its type: `nat_inj = function (a: u64, b: u64, same: Eq(nat(a), nat(b)))
  -> Eq(a, b)` writes no mark on `a` and `b`.
- A result of class `1` or `*`, no result, or a `Mut` parameter: runs. The
  three errors below are reported where they stand.
- `0 function`: erased, whatever its result.
- A definition that may not end runs, whatever its result (section 2.8):
  `abort` returns `Empty` and is never erased.
- A result whose class is not known, a bare `T` with `T: Type`: inferred,
  as follows.

The checker tries such a definition's body in runtime mode. Three kinds of
error there mean "this only works erased": a `match` on an erased value
outside rule 5 of 1.3, a mention of an erased definition or of a
`0 function` that runtime code may not call (section 2.2), and a runtime
use of a variable of class `0`. When every error found is of these kinds,
the definition is erased and the errors are dropped. Any other error is
reported, and so are these three in a definition that may not end, which is
never erased (section 2.8). An erased definition can only be referenced
from erased positions; a runtime use is reported at the use. Everything
that passes in runtime mode also passes in erased mode, so the result is
deterministic. In a cycle of forward declarations every definition starts
as runtime. When one turns out erased, the others are checked again, since
a mention of it is now one of the three errors. A definition only goes from
runtime to erased, so this ends.

Because the class of the result decides everywhere else, an error stands
where the mistake is: a function that returns a `u64` and calls a lemma at
runtime is that error, and does not turn erased without a word, then its
caller, and so on up to `main`.

A binding whose value may not end runs where it is written, whatever its
class, and an owned value it returns is used like any other (section 2.8).

Whether a definition may not end is inferred too (section 2.8). What is
written is the word `unbounded` on the loop that causes it.

### 1.3 Rules

1. **Types only see the erased fragment.** Every occurrence inside a type
   counts 0. An owned value may appear in a type without being consumed; that
   occurrence is its "erased shadow". It is what lets
   `Vec(snoc(items, item))` mention the `item` that was moved into the
   vector. In such a position a mark on a variable's type is not looked at:
   every variable there is ghost, so `0 u64` and `u64` are not told apart,
   `Eq(item, x)` with `item: 0 u64` and `x: u64` is well typed, and a hole
   there infers `u64`. Building a value at a ghost type counts its
   arguments 0: `.Some(value = heap)` at `0 Option(Heap)` does not consume
   `heap`. A mark is looked at where a value has to exist, a runtime
   argument, a runtime field, a layout: `lt_u64(a = item, b = x)` with
   `item: 0 u64` is an error at `item`.

   A cell (section 2.10) is its content in an erased position, as a local
   is its value: `x` there is the value `x` holds. A `Ptr` as an erased
   value has a projection `.deref`, the content of the cell it names, a
   `Content(T)`: computed when the cell is in scope, stuck otherwise, and
   equated by facts. Two `Ptr` values with equal contents are still not
   equal.
2. **Every type has a class.** Multiplicity is a property of a type, not of
   a binder, and a binder has the class of its type. A declared type or
   former writes its class in the place of `Type` (section 2.2); a `type`
   has the largest class of its runtime fields, unless a mark before
   `type` declares it (section 2.4); a tuple type the same (section 2.13);
   a function type is `0` or `*` (section 2.5); `Type` is `0`. A definition
   that returns a type gives the class of what it returns. A type variable
   has the class its sort says: `T: * Type` is `*`, `T: 1 Type` is `1`,
   `T: 0 Type` is `0`, and `T: Type` is not known and counts as `1`. An
   application whose head is a variable has the class of the sort that
   ends the variable's type: `less(a, b)` is `0` with
   `less: function (a: T, b: T) -> 0 Type`, and counts as `1` with
   `-> Type`. A call of a definition, a `match` or a projection that does
   not reduce counts as `1`. The classes of `Ptr`, `Array(T, n)`, `Ref e`
   and `Mut e -> U` are in sections 2.10 and 4.6.

   The class of an applied type is computed after substitution:
   `Option(u64)` is `*`, `Option(Heap)` is `1`, `Option(Lt(a, b))` is `0`.
   A generic body is checked at the class its sorts give, and an instance
   is not counted again: a binder whose type is of class `0` at the
   instance is erased there, and a runtime use of it in the generic body is
   nothing (section 5).

   A mark on `Type` selects types. `* Type` is the types of class `*`.
   `1 Type` is the types of class `1` or `*`: a copyable value can be used
   exactly once, so every copyable type is also a once-usable type.
   `0 Type` is the types of class `0`, and `Type` is every type. An argument
   for `T: * Type` must have class `*`, and that is checked at each call:
   `vec.get` at `T = Heap` fails there. Every former that stores a `T` in
   memory takes `T: 1 Type`, so a cell of a ghost type, a pointer to one and
   a vector of one are refused where they are written.
3. **Types are erased.** `Type` has class `0`, so every binder of type
   `Type` is erased. No type descriptors at runtime, no `match` on a `Type`.
   Generic code is compiled by monomorphization (section 5). A function may
   return a `Type`; it is then only usable in type positions.
4. **Proofs are ordinary erased values.** There is no separate universe of
   propositions. A proposition is an inductive type; a proof is a value of it,
   always in an erased position. What makes a proof cost nothing is erasure,
   not a universe. This is the approach of Idris 2.
5. **Matching with nothing to look at.** In an erased position any `match` is
   allowed. In a runtime position a `match` on an erased value is allowed only
   when at most one constructor fits its type by the rules of section 2.6.
   None fitting is the refutation: the `match` has no branch, looks at
   nothing and compiles to nothing, as `nth` refutes `Lt(n, zero)`. One
   fitting binds its fields, which are erased, and is no instruction: it
   compiles to the branch body, so it is no use of the value it looks at. A
   type with one constructor whose fields are all `0` (a subsingleton) is
   the common case: `Eq` is the main example, and it is how `cast` works. A
   type with several constructors is taken apart where its indices leave
   one: the program first learns which one, from a runtime test and a lemma,
   and then the match is no instruction (`pop` in `chain.lus`, on `Holds`).
   The same goes for an owned value of a type with no size (section 3.3):
   it has no tag, so runtime code may take it apart only where exactly one
   constructor unifies with its type. This rule is about an erased value
   only: a `match` on a runtime value is a use of it, whatever its
   constructors (section 2.6).

### 1.4 Universes

`Type` has levels, inferred by the checker and never written. A `Type` that
mentions `Type` lives one level up. This is the only universe machinery and it
never shows in source.

Each `Type` in the source stands for a level the checker does not know yet.
Checking collects constraints between levels. `a < b` comes from a `Type` at
level `a` used as a value of a `Type` at level `b`. `a <= b` comes from a type
at level `a` used where one at level `b` is expected: a type at one level is
also a type at every level above. The level of a `type` is at least the
level of every field of its constructors; its parameters do not count. The
constraints of a whole program form one graph, and the program is accepted
when no cycle of the graph goes through a `<`. That is the whole algorithm.
There is no level polymorphism: a definition has one level for each `Type`
in it, the same at every use. Levels are erased with the types, so nothing
of this reaches the backend.

A mark on `Type` does not change its level. Two sorts are compared by level
alone, and whether `X` belongs to `c Type` is decided by the class of `X`
(rule 2 of 1.3), not by conversion: `Option(u64)` has type `Type`, and it is
a member of `* Type`.

## 2. Syntax

### 2.1 Grammar

```
file    ::= stmt*
stmt    ::= [pub] name = expr ;                       a definition (top level only)
          | [pub] name : expr = expr ;                a definition with a type (top level only)
          | [pub] name : expr ;                       a forward declaration (top level only)
          | [pub] extern name : expr ;                a declaration (top level only)
          | ( field, field, ... ) = expr ;            names from a module (top level with pub; a block without)
          | pattern = expr ;                          a binding (blocks only)
          | mut name step* = expr ;                   a write to a cell (blocks only)
          | name : expr = expr ;                      a binding with a type (blocks only)
          | pattern = expr else { branch* } ;         a binding with exits (blocks only)
          | expr ;                                    a statement (blocks only)
block   ::= { stmt* [ expr ] }                        the last expression has no ;
expr    ::= prefix* operand | expr op expr
prefix  ::= mark | ref | mut | const                  in this order, each at most once
mark    ::= 0 | 1 | *
operand ::= primary postfix*                          no postfix after a primary that ends in }
postfix ::= ( arg, ... ) | . name | . deref | [ expr ]
primary ::= Type | self | Self | name | number | string | _ | . Ctor
          | ( binder, ... )                           a tuple type
          | ( arg, ... )                              a tuple value
          | [ expr, ... ] | [ expr ; expr ]           a list or an array value
          | Ref operand                               the type of a reader
          | Mut operand [ -> operand ]                the type of a writer
          | Const operand                             the type of a value the checker computed
          | block
          | [mark] type [name] [ ( binder, ... ) ] { ctor, ... }
          | [mark] function [name] ( binder, ... ) [ -> expr ] [ block ]
          | function ( field, ... ) block             a lambda
          | match expr { branch* }
          | loop [name] ( state, ... ) [unbounded] block
binder  ::= name : expr [ = expr ]
arg     ::= expr | name = expr
field   ::= [pub] pattern | [pub] name = pattern
ctor    ::= [pub] Ctor [ ( binder, ... ) ] [ : expr ]
state   ::= name [ : expr ] [ = expr ]
branch  ::= pattern block
pattern ::= . Ctor [ ( field, ... ) ] | ( field, field, ... ) | name | _
          | pattern as name | name step step*         the last only in a binding
step    ::= . name | . deref | [ expr ]
op      ::= < | == | + | - | /
```

Punctuation: `;` ends a statement and a definition. The last expression of
a block has no `;`, and it is the value of the block; a block that ends
with `;` has none (section 2.7). A definition keeps its `;`, whatever its
expression ends in. `,` separates the entries of a list: binders,
arguments, fields, constructors, states, the items of a list literal; one
trailing `,` is allowed before the closing bracket. `:` introduces a type, and `=` introduces a value
or a pattern.

The grammar leaves these to rules:

- **A mark.** `0` and `1` are marks only at the start of a type: a number
  `0` or `1`, or `*`, is a mark when the next token is a name, `Type`,
  `type`, `function`, `(`, `Ref`, `Mut`, `Const` or `Self`. Otherwise
  `0` and `1` are numbers, and `*` is an error.
- **Prefixes** stand in the order mark, `ref` or `mut`, `const`, each at
  most once. Out of order or repeated is an error: `const ref e` is "write
  `ref const e`". A prefix binds tighter than an operator and looser than a
  postfix: `ref x.f[i]` lends the path, and `const f(x) + y` is
  `{ const f(x) } + y`. What a prefix means on what it stands on is in
  sections 1.2, 4.6 and 2.15.
- **`Ref`, `Mut`, `Const`** take one operand, and they nest:
  `Ref Const Str`, `Const Ref T`, `0 Ref Str`. After `Mut` and its operand,
  a `->` belongs to the `Mut`. The `->` of a function type follows its
  `)`, so the two never meet. What the operand of `Ref` and `Mut` is, a
  type or a cell, is in section 4.6.
- **`(`.** The first entry decides what a parenthesized list is. `name :`
  starts a tuple type, and every entry is then a binder. Anything else
  starts a tuple value or a pattern, whose entries are arguments or fields.
  A `:` entry beside an entry without `:` is an error. One entry without
  `:` is an error unless it is `name = expr`, or `name = pattern` in a
  pattern: `(e)` is "write `{ e }`", since `{ e }` groups, and a bare
  pattern of one entry is written without the parentheses. One entry
  with `:` is a tuple type of one field (section 2.13). `()` does not
  exist.
  `name : e` in an argument list, a tuple value included, is the error
  "an argument by name is `name = e`".
- **`name =`** at the start of an entry is a label. `==` is another token,
  and a statement never stands inside parentheses.
- **`.`** where an operand or a pattern is expected starts a constructor.
  After an operand it is a field step, or the step `.deref` (section
  2.10).
- **No postfix follows a primary that ends in `}`**: a block, a `match`, a
  `loop`, a `type`, a `function` with a body, a lambda. Its `}` ends the
  operand. So after a branch's `}` the next `.` starts a pattern, and a
  function that is computed is bound before it is called:
  `h = compose(f, g); h(x)`.
- **`[`** where an operand is expected starts a list `[a, b]` or an array
  `[e; n]`, both values; the type of an array is `Array(T, n)` (section
  2.10). After an operand it is an index. A pattern never starts with `[`:
  `[a, ..rest]` is "write `.Cons(a, rest)`".
- **`function`.** After `function [name] (`, an entry `name :` starts a
  binder list, and the function may have `-> T` and a body; without `->` it
  has no value (section 2.5). `)` then `{` is a lambda with no parameter
  when there is no label, and a function with no value when there is one.
  `)` then anything but `->` or `{` is the type `function ()`. Any other
  first entry starts a lambda, whose body follows. A lambda has no label,
  and a function type has none.
- **A block** is read statement by statement until its `}`; what is left
  with no `;` is its last expression. `{ x = f(y) }` is an error: a
  binding ends with `;`.
- **A binding against a write.** `pattern = expr ;` is a binding, read by
  the first `=` at the depth of the block, and it only creates names.
  `mut name step* = expr ;` is a write to the cell the path names (section 2.7):
  a statement that starts with `mut` is a write when `=` follows its path,
  and an expression statement otherwise. A path as a pattern, `x.f = e;`, is
  the error "a path is not a pattern: a write is `mut x.f = e`", and so is a
  path nested inside a tuple or a constructor pattern: a write to two paths
  from one call is a binding and two writes. At the top level a tuple
  pattern is a pattern on a module (section 2.9), and no other pattern
  binding stands there. A top-level statement that starts with a name is a
  definition or a declaration, and a write is for blocks only (LUS0005).
- **`match`** takes an expression, prefixes included, so `match ref v` and
  `match mut v` need no rule of their own. `as` after the scrutinee is
  "put `as` on the branch". A branch is a pattern and a block; `=>` or `,`
  between branches is an error.
- **`loop`** has no result type: a `->` after its states is "a loop has no
  result type: the binding does".
- **Constructors** are separated by `,`, with a trailing `,` when the list
  breaks lines. A `;` after a constructor is "constructors are separated by
  `,`".
- **`as`** names the pattern on its left, inside one field. One `as` per
  pattern.
- **`pub`** stands before a whole entry of a field list, label included,
  and only at the top level: `pub (a, b) = e;` is "`pub` goes before each
  name".
- **Messages.** Where a rule gives no message, the error is the ordinary
  one, "found `t`, expected ...".

Things that do not exist: `?`, `return`, `if`, `while`, `for`, `break`,
`continue`, a mark of mutability on a binder, shadowing, `:=`, operator
overloading, implicit destructors, implicit copies, unwinding, type classes
with instance search.

**Tokens.** A source file is UTF-8, and outside comments and string literals
it is ASCII. White space only separates tokens.

- The punctuation is `(` `)` `{` `}` `[` `]` `,` `:` `;` `.` `=` `==` `->`
  `=>` `*` `<` `+` `-` `/`. `=>` is read as one token and no rule takes
  it, so it is always a syntax error.
- A comment runs from `//` to the end of the line. There is no block
  comment.
- A name is a letter or `_`, followed by letters, digits and `_`. Names are
  case-sensitive, `vec` and `Vec` are two names, and case says nothing
  else: a name is not a type by its first letter. `_` by itself is the hole.
- The reserved words are `Type`, `type`, `function`, `match`, `as`, `else`,
  `loop`, `unbounded`, `pub`, `extern`, `self`, `Self`, `const`, `Const`,
  `ref`, `Ref`, `mut`, `Mut` and `deref`. None of them can be a name, a
  field included. `tuple`, `return`, `decreases`,
  `import` and `axiom` are names.
- A number is decimal digits and nothing else: no sign, no separator, no
  other base.
- A string is between `"` and `"` on one line. The escapes are `\n`, `\t`,
  `\\`, `\"`, `\0` and `\xHH` for one byte in hexadecimal.

### 2.2 Definitions

`name = expr;` binds a name. It is not recursive: inside a `function` or a
`loop`, `self` names it, and inside a `type`, `Self` does; a label after the
word reaches an outer one (sections 2.4, 2.5, 2.14). For mutual recursion,
write a forward declaration `g: T;` and define `g` later in the same file;
inside its own cycle the forward-declared name is read as the self name. A
forward declaration with no definition in the file is an error: otherwise
it would be an assumption without the word.

A top-level name is in scope from the statement after its definition to the
end of the file, and with a forward declaration from the statement after the
declaration. Nothing is in scope before it is written. A definition that
follows a forward declaration says `pub` exactly when the declaration does.
`pub`, `extern` and a forward declaration are for the top level only; a
pattern binding and an expression statement are for blocks only. The one
pattern binding of the top level is a pattern on a module, which may carry
`pub` (section 2.9).

**Declarations.** `extern name: T;` declares a name with a type and no
body. The type is what the checker assumes, so every `extern` is the trust
boundary. The type also says what exists when the program runs:

- a `function` is a call or an instruction;
- a `0 function` produces no code;
- a type in the backend's table has that layout;
- any other type has no size.

`puts(host, text = "hello")` is a call and `open_heap(host)` is
nothing, and their types say so: `puts` is a `function`, `open_heap` a
`0 function`. `u64` has eight bytes and `Heap` has none: `u64` is in the
backend's table and `Heap` is not.

**A `0 function`.** A function type of class `0` is not in the program that
runs: one written `0 function`, or one whose result is of class `0`
(section 2.5). A declaration of that type produces nothing, is never a
symbol, and is never an instruction. It may be called in runtime code only
when every runtime binder and the result have no size (section 3.3), and
then the call is nothing: the arguments are counted at their classes,
tokens move, and no instruction is emitted. `open_heap` reads a `Host` and
returns a `Heap` this way; a lend of a type with no size has none
(section 4.6). The checker verifies that, so "this is not an instruction"
is checked and not a comment. In that check every parameter of a list is a
hypothesis for every other one of the list and for the result, whatever its
order: a call gives every argument of a list at once.

When a runtime binder or the result has a size, the function can only be
mentioned in erased positions, as a lemma or a specification function:
`nat`, `u64_bound`. A call in runtime code is an error, as for any erased
definition. A `0 function` used as a value in a runtime position is an
error: it has no address. In an erased position it is allowed.

A `0 function` whose result is of class `1` or `*` was written to run, so
a runtime binder of it with a size is an error at its declaration
(LUS6001, section 8). It is then read as if it produced no code: the
definitions that call it are checked against its declared type and report
only their own errors.

**A `function`.** A declaration of a function type not of class `0` exists
at runtime. The backend's table says whether it is an instruction
(`add_u64`); otherwise it is an external symbol with the C calling
convention (section 5). Its C prototype has its runtime binders that have a
size, in order. Tokens, lends of tokens and erased binders are absent, and
a lend or a `Ptr` is a C pointer (section 5):

```
extern fill: function (n: u64, buf: Mut Array(u64, nat(n)), value: u64) -> Eq(buf.deref, [value; nat(n)]);
```

is `void fill(size_t, uint64_t *, uint64_t)`, so a C function that writes
through a pointer has a true prototype. One symbol has one C type
(LUS6006). A `0 function` is not a symbol and is exempt, and so is an
instruction of the backend's table, lowered per type as `split` is.

**Declared types.** A declared type or former writes its class in the place
of `Type` (rule 2 of 1.3): `extern u64: * Type`, `extern Heap: 1 Type`,
`extern Region: 0 Type`. Bare `Type` in a declaration is the error "declare
the class": a declaration has no body to read the class off. `u64` and
`Ptr` get their layout from the backend's table. Every other declared type
has no size: `Heap`, `Host`, `Region`. A token and an opaque C type are the
same thing: a type the checker knows nothing about and none of whose bytes
the program handles.

A type with a size is defined, not declared. Its layout is the C struct of
the target (section 5), so a C struct that crosses by value is a `type`
with the same fields in the same order, with a private constructor when it
is a resource:

```
pub Mutex = 1 type { Mutex(word: u64, owner: u64) };
pub extern mutex_new: function (host: Ref Host) -> Mutex;
```

An opaque C type is declared with no size and held behind a `Ptr` whose
identity is the C side's, which owns the memory (section 6). Declaring a
`function` that returns an opaque type by value is a false prototype, of
the same kind as declaring `puts` without `text`. Every `extern` is the
trust boundary, and the prototype is part of what it asserts.

One declared type is neither a layout nor a token: `Str`, the bytes of a
string, ending in a zero byte. `extern Str: * Type` has no size of its own,
so a `Str` is never a local or a field, and it is held behind `Ref` or
`Ptr`. `Ref Str` is `const char *`. A string literal is a `Ref Const Str`
of class `*` that never dies, static data (sections 2.11, 2.15, 4.6).

**Declared values.** A declared value with a size is a symbol, of the class
of its type: `extern UART0: Ptr(u64, static);` is one, of class `*`
(section 2.10). A declared value of class `1`, `extern token: Heap;`, is an
error: it would be a token from nothing (section 4.2). A declared value of
class `0` is a ghost constant: `extern heap: Region;` is the identity of
the `malloc` allocator.

A declared type is not an inductive type with no constructors: the checker
knows nothing of its values, and a `match` on one is an error.

The assumed types have to be true together, because the checker believes
them. One shape is always false: a declaration whose result is `Empty`.
Taking a `Host` does not save it. In an erased position every count is 0, so
a proof may call it on the erased shadow of a token and hold an `Empty`.
A function that never returns is written as a definition with an `unbounded`
loop (`abort` in `effects.lus`), which the checker never erases
(section 2.8).

**The top level.** There is no runtime variable at the top level, so every
definition there is the checker's. A definition of a value of class `1` or
`*` is a value form, `limit = 4096;`, or writes `const`,
`limit = const { 4000 + 96 };` (section 2.15). A closed computation without
`const` is an error there as in a body, and so is a `const` that is stuck.
A definition of class `1` at the top level is an error, as a declared one
is (LUS2031): each mention would be a fresh resource from nothing
(section 4.2). A module that hands out a resource writes a function,
`stdin()`, which gives one value with one owner. A mention of a top-level
definition that is not a function is its value form: an immediate, never a
call (section 5).

Top-level names are unrestricted: any definition may mention them any number
of times.

### 2.3 Application and implicit parameters

**The callee.** A callee is what a list of entries is applied to: a
function value, a constructor, a `type` or a function whose result is a
type, a tuple type (for a tuple value or a tuple pattern), and a `loop` at
its entry and at every `self`. What a call writes is decided by the class
of the callee's type, read at the declaration (rule 2 of 1.3, with
`T: Type` counting as `1`). A callee of class `1` or `*` is a **runtime
callee**. A callee of class `0` is an **erased callee**. `Option(T)` is a
runtime callee wherever it is used, at `Option(u64)` and at
`Option(Lt(a, b))` alike. `List` is a `0 type`, so its constructors are
erased callees. A function whose result is a bare type variable is written
`0 function` to be an erased callee (section 2.5). A `loop` is a runtime
callee wherever it stands (section 2.14). A module is neither: every field
of it is named, in any order (section 2.9). Nothing marks a binder, and a binder has one name.

**A runtime callee.** Its binders of class `1` or `*` are **named**, and
its binders of class `0` are **implicit**.

- A named binder is written `name = e`, or the bare `name` when the value
  is the variable of that name, or `ref name` or `mut name` when the
  argument is that lend of the variable of that name. A lend on a path is
  written by name: `buf = mut vector.buf.deref`. A lend the caller holds
  already is passed bare, `vector`, and a writer so passed is lent on
  (section 4.6). `name = name` written out is
  the error "write `name`". A named binder is never left out: "missing
  `name = ...`".
- An implicit binder is left out and found, or written `name = e`. A bare
  name never fills it, so an implicit binder has no pun, and `k = k` gives
  it the variable of its own name.
- `name = _` and `_` are errors: "leave it out", or write the value.
- A binder with a default is left out, or written by name.
- A tuple value or a tuple pattern of one written entry is allowed when the
  entry is `name = e` or `name = pattern`, and there `name = name` is
  allowed too: `(got = vector.buf[index])` gives the one runtime field of
  `(got: T, same: Eq(got, ...))`, the other left out. A bare `(name)` is
  the grouping error of section 2.1.
- A constructor whose entries are all left out is written bare, `.Yes`, as
  `.None` is; `.Yes()` is the error "write `.Yes`". A function keeps its
  parentheses: `wf_nat()`. A call is a call, and a constructor comes from
  the expected type.

```
get = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: 0 Allocator(id),
    vector: Ref Vec(items, A = A),
    index: u64,
    in_bounds: Lt(nat(index), length(items)),
) -> (got: T, same: Eq(got, nth(items, nat(index), in_bounds))) { ... };

(got = found, same = found_eq) = vec.get(ref vector, index = mid);   // T, items, id, A, in_bounds found
made = vec.new(state = mut heap, cap = 16, T = u64);                 // nothing gives T; A is the default
.Some(value = x)
.Yes                                                                 // Dec is `*`; proof is `0`, found by 3.1
.Yes(proof = in_range)
```

**An erased callee.** Its binders are **positional**, except that a binder
whose name occurs in the type of a later binder or in the result type, where
unification can find it, is **implicit**. An occurrence counts when it is
bare, or an argument of a constructor, of a `type`, of a declared former, of
a function type, of a tuple type, of `Ref`, of `Mut`, of `Const` or of
`Array`, through any depth of those. It never counts under a defined
function, a projection or an applied variable. Whether a name so occurs is
read off the text of the signature, so it never depends on what the checker
inferred.

- A positional binder is written by its value, in the order of the
  declaration. `_` in its place asks the checker, for this one call.
- An implicit binder is left out and found, or written `name = e` after the
  positional entries, in the order of the declaration, when inference fails
  or the author wants it shown.
- A binder with a default is positional too: it is written by its value in
  its order, or by name, or left out. Once one is left out, every later
  one is written by name: `Ptr(u64, static)`, `Ptr(Self(id), id)`,
  `Vec(items, A = mine)`.
- A `type` and a function whose result is a type are erased callees under
  the same rule. The parameters of a constructor's own `type` are never
  written; they come from the expected type.

```
le_trans = function (a: Nat, b: Nat, c: Nat, ab: Le(a, b), bc: Le(b, c)) -> Le(a, c) { ... };
nth = 0 function (T: Type, items: List(T), index: Nat, in_bounds: Lt(index, length(items))) -> T { ... };

le_trans(le_succ_both(h), k)            // a, b and c occur later: implicit
le_trans(le_succ_both(h), k, c = m)     // when nothing determines c
nth(items, index, in_bounds)            // T occurs bare in items; items and index only under length and Lt
nth(items, index, _)                    // the checker decides in_bounds, this once
wf_nat()                                // n occurs in the result: from the expected type
pow2(64)                                // w occurs nowhere: positional
.LeStep(rest)                           // Le is `0`; k occurs in the type of rest
.LeStep(rest, k = k)
.Cons(x, rest)                          // List is a `0 type`
Vec(items)                              // T from items, A the default
Vec(items, mine)                        // A by position
Vec(items, T = u64)
Ptr(u64, static)                        // id by position, whole left out
Eq(a, b)                                // T from a
Option(u64), List(T), Lt(a, b)          // nothing occurs later
```

**Order.** The entries of the named binders of a runtime callee come
first, in the order of the declaration: "`len` comes before `buf`". The
implicit and defaulted entries that are written come after them, in the
order of the declaration: "`T` is erased; write it after `cap`". An erased
callee is the same, with its positional entries first. A pattern on a
runtime value follows the same order (section 2.6). A pattern on a module is in any order
(section 2.9).

**What is left out.** A slot the entries do not fill is found by
unification with the other arguments and the expected type, as below, then,
when its type is a goal form, by sections 3.1 to 3.3. What is still open is
the error "cannot infer `name`; write `name = ...`". A slot that runs is
never found. Unification finds a binder where it stands as an argument of a
constructor, of a `type` or of a declared former in the type of another
argument or in the expected type: `T` and `items` in `Vec(items)`. Under a
function it does not: a binder `k: 0 u64` of a runtime callee that occurs
only as `nat(k)` stays open whatever is passed, and the call writes it,
`k = 1`.

**Defaults.** A binder written `name: T = e` has a default. A call leaves it
out, and the argument is `e`; or writes it, `name = e'`, with the implicit
entries. A default goes only on a binder that a call may leave out: one of
class `0`, a key (section 2.15), or any binder of an erased callee, a
`type` included (section 2.4). On any other binder it is an error: "`u64`
runs; a value that runs is written at the call". `e` is elaborated at the
declaration under the binders before it, and only those: a telescope has
no other order. Its type is inferred there, and not checked against the
binder's type, which may mention binders that only a call fixes. At each
call that leaves it out, once the other entries are known, `e` is put in
and checked against the binder's type at that call. A default that does
not fit there is an error at the call, which names the binder and its
value (LUS2022). `memory.malloc` is an `Allocator(heap)`, so `Vec(items)`
takes `heap` and `malloc`, and a `Vec` of another identity writes its
allocator too: `Vec(items, id = r, A = mine)`, with `id` by name since it
is implicit. Of a runtime callee, a binder with a default is left out or
written by name; of an erased callee it is positional as well, as above.
The same holds for constructor fields, tuple fields,
lambda binders and loop states (section 2.14).

A call from inside the definition's own body, through `self`, a label or a
name of its cycle of forward declarations (section 2.2), that leaves out a
binder with a default asks the checker for it, as for an implicit binder,
and does not get `e`. Inside, the other arguments have moved, and a fresh
value almost never fits: `wf_nat()` at a recursive call would be a new fuel
and not a piece of the old one, and the call would not be structural. The
message then says to write the argument: `fuel = fuel.below(p)`.

**Keys.** A key, `name: Const T` (section 2.15), is written at a call as an
implicit binder is: left out and found, or `name = e`. What is found or
written has to be closed; a term that mentions a runtime variable of the
caller is the error "`n` is a key: give it a constant". An instance of a
trait is passed as a key, `ord = ord.of_u64` (section 4.7), and a default
on a key is allowed.

**Lends.** A `ref` or a `mut` is written on the argument at the call:
`vec.get(ref vector, index = mid)`, `vec.new(state = mut heap, ...)`,
`fill(n = 4, buf = mut p.deref, value = 0)`. A lend the caller holds is
passed bare: inside a function whose parameter is `vector: Mut Vec(items)`,
`vec.push(vector, item = x)` lends `vector` on, and after the call
`vector` is back with the exit type of `push` (section 4.6). Which lend a
parameter asks is in its type (section 2.5). The `U` of a parameter
`Mut e -> U` is elaborated with the result type, under every parameter. In
the result type `.deref` of a `Mut` parameter is the exit content of the
cell it lends, and in the parameter list it is the entry content:
`fill -> Eq(buf.deref, [value; nat(n)])` says what `fill` leaves there.

**Lambdas.** A lambda's parameter list is positional (section 2.5). It lists
the binders its type does not make implicit, and binds an implicit one by
name when it needs it: `function (smaller, y = pair) { ... }`.

Two lambdas are the same function when their binders are the same, type for
type, implicit for implicit, key for key, and their bodies are the same
under the same variables. A mark is part of a type, so it is compared with
the type. Names, defaults and whether an entry is named or positional are
not compared. A lambda and a value that is not one are compared applied to
the same fresh variables.

**Constructors.** A constructor is written `.name` and takes its type from
where it stands: the expected type in an expression, the matched type in a
pattern (section 2.6). The type is the former exactly, with no look-through:
`.None` where `Option(Vec(items))` is expected is `Option.None`, and where a
tuple type is expected it is an error: a tuple type has no constructors
(LUS2024). The parameters of its `type` are
never written; they come from the expected type: `.Nil`, never `.Nil(u64)`.
`.Some(y)` against `Option(?T)` resolves and solves `?T` from `y`. The
entries of a constructor follow the class of its type, as above:
`.Some(value = x)`, `.LeStep(rest)`.

`Type.name` is the full name of a constructor. It is written where nothing
gives the type: a binding with no type, an argument whose parameter type is
a bare `T`. It needs `Type` in scope. Where `.name` would resolve,
`Type.name` is allowed and says the same thing. A bare name is never a
constructor: in an expression it is a local, a definition or a module. A
misspelled constructor, `.Nill`, is an error that lists the constructors of
the type. `.Some` with no type around it is an error that says to write
`Option.Some` or to declare the type of the binding. A constructor is not a
function value: where a function is wanted, the program writes the lambda
`function (x) { .Some(value = x) }`, which captures nothing.

**What is checked last.** An argument that takes its type from where it
stands, a constructor `.name`, a number, a lambda, a tuple, a `match` or a
`loop`, is checked after the other arguments when its type is still
unknown. Implicit arguments written by name are checked before the other
arguments, so in `cast(value = content, Family = function (x) { Vec(x) },
eq = same)` the family is known when the type of `content` is compared with
`Family(from)`.

**Unification.** Unification is higher-order pattern unification: an
unknown applied to distinct bound variables is solved, and any other
equation waits until the rest fixes it. Erased unknowns get one more step:
two applications of the same defined function that do not reduce are
unified argument by argument, so `append(left, right)` against
`append(take(n, items), rest)` gives both lists. That step may choose one
solution among several. In an erased position that is harmless: the
solution is checked like any term and nothing of it runs. An unknown that
stands for a runtime value never takes that step, and an equation that
mentions one does not either. Such an unknown is also solved only by what
holds where it stands: an equation made inside a `match` branch that the
unknown was made outside of rests on what the branch taught, and waits.

The step is taken last and in one way, so that two checkers agree. An
equation that pattern unification cannot solve waits. When nothing else can
move, the checker takes the first waiting equation, in the order of the
source, whose two sides are stuck calls of the same defined function, that
mentions an unknown, and whose unknowns are all erased. It replaces it by one equation for each
pair of arguments, left to right, and goes on. It never goes back on a
step: when the new equations fail, the error is the mismatch of the
equation it started from. An equation that still waits when the definition
ends is not a mismatch, since nothing showed it false: the error is "cannot
infer" for the oldest unknown left, with the equations that wait on it.

**Holes.** `_` in place of an expression is a hole: the checker finds the
value. It stands only where nothing runs: a proof, an index, a type, a
positional slot of an erased callee. In a runtime position it is an error,
and the message shows the value unification would give, so that the
program writes it: "write `head` here". A value that runs is always
written. In an erased position the checker tries unification first, and
any proof will do, so a hole that unification leaves open is decided by
the checker when its type allows: arithmetic (section 3.1), an equality
(3.2), or `NoSize` (3.3). A hole whose type is a function into one of those
is decided under its parameters, which become atoms:
`function (n) { _ }` may be written `_`. A hole that nothing fills is the
error "cannot infer", and the program writes the term. `_` in a pattern
ignores a field (section 2.6).

**Messages.** A pun in the wrong slot is never silent: a bare name fills
the named slot of its name, and a named slot is never left out, so the slot
it was meant for is "missing `name = ...`". A message prints a type as it
is written, implicit arguments left out: `Vec(items)`. When the two sides
of a mismatch would print the same, the checker finds the first argument
that differs and prints that one by name on both sides, and nothing else:
"expected `Vec(items, T = u64)`, found `Vec(items, T = Str)`".

### 2.4 Inductive types

`type (params) { ctors }` is an expression whose value is a type, or a
function returning a type when it has parameters. Inside it `Self` names
the type being defined, and that is how constructors and fields refer to
it. A constructor declares its fields and, optionally, its exact result
type. When the result type is omitted it is the type applied to its own
parameters. Constructors are separated by `,`, with a trailing `,` when the
list breaks lines and none when it fits on one line.

```
Nat = type {
    Zero,
    Succ(pred: Self),
};

Eq = type (T: Type, left: T, right: T) { Refl: Self(left, left) };

Le = type (m: Nat, n: Nat) {
    LeRefl: Self(m, m),
    LeStep(k: Nat, rest: Self(m, k)): Self(m, .Succ(k)),
};
```

`type Name (params) { ctors }` also binds `Name`, a label, for a `type`
nested in this one that has to reach it past its own `Self`. A label that
nothing nested mentions is an error.

The checker classifies each parameter as a *parameter* (the same variable in
every constructor's result) or an *index* (varies). Constructor fields may
introduce erased variables for indices, like `k` above.

The parameters are a prefix: once one is an index, the ones after it are
too. The classification is read off the text of the results, like the
implicit parameters of 2.3, so it never depends on what the checker
inferred. Inside the constructors only the parameters are names. The name of
an index stands for nothing there: a constructor binds its own field for
it, as `LeStep` binds `k`. So a constructor of a type that has an index
writes its result type. With it omitted there would be nothing to put at
the index.

A type with one constructor is a record; a type with several is a variant; a
type with none (`Empty`) has no values. There is no other construct.

**The class of a `type`.** It is structural: `0` when no constructor has a
field of class `1` or `*`, otherwise the largest class among those fields,
where `1` is larger than `*`. A recursive type starts at `0` and is raised
by its fields, so `Nat` above is `0`. A field whose type is an application
that does not reduce counts as rule 2 of 1.3 says, so a proposition over a
relation that is a parameter writes the relation `-> 0 Type`, or is
declared `0 type`.

A mark before `type` declares the class instead:

- `0 type` is always accepted and makes every field ghost:
  `List = 0 type (T: Type) { Nil, Cons(head: T, tail: Self(T)) }` is
  specification data, whatever `T` is.
- `1 type` is always accepted: `Fd = 1 type { Fd(raw: u64) }` is a
  resource made of copyable data, and with its constructor private only
  its module takes it apart.
- `* type` is an error (LUS2018) when a field makes the structural class
  `1`, and is accepted otherwise:
  `Dec = * type (P: 0 Type) { Yes(proof: P), No(refutation: Not(P)) }` is a
  tag that runs, though both its fields are `0` and the structural class
  is `0`.

A field has the class of its type. Taking apart a value of class `m` brings
each field into scope at `m x c`, with `c` the class of the field's type. So
a `*` field of an owned value is copyable, and every field of a `0` value
is erased.

**Constructor fields.** A constructor is a callee, and its entries follow
the class of its type (section 2.3). A constructor of a runtime type names
its runtime fields and leaves out its `0` ones: `.Some(value = x)`,
`.Yes`. A constructor of a `0 type` takes its fields by position, with the
ones that occur later left out: `.LeStep(rest)`, `.Cons(x, rest)`. A
pattern follows the same class, and a runtime field a pattern leaves out
stays in the value (sections 2.6, 2.10).

**A default on a parameter.** A `type` is an erased callee, so any of its
parameters may have a default (section 2.3), for its uses as the type of a
value. The default is part of the declaration:

```
Vec = type (T: 1 Type, items: List(T), id: Region, A: Allocator(id) = memory.malloc) { ... };
```

`Vec(items)` as a type is `Vec(items, A = memory.malloc)`, and
`Vec(items, A = mine)` names another allocator.

**Positivity.** `Self` may appear in a field only in a strictly positive
position: as the type of the field, or as the result of a function type,
never as a parameter of one. `Acc` in the prelude is the one library type
with a field of the second kind. The check is made after type formers are
unfolded, so `Not(Self)` is caught. The same goes for every type of a cycle
of forward declarations.

`Self` inside an argument of another type former follows that former. For a
`type`, the checker reads from its body whether the parameter is only used
in strictly positive positions, so `List(Self)` is accepted. A declared
former (`extern`) has no body. It is taken to be strictly positive in its
parameters of type `Type`, and that is part of what the declaration
assumes: `Option(Ptr(Self))` is accepted, which is what a linked structure
needs. `Self` inside any other argument is rejected: with a declared
`Family: function (F: function (n: Nat) -> 1 Type) -> 1 Type`,
`Family(function (n) { Self })` is.

Constructor names belong to their type (section 2.3), so two types may use
the same one.

### 2.5 Functions

`function (binders) -> T { body }` is a function with a declared type.
Inside its body `self` names it, and that is how it recurses.
`function name(binders) -> T { body }` also binds `name`, a label, for a
function or a loop nested in this one that has to reach it past its own
`self`. A label that nothing nested mentions is an error. `function
(binders) { body }` with no `->` is a function with no value (below).
`function (patterns) { body }` is a lambda whose parameter types come from
the expected type (below). `function (binders) -> T` with no body is a
function type.

A `{` after the result type starts the body of the nearest `function`. In
`function (x: A) -> function (y: B) -> C { ... }` the body is the inner
function's, and the outer one is a type. To give the outer one a body, its
result type goes in a block, `function (x: A) -> { function (y: B) -> C }
{ ... }`, or is a named type.

Named definitions are the same expression bound to a name:

```
add = function (a: Nat, b: Nat) -> Nat {
    match a {
        .Zero { b }
        .Succ(a1) { .Succ(self(a1, b)) }
    }
};

Lt = function (m: Nat, n: Nat) -> Type {
    Le(.Succ(m), n)
};
```

A function whose result is a type is a type former: it is unfolded when
types are compared, it is an erased callee (section 2.3), and it is only
usable in type positions.

**The class of a function type.** A function type is `0` when its result
is of class `0` or is a type: such a value is a lemma or a family.
Otherwise it is `*`: a function value is a code address, always. A function
type with no `->` has no result and is `*`. So is one with a `Mut`
parameter, even when its result is a fact about what it writes,
`fill -> Eq(buf.deref, [value; nat(n)])`: it writes, so it runs. A mark before
`function` declares the class. `0 function` is `0` whatever the result, and
is how a function whose result is a bare type variable is erased:

```
nth = 0 function (T: Type, items: List(T), index: Nat, in_bounds: Lt(index, length(items))) -> T { ... };
```

`* function` says what a function type is already, and `1 function` says
what no function is: a function value captures nothing at runtime, so there
is nothing to use once. Both are errors.

A function type carries no mark on its binders. Two function types are the
same binder for binder, under renaming, as two lambdas are (section 2.3).

**Parameters that lend.** A parameter `p: Ref T` is a reader of a cell of
the caller's, and `p: Mut T -> U` a writer, which holds a `T` on entry and
a `U` when the lend ends; `Mut T` alone is `Mut T -> T` (section 4.6). At
the call the argument is `ref x` or `mut x`, on a variable or on a path,
with `x` a variable in scope whose cell at that path holds a `T`, or a
lend the caller holds, passed bare. A missing `ref` or `mut`, the wrong
one, or an extra one is an error.
`f(a = ref x, b = ref x)` is two readers of one cell and is allowed.
`f(a = mut x, b = ref x)`, `f(a = mut x, b = mut x)` and
`f(a = x, b = ref x)` are errors: a `mut` or a move beside another lend of
the same cell in one call. After the call the cell holds a `U`, with the
content the result states, when `p` was `Mut T -> U`, and what it held when
`p` was `Ref T`, unless the body kept the lend, and then the result's type
says so. What the body may do with a reader and a writer is section 4.6.

**A function with no value.** `function (binders) { body }` without
`-> T` has no value. Its body has none, and a call of it is a statement:
`puts(host, text = "hello");`. Binding the result of such a call is an
error: it has no value. Such a function runs: its type is not of class `0`.
`main` is one:

```
main = function (host: Ref Host) {
    puts(host, text = "hello");
};
```

**Lambdas.** A lambda takes its type from context, and with it whether it
has a value. Its parameter list is positional: each entry is a name or an
irrefutable pattern (section 2.7), `function ((total, count), item) { ... }`,
and the lambda names its binders as it likes. A call through a function
value writes the names of the type the value has where it is called: in
`fold = function (f: function (acc: S, item: T) -> S, ...)`, the body writes
`f(acc, item = x)`, and the caller passes `f = function (total, value) { ... }`.

A lambda captures erased variables only. A mention of a runtime variable of
the enclosing scope inside a lambda is an error. Runtime context goes in as
explicit state: a record, and a function that takes the state and the input,
as a `fold` or an `unwrap_or_else` would take it (section 4.5). So a lambda
is a code address, as a named function is, and nothing stands behind a
function value. A lambda captures no lend either: what its body reads
through goes in as state (section 4.6). A key is not a runtime variable
(section 2.15), so a lambda may mention one: the definition is compiled
once per value of its keys, and the lambda with it.

Lambdas stay in runtime code because most of what a body uses in this language
is erased context: indices, invariants, the facts a hole reads. A named
function has to restate each of them in its signature. A lambda captures them,
and a `0` capture costs nothing.

A lambda binds no `self`. Inside a lambda `self` is the enclosing function,
`.Acc(function (lower) { self(n1, lower) })` in `acc_below` of the prelude.
A lambda's body is never in tail position (section 2.14), so a `self` of an
enclosing `loop` inside a lambda is an error, and the message says to label
the enclosing `function` to reach it. A function that must recurse on itself
is written with a declared type.

**Recursion.** A function that calls itself, through `self`, a label or a
forward declaration, has to end (section 2.8). It is accepted when it
recurses structurally on one of its parameters, where a `fuel: Acc(...)` is
a parameter like any other and `fuel.below(p)` is a piece of it. Otherwise
it is accepted when the checker finds a measure in the fixed list of
section 2.14; the fuel is then the checker's, and a caller sees the
declared parameters only. Otherwise it is an error that shows what was
tried and says to write a `fuel`, or a `loop` with `unbounded`. A written
fuel starts from its default, so a caller writes nothing, and a recursive
call writes the piece (section 2.3):

```
walk = function (node: Ref Node, rest: List(u64), fuel: Acc(Lt, length(rest)) = wf_nat()) -> u64 { ... };
```

calls itself with `fuel = fuel.below(shorter(tail))`, and `rest` is found
from it. A written fuel is a parameter, so it is part of the function's
type.

### 2.6 `match`

`match e { branch* }` is the dependent eliminator. A branch is a pattern and
a block. There is no `=>`, no `,` between branches, and no written result
type:

```
half = function (n: Nat) -> Nat {
    match n {
        .Zero { .Zero }
        .Succ(n1) {
            match n1 {
                .Zero { .Zero }
                .Succ(n2) { .Succ(self(n2)) }
            }
        }
    }
};
```

A branch body is a block (section 2.7): its value is its last expression,
and a branch that ends with `;` has none.

In each branch the indices of the scrutinee's type are unified with the
constructor's result type, and the equalities that produces are applied to
the whole context (Agda style, with the K rule). A branch whose constructor
cannot unify is omitted, and a `match` with no branches is allowed when no
constructor fits (`match e { }` with `e: Empty`).

Unifying the indices goes equation by equation, left to right, with five
rules. A variable against a term that does not mention it is solved, on
either side. Two applications of one constructor give an equation for each
pair of fields. Two different constructors do not unify. A variable against
a term that has it under a constructor does not unify. An equation between
two terms that are already equal is dropped, which is the K rule. A closed
`Nat` counts as `.Zero` or `.Succ`. The same procedure answers rule 5 of 1.3
and the question of 3.3.

An equation that no rule fits, such as `add(a, b)` against `.Succ(n)`,
stops the unification. The equations solved before it are applied as usual.
That equation and every one after it are hypotheses of the branch, with no
name: `Eq(add(a, b), .Succ(n))`. A hypothesis equates two values of one
type, so a later equation whose two sides have different types, because
its type mentions an index still open, is dropped, and so is every one
after it. The branch is required, its fields
are bound, and the scrutinee is not refined to the constructor there. So
coverage depends on unification alone: a constructor whose indices do not
unify is omitted, and one whose indices unify or stop has a branch. A
branch that can never be taken is an error.

A branch that its hypotheses refute closes with `absurd()`. `absurd` is
the prelude's `function (T: Type, e: Empty) -> T`. `e` is erased and left
out, and 3.1 decides it as the goal `Empty` from the hypotheses of the
branch. `absurd` runs, as `match e { }` does, and compiles to nothing
(rule 5 of 1.3):

```
match v {                  // v: Fin(add(a, b)), with Eq(add(a, b), .Zero) in scope
    .Fz { absurd() }       // hypothesis Eq(add(a, b), .Succ(n)): 3.1 refutes
    .Fs(k) { absurd() }
}
```

**The motive.** The result type of a `match` is the expected type, and a
binding with a type gives one where nothing else does:
`same: Eq(x, x) = match x { ... };`. With no expected type the result
type is an unknown made outside the `match`. A branch solves it when the
type of its value mentions nothing the branch bound or refined. Otherwise
the unknown waits (section 2.3), the error is "cannot infer", and the
binding declares its type. There is no form that binds the indices by
name, as `in` does in Coq.

In each branch the scrutinee is its constructor. A name or a path is
refined in the whole context. Any other expression `e` is first a binding
with no name. Its occurrences in the expected type are read as that
binding and refined, where the abstracted type still checks; where it does
not, the expected type keeps `e`, and a type mismatch names what stayed
unrefined. The types in scope keep `e`: the hypothesis below covers them.
Inside the branch the binding is not unfolded: its value there is the
constructor.

**The hypothesis of a branch.** Every branch has a hypothesis with no name,
`Eq(e, .C(fields))`, between the scrutinee and the constructor it
matched. It is an erased binder of the branch, read by 3.1, 3.2 and the
casts of 3.4:

```
match length(items) {
    .Zero { ... }
    .Succ(n) { ... }       // hypothesis Eq(length(items), .Succ(n))
}
```

A field matched by `_`, or left out, is given a name the program cannot
write, so that the hypothesis can mention it. A binding with a pattern
(section 2.7) gets the same hypothesis. The hypothesis speaks of the value
the scrutinee had: a write inside the branch, to the scrutinee or to a
field of it, does not change what it says (section 2.10). A branch whose
unification stopped has the index equations as its hypotheses, and no
`Eq(e, .C(fields))`: that one would equate values of two different
types.

**Usage.** Taking a value apart is one use of it: a `1` scrutinee is
consumed. A runtime `match` on a runtime value is a use of it whatever its
constructors: `match t { .Tok { x } }` on `t: 1 Tok` consumes `t`, so a
token with one constructor and no field can be taken apart. Rule 5 of 1.3 is
about an erased value only, and a runtime value whose fields are all `0` at
the instance is still used once by the `match`. Each field it binds has the
class of its type (section 2.4). A name or a path is taken apart as it is.
Any other scrutinee is first a binding with no name. A catch-all branch does
not take the value apart: its name is the scrutinee itself, and a use of it
is a use of the scrutinee. Usage counts are computed per branch and every
branch must agree. A `match` with no branches agrees with any usage. Control
never gets past it, so an owned value still in scope is not lost there:
either the scrutinee never returns (`match abort(host, status = 1) { }`)
or the hypotheses are contradictory and this code does not run. A branch
that ends in such a `match` is a path like any other up to that point: what
it reads adds to what its path read before it. Only what it leaves unused is
excused, and only there. A `match` whose every branch ends that way never
returns itself, and excuses what all of them leave unused.

**Lending the scrutinee.** `match ref path` lends the scrutinee to be read:
its `1` fields bind as readers, its other fields as values, nothing moves,
and it stays whole (sections 2.10 and 4.6). Inside a branch `ref path` may
be lent again. `match mut path` lends it to be written: the pattern of the
branch moves out, one by one, the runtime fields it names, which are
`.Uninit` until the branch writes the whole back with `mut path = .Ctor(...)`,
and leaves the others in the cell (section 2.10). Without `ref` or `mut`, a
`match` consumes a `1` scrutinee.

```
match ref slot {
    .Some(value) { ... }   // value reads the field of slot; slot stays whole
    .None { ... }
}
```

**Patterns.** A pattern follows the class of the value it takes apart, as a
call follows the class of its callee (section 2.3):

- On a runtime value, a named field is `name = pattern`, or the bare
  `name`, which binds the variable of that name. An implicit field is left
  out, or is `name = pattern`. The entries are in the order of the
  declaration, the named ones first and the implicit ones after. A field
  left out stays in the value, reached by the paths of 2.10. When the value
  is not a name, a field left out stays in the binding with no name, and a
  `1` field there is a usage error at the binding. `name = _` is an error:
  leave the field out.
- On an erased value, a positional field takes a pattern, and `_` discards
  it. An implicit field is left out, or is `name = pattern` after the
  positional ones.
- A pattern whose entries are all left out is written bare, `.Yes`, as in a
  value.

```
.Vec(len, cap, buf) = vector;      // len_ok, cap_ok and buf_ok stay in vector
.LeStep(rest)                      // k is left out
.LeStep(rest, k = j)               // k is bound as j
```

An erased field matched by `_`, or left out, whose type has a goal form of
3.1, stays in scope as a hypothesis with no name. After
`.Yes = lower < upper else { ... };` the fact `Lt(nat(lower), nat(upper))`
is read by every later hole. A field whose type is no goal form is not a
hypothesis of 3.1. Left out, it still stays in the value, reached by a
path, and 3.2 reads it there: `.Vec(buf) = vector;` in `free` of `vec.lus`
leaves out `buf_ok`, and `vector.buf_ok` still says what `buf` holds.

Patterns may nest (`.Some(value = (got, same = found_eq))`): the core sees
one level and the surface expands nesting into chained matches. A
constructor still has one branch. The nested pattern becomes a `match` of
its own inside that branch, so it covers its type alone: `.Succ(.Succ(k))`
beside `.Zero` leaves `.Succ(.Zero)` with no branch, and the program writes
the inner `match`.

**Constructors.** A constructor in a pattern is `.name`, one of the
constructors of the matched type, with no look-through (section 2.3). In a
pattern the type is always known, so `Type.name` is an expression form
only. A bare name in a pattern is always a variable. `.nill` is an error
that lists the constructors of the type.

A variable or `_` as a whole branch, or as a branch after `else`, is a
catch-all: it takes the scrutinee as it is, refines no index, and `_`
needs the scrutinee to be of class `0` or `*`. A catch-all that covers
exactly one constructor is an error that says which constructor to write:
"`_` covers only `.None`; write `.None`", or "`other` covers only `.Cons`;
write `.Cons(_, _) as other`". A catch-all of two or more constructors is
allowed. A `_` on a field is never this error.

**`as`.** `pattern as name` names the whole value that the pattern to its
left takes apart, refined:

```
match items {
    .Cons(_, _) as whole { first(whole) }
    .Nil { .Nil }
}
```

`as` applies to the pattern immediately to its left, within one field:
`(a, b as c)` names `b`. One `as` stands on a pattern. It works in a
branch, in a binding with exits, and nested:
`.Some(value = (p, empty = fresh) as parts)`. Using the name is one use of
every field of the value (section 2.10). So an owned field left out of the pattern is used when the value is
used through the name; an owned field used both through the name and by
itself is used twice, and the error names the field; a `*` or `0` field may
be read both ways. `as` on a lent scrutinee names it lent. `as` at the head
of a `match` is a syntax error that says to put it on the branch.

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
the `;` of the last expression, or to add one. A block with a value where
none is expected is an error that says to add a `;`, or a `-> T` on the
function.

`{ x = e; rest }` binds `x` for the rest of the block. The binding is
transparent: the checker may unfold it. It is not recursive, and it only
creates: when `x` is already a local or a parameter in scope, `x = e;` is
the error "`x` already exists: write `mut x = e`" (LUS2032). There is no
shadowing of a local. A local may take the name of a top-level definition,
which it hides for the rest of the block (section 2.9).
Evaluation order is textual order. This is the only sequencing construct:
`puts(host, text = "a"); puts(host, text = "b");` prints `a` first.

**Writes.** `mut path = e;` writes the cell the path names (section 2.10):
`mut count = count + 1;`, `mut buf[i] = 0;`, `mut vector.len = len;`. It
is the one write there is: the cell lent `mut` for one statement and given
`e`. So the type of the cell may change when its layout does not
(LUS4016, section 4.6): `mut x = e` with `e` of another type of the same
layout leaves `x` of the type of `e`. Through a lend, `.deref` writes the
cell the lend lends, `mut w.deref = 5;`, and `mut w = e` writes the
variable `w` itself, which then lends another cell (section 4.6).

A write inside a `match` branch reaches the enclosing block. After a
`match` statement a written cell holds, on each path, what its branch left:
where the branches that fall through leave the same content, that content,
and otherwise the `match` of the scrutinee over what each branch left, so a
later `match` on the same scrutinee reads it back. A write inside a `loop`
body to a variable from outside is a `mut` lend that the body holds for
the whole loop: after the loop the variable's content is unknown, a fresh
erased value with no fact, unless it is a state of the loop, which carries
what the program says of it (section 2.14). A record may be invalid in the
middle of a change, one field written and the next not yet: a use of it as
a whole is checked in one go (section 2.10). A move, an argument by name, a
tuple field and a loop state keep `=`: they create, and write nothing.

A binding may declare its type, `name: T = e;`. A `0` at the head of `T`
makes the binding erased: `rest: 0 List(u64) = tail;`.

The value of a binding runs once and is counted once. Its result then
belongs to the binder, and is used at the class of the binder's type. When
the value is a variable or a path, that variable flows into the binder and
is counted at the binder's class by the tables of 1.1: `y: u64 = z` with
`z: 1 u64` is the usage error of 1.1, `z` used more than once, as
`plus(z, z)` is, while `n = spend(h)` counts `h` once whatever the class of
`n`. A
binding written `0` whose value may not end runs, and an owned value it
returns is dropped, which is a usage error at the binding (LUS4001).

A statement `e;` discards the value of `e`. A `1` value that nothing else
uses is a usage error; a `*` or `0` value is dropped. A statement whose
value is erased and whose type has a goal form of 3.1 leaves that fact in
scope with no name: `lemma(items);` is the instance of the lemma in scope,
as `_ = lemma(items);` would be.

A binding or a statement that computes a closed value of runtime class
writes `const` (section 2.15): `seed = const crc_step(crc = 255);`. A value
form needs none: `limit = 4096;`.

A lend bound in a block dies, on each path, after the last statement of
that path that mentions it at runtime, unless a value still alive holds it,
which its type then says (section 4.6):

```
r = ref buf.deref;
a = r[0];
mut buf[0] = 5;            // r is not mentioned after the line above: buf is not lent
```

A statement may bind a pattern instead of a name. Both forms are defined by
`match`, so indices refine, the branch hypothesis is in scope, and usage is
counted exactly as in 2.6.

- **Irrefutable binding.** `pattern = e; rest` is
  `match e { pattern { rest } }`. It is accepted when exactly one
  constructor can unify with the type of `e`:
  `(got = found, same = found_eq) = vec.get(ref vector, index = mid);`,
  `.Refl = proof;`.
- **Binding with exits.** `pattern = e else { branch* }; rest` is
  `match e { pattern { rest } branch* }`. The branches after `else` cover
  the other constructors, and each one is a value of the enclosing block:
  `.Yes = index < count else { .No { .None } };`.
- **A binding that lends.** `pattern = ref path;` and
  `pattern = ref path else { branch* };` lend the scrutinee as
  `match ref path` does (section 2.6): `.Some(value) = ref slot else {
  .None { ... } };`. `= mut path` lends it as `match mut path` does.

The convention is: a record whose fields are used one at a time is reached by
path, a record that ends here is taken apart with a binding, a real decision
between constructors that both continue is a `match`, and a decision where
one side leaves early is a binding with exits. A one-branch
`match` stays legal, because the binding is defined by it.

### 2.8 Termination

Code ends unless it says otherwise, and only a `loop` can say otherwise. The
core accepts one kind of recursion: structural recursion on an inductive
argument, the kind the recursor of the type can express. The argument of the recursive call is
a piece of the argument received. Applying a field of function type gives a
piece too: `fuel.below(less)` is a piece of `fuel`.

Exactly: the function recurses on one of its parameters, and the checker
takes the first one, in order, for which every recursive call passes. A
**piece** of that parameter is a variable that a pattern bound while taking
apart the parameter or a piece of it, at any depth, in a `match`, a binding
or a path; or a piece of function type applied to any arguments. A binding
`y = piece;` is a piece, because bindings are transparent. Nothing else
is: a piece that went into a tuple, a constructor or a call and came back
is not. In a cycle of forward declarations each function has its own
parameter, and every call inside the cycle passes a piece of the caller's
to the callee's. The checker tries the choices in order, the parameters of
the first function first, and takes the first that passes. The check is the
guarantee; the core keeps the function as it is written and does not
rewrite it into the recursor.

Recursion on a measure is built from that, in the prelude and not in the
core. `Acc(Lt, n)` says that every chain `n > m1 > m2 > ...` is finite. It
has one constructor, whose field gives an `Acc(Lt, m)` for every `m` below
`n`, and `wf_nat` proves `Acc(Lt, n)` for every `Nat`. A function that takes
`fuel: Acc(Lt, m)` and calls itself with `fuel.below(less)` recurses
structurally on `fuel`. `Acc` has one constructor and only `0` fields, so
rule 5 of 1.3 lets runtime code take it apart, and nothing of it is left at
runtime. The fuel is written, as a parameter or a state, or the checker
infers it (section 2.14).

`Acc(less, x)` is over any type and any order `less`, and `wf_nat` is the
case of `Nat` with `Lt`. Two measures, the first counting more, are a fuel over
pairs: `fuel = wf_lex(wf_nat, wf_nat, pair = (a, b))`, with `pair` by name
since it occurs in the result. A call owes `Lex`, which is
"`a` goes down, or `a` stays and `b` goes down", and a hole decides it as
that. `wf_lex` in the prelude proves that pairs are accessible when both
parts are. More measures nest, a pair in the place of one.

A written fuel on a `function` is a parameter with a default, so a call
from outside leaves it out and gets `wf_nat()` (section 2.3). A self call
writes it: a fresh fuel would not be a piece of the old one.

```
walk = function (node: Ref Node, rest: List(u64), fuel: Acc(Lt, length(rest)) = wf_nat()) -> u64 {
    ... self(node = next, fuel = fuel.below(shorter(tail))) ...
};

walk(node = ref first, rest = items);
```

A written fuel is part of the function's type. A fuel the checker infers is
not: the function takes the declared parameters. `unbounded` is for loops
only.

Such a function is total, so total code may call it, but the checker cannot
unfold it past the point where it takes an unknown `fuel` apart. Its type is
its specification.

A `function` that calls itself, directly or through a forward declaration,
must do so structurally, on a parameter or on a fuel, written or inferred
(section 2.14). Every occurrence of `self`, of a label, or of a forward
declared name inside its own cycle, has to be such a call: the name is not a
value there, so it cannot be passed to another function that would call it
back. Anything else is an error, and the message says to write a `fuel` or
a `loop`. A `loop` ends the same way, or says `unbounded` (section 2.14). A
missing proof of termination is never silent.

A definition **may not end** when it has an `unbounded` loop in it or
mentions a definition that may not end. A mention is enough, a call is not
needed: `apply(spin)` hands `spin` to someone who calls it. The checker works
this out; nothing is written on the definition. Such a definition runs, and
runtime code calls it freely. It is opaque to the checker: never unfolded,
not allowed in types, never erased, so it cannot stand for a proof. Without
that rule `function bad() -> Empty` with a loop that never leaves would prove
anything, since proofs are erased and never run. The error for such a use
names the `unbounded` loop it comes from. It never reduces: a `const` that
reaches it is stuck there, and a closed call of it runs as written
(section 2.15).

The same holds for an expression. An `unbounded` loop, or a mention of a
definition that may not end, is an error in an erased position. A binding
whose value may not end runs where it is written, whatever the class of its
type, and an owned value it returns is used like any other. So
`never: Empty = loop () unbounded { self() };` does not give a proof to the
lines after it. It runs, and they are never reached.

There was a keyword for this on definitions. The guarantee is only ever
dropped at a loop, and the word on the loop is visible where it happens.
Repeating it on every caller up to `main` said nothing more.

### 2.9 Modules and visibility

A file is a module. `pub` exports a name. On a type, `pub` on the definition
exports the type only (opaque outside: no construction, no `match`); `pub` on
a constructor exports that constructor. An exhaustive `match` needs every
constructor visible, so in practice a module exports all or none.

Private constructors by default is the rule that makes a resource leave a
module only through an exported function that consumes it.

**Roots and paths.** Every root the compiler is given is a directory with a
name:

```
lus check --root std=std --root app=src src/main.lus
```

The root names and the names of the prelude are a scope outside every file.
A definition or a local of the file hides one, so `std = 5;` makes `std.vec`
a field path on a `u64` in that file and touches no other. A path from a
root is `root.folder.file`: each name but the last is a folder, and the last
is a file `name.lus`. A path that ends in a folder, or names a file that is
not there, is an error at the path, with the directory that was looked in:
"`std` has no `vec`". A file is under one root, the one whose directory
contains it; when several roots contain it, the deepest directory names it.
Two roots with one name, or one directory under two names, are errors at
the command line. A file under no root is checked but cannot be reached. A
root is a directory and never a file, so a facade `std/std.lus` is reached
as `std.std`.

`std.prelude` and `std.machine` are always in scope: their `pub` names are
in scope bare in every file, below the file's own names. They are part of
the language already: the checker knows `Nat`, `Eq` and `Acc` by name, and
the operators are sugar for `std.machine`.

**A module is a value.** A path that ends in a file is a value. Its fields
are the `pub` names of the file: `std.vec.push`, and `vec.push` after
`vec = std.vec;`, are field paths (section 2.10). A module has no type that
can be written, so it stands only where no type is asked: the right side of
a definition, the head of a path, the right side of a pattern binding. It is
never a parameter or a field. Where a type is asked, the error is "a module
has no type: bind it, or reach a field". A root or a folder is the head of a
path and is not a value.

In the theory a module is the telescope of its `pub` names in dependency
order. A field that is a type is `0`, a function is `*`, and no field is
`1`. A field path on a definition reduces to the field, so `vec.push` is
`push` of `vec.lus`.

A definition that binds a module, `vec = std.vec;`, is a definition like
any other. Two in one file with one name are an error. A local named `vec`
hides it, as any local hides a top-level name. `pub vec = std.vec;`
exports it, and a client reaches `app.lib.vec.push`. A binding in a block
may bind a module or take names from one, as a definition does.

A `pub` definition whose value is a field of another module is a
re-export, and it is a definition and nothing else:
`pub Vec = std.vec.Vec;`. The type stays the type of `vec.lus`: its
constructors are found through the alias by the expected type, and it is
opaque where `vec.lus` makes it so. Errors print it as `vec.Vec`.

**A pattern on a module.** A tuple pattern takes names from a module
(section 2.13). Every field of a module is named, and the entries go in any
order, because a module has no layout:

```
(Ptr, Heap, alloc, free) = std.memory;
(join = mend, split) = std.memory;
```

A bare name binds the field of that name. `name = other` binds the field
`name` as `other`. `name = name` written out is an error that says to write
`name`. A field that is not listed is not bound; every field is `*` or `0`,
so not binding one drops nothing. A name that is not a field is an error
that gives the closest field: "`memory` has no `Hepa`". A name that is not
`pub` is the error of a name that is not `pub`.

`pub` before an entry exports the name the file binds: `(pub Vec, pub new) =
std.vec;` exports `Vec` and `new`, and `(pub join = mend) = std.memory;`
exports `mend`. `pub` in a pattern stands at the top level only. A pattern
on a module is allowed at the top level and wherever a pattern binding is.
It is the one pattern binding the top level takes. One name is a
definition, `max = std.ord.max;`: `(max)`, one bare entry, is not a pattern.

**The graph.** The graph of modules comes from name resolution, which needs
no types: a path whose head resolves to a root is an edge from the file to
the file the path ends in. A module is loaded when it is first reached. A
module reached while it is still loading is a cycle, and the error lists the
modules along it. A file that names itself through its root is a cycle of
one. A local or a definition named like a root hides it, and the path is
then a field path, not an edge. There is no rule on where in the file a
module is reached; the library binds its modules at the top.

**Seeing and naming.** The checker sees every module in the graph. A value
whose type mentions a module the file does not reach is held, passed and
returned like any other: `d = facade.make();` with
`make: function () -> bx.Secret` checks in a file that has no `bx`. Naming
the type needs the path: `bx.Secret` in a file that binds nothing from the
root of `bx` is an unknown name. A type is one by the file that defines it
and its name, so the same type reached through two paths is one type.

**A `pub` signature names `pub` things.** The type of a `pub` definition,
and the types of the fields of a `pub` constructor, mention `pub`
definitions only. A private definition in one is an error at the
declaration: "`make` is `pub` and its type mentions `Secret`, which is
not". A private name whose value is a `pub` name reachable from a root is
not a private definition, and may stand there: with `Heap =
std.memory.Heap;`, a `pub` signature of the file may mention `Heap`, and
the printer prints the `pub` path, `memory.Heap`. A field path through a
private constructor is allowed: `vector.len`
in the `room` of `push`, where the type `Vec` is `pub` and the client never
writes the path. Every error message prints a definition with its module,
`bx.Secret`, never bare.

**The prelude.** A definition of the file hides a name of the prelude, and
so does a name that a pattern on a module binds. `sym = Type;` in a file is
that file's `sym`.

- A constructor written `.name` needs nothing in scope, and `Type.name`
  needs the type in scope (section 2.3). The type's module has to export
  the constructor.
- A forward declaration is local to a file, so recursion never crosses one.

A root name that is also a name of the prelude: as the head of a path
the root wins, as a bare name the prelude wins. A root is a directory; a
name under a root is a file or a folder, never both; a root that is not
a directory, two roots with one name, one directory under two names, and
a name that is both a file and a folder are LUS1013. A folder, here, is a
directory that holds a module at some depth.

A label, `self` and `Self` are in scope in the body only: the
constructors of a `type`, the body of a `function`, the body of a
`loop`. The parameters, the result type and the start values of the
states are outside it.

### 2.10 Cells and paths

**A cell.** A binder whose type has a size is a cell: a parameter, a
local, a loop state. So is what a `Ptr` points to, and each element of an
array. The checker keeps the **content** of every cell: a value of
`Content(T)` of the prelude, which is `.Uninit` or `.Init(v)` with `v: T`.
A `0` binder has no cell.

```
pub Content = 0 type (T: Type) { pub Uninit, pub Init(value: T) };
```

The program writes `.Uninit`, and the checker writes `.Init`: a `T` where a
`Content(T)` is expected is its `.Init`, and so is a constructor `.C(...)`
of `T` where a `Content(T)` is expected, so `Eq(p.deref, .Node(item,
next))` reads `.Init(.Node(item, next))`. The printer shows `v`, never
`.Init(v)`.

- A binding `x = e;` makes a full cell. `alloc` makes an empty one
  (section 4.2). A parameter's cell, and every cell reachable from it
  through `.deref`, is full on entry, with a value the checker does not
  know, unless a parameter states its content with an `Eq` on its path:
  `empty: Eq(ptr.deref, .Uninit)`. A content stated for a `1` cell is what
  `free` needs.
- `x` where a `T` is expected reads the content, and the content has to be
  full. A read of a `*` copies and leaves it. A read of a `1` moves it out
  and leaves `.Uninit`, and the erased shadow of the value stays for proofs
  (rule 1 of 1.3). A read of a cell that is not full is the error "`x` is
  uninit since line 12, where it was moved" (LUS4005).
- `mut x = e;` writes `e` (section 2.7). The content has to be `.Uninit`,
  or of class `*`: a write over a full `1` would drop it. The type of the
  cell may change when its layout does not; a write that changes the
  layout is the error "`U` does not fit the cell of `T`" (LUS4016).
- A cell dies at the `}` of its scope, or at `free`. Its content has to be
  `.Uninit` or of class `*` then. Otherwise it is the error "`x` holds a
  `Vec`: it cannot be dropped", or "cannot be freed" (LUS4006).
- A cell that the type of a live value cites, or a cell inside it, is not
  written, moved, consumed or freed, and one that the type of a live writer
  cites is not read either (section 4.6).

In an erased position a cell is its content (rule 1 of 1.3). `.Uninit` is a
value of `Content(T)` and nothing else: it stands in facts and in
`[.Uninit; n]`, never as a runtime value (section 2.11).

```
y: u64 = 7;
z = y;                                         // copies: y is still 7
mut y = 8;                                     // writes

.Some(value = (p, empty = empty)) = alloc(state = mut heap, X = u64) else {
    .None { ... }
};
mut p.deref = 7;                               // empty says p.deref is .Uninit
seven = p.deref;                               // 7, and p.deref stays 7: u64 is `*`
free(state = mut heap, ptr = p);               // the cell is forgotten, as free asks

.Some(value = (p = slot, empty = empty)) = alloc(state = mut heap, X = Vec(items)) else {
    .None { ... }
};
mut slot.deref = numbers;                      // numbers moves in
mut numbers = slot.deref;                      // and out: slot.deref is .Uninit
free(state = mut heap, ptr = slot);            // .Uninit, as free asks
```

**Forgetting.** A content of class `*` may be forgotten. Where a fact or a
parameter asks `.Uninit` of a cell of class `*`, the checker empties the
cell first, and the fact then holds: that is the first `free` above. It is a
change of the content, as a write is, and not an equation. `Eq(.Init(v),
.Uninit)` is false and stays false.

A record cell is forgotten field by field. Where `.Uninit` is asked of it,
a `*` field is forgotten, and a `1` field must have been moved out already.
The cell is empty when every field is: `pop` in `chain.lus` moves `next`
out of the node, forgets `item`, and frees it.

**Paths.** A path is a variable followed by steps. There are three steps:

- `x.f`, the field `f` of a record content;
- `x[i]`, cell `i` of a content of type `Array(T, n)`;
- `x.deref`, the cell a `Ptr` or a lend points to.

A path names a cell, and always its own: `x` is the cell of the variable
`x`, whatever it holds, and a lend or a `Ptr` held there is a value in that
cell like any other. So `ref r` with `r: Ref Str` is a reader of the cell
of `r`, and `mut w = e` writes `w` itself (section 4.6). A path is read,
written and lent as a variable is.

A field or an index step goes through a `Ptr` and a lend, at any depth,
since neither has fields: `r.len` with `r: Ref Vec(items)` is the `len` of
the cell `r` lends, and `pp.f` with `pp: Ptr(Ptr(Node))` is the `f` of the
node. `.deref` is written where the whole cell is meant, so never before a
field or an index step: `p.deref.f` is the error "write `p.f`: the step goes
through the pointer", and `.deref` on what is not a `Ptr` or a lend is the
error "`x` points to nothing" (LUS2011). `rr.deref` with `rr: Ref Ref Str`
is the reader `rr` points to, and `rr.deref.deref` the string. `p` alone is
the word. `p` where a `T` is expected is a type error, never a coercion:
`p.deref` reads the cell.

A module is a value, and its fields are its `pub` names: `std.vec.push`,
and `vec.push` after `vec = std.vec;`, are field paths. A field path on a
definition whose value is a module reduces to the field (section 2.9).

**Records.** For a type with one constructor, and for a tuple, `v.field`
names one field of `v`. A path may go deeper: `v.inner.field`. It needs the
constructor to be visible (section 2.9), so outside its module a resource
still leaves only through an exported function.

**A record is its fields.** Usage is counted per path:

- `v.field` is a use of that path and of no other. A `*` or `0` field is read
  any number of times. An owned field is moved out, once.
- `v` by itself is one use of every field of `v`.
- Every owned path must reach exactly 1, and the branches of a `match` must
  agree path by path.

**Writing a field.** A local of scalar or record type holds its value
where the backend wants, in registers or in a slot. `mut v.field = e;`
writes that path, and only that path, and like every write it may change
the type. A use of `v` as a whole is the constructor applied to the fields
as they are now, checked in one go, so fields that depend on each other may
be replaced one after the other and the error, if any, is at the whole use.
A field that was moved out and not put back makes the whole use an error
that names the path.

What this adds to the core is projection: `v.field` is the field of a tuple
or of a constructor application, and is stuck on anything else. A type needs
it, since `Lt(nat(vector.len), nat(vector.cap))` has no block to bind the
fields in. There is no rule that makes `v` equal to its constructor applied
to its projections. A pattern binding, `.Vec(len, cap, buf) = vector;` or
`(first, second) = pair;`, is what teaches the checker that, and from there
on `vector.len` is `len`. A path is for a type with one constructor that
refines no index; any other value is taken apart with a binding. A lambda
that mentions `v.len` in a type captures that field and not `v`. At
runtime a path on a local is a register or a move.

A path is not a pattern (section 2.1). A result that goes to a path is
bound first and written after:
`(got, same = best_eq) = vec.get(ref vector, index = mid); mut best.item = got;`.

**A pattern on a lend.** A pattern goes through a lend as a field step
does, since a lend has no constructors. A pattern on a reader,
`.Vec(len, buf) = vector;` with `vector: Ref Vec(items)`, or `match ref`
(section 2.6), binds the `*` fields as values, the `1` fields as readers of
their cells and the `0` fields as values. Nothing moves. A pattern on a
writer, with `vector: Mut Vec(items)`, moves out of the cell the runtime
fields it names, each of which becomes `.Uninit`, leaves the others in the
cell, and binds the `0` fields as values. `mut vector.deref = .Vec(...)`
writes the whole back, and the write-back keeps the fields left in the cell
as fields of the whole:
`.Vec(cap, buf) = vector;` in `clear` of `vec.lus` leaves `len` in the
cell, a `*` field, and the write-back gives it `0`. The same holds of
`match mut`.
Section 5 makes the two nothing when the fields did not move.

**A record in memory.** A record in a cell is its fields in cells: `p.f` is
the cell of the field `f` inside `p.deref`, the address of `p` and an
offset, `&p->f` in C. Usage is counted per path exactly as above. A read of
`p.f` needs that field full, and a read of `p.deref` as a whole needs every
field full. A read of a `1` field moves it out, and that field alone
becomes `.Uninit`. After `mut x.f = e;` the content of `x` is the
constructor applied to the fields as they are now. After `mut x[i] = e;` it
is `update(content, nat(i), e)`.

A write to a field has to leave the fields after it well typed. When the
type of a later field mentions `f`, as `buf_ok` mentions `buf` in a `Vec`,
and 3.1 does not decide that it still holds, the write is the error
"`buf_ok` depends on `buf`: take `vector` apart" (LUS4007). A `mut` on a
path, `g(h = mut x.f)`, and a write to any path under `f`,
`mut x.f[i] = e;`, are a write to `f` for this rule. A write to a field of
a record cell whose content is `.Uninit` is refused (LUS4005): the record
is written whole.

Erased fields and fields with no size occupy no cell. A path to one is a
projection of the content, in erased positions only, and never a load. A
variant has a tag and is read whole.

A record that a write would break is taken apart, written, and put back.
`set` in `vec.lus`:

```
pub set = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: 0 Allocator(id),
    vector: Mut Vec(items, A = A) -> Vec(set_nth(items, nat(index), value), A = A),
    index: u64,
    value: T,
    in_bounds: Lt(nat(index), length(items)),
) {
    .Vec(len, cap, buf, len_ok = len_ok, cap_ok = cap_ok, buf_ok = buf_ok) = vector;
    mut buf[index] = value;
    same_len = length_set_nth(items, nat(index), value);
    stored = set_nth_append(
        items,
        [.Uninit; sub(nat(cap), nat(len))],
        nat(index),
        value,
        in_bounds,
    );
    mut vector.deref = .Vec(len, cap, buf);
};
```

`buf_ok` says `buf.deref` is `append(items, [.Uninit; sub(nat(cap),
nat(len))])`. The store makes it `update` of that at `nat(index)` with
`value`, and `stored` says that is `append(items2, [.Uninit; sub(nat(cap),
nat(len))])` with `items2` the `set_nth`: the `buf_ok` of the new `Vec`.
`same_len` gives its `len_ok`. Taking apart and putting back is nothing;
the write is one store.

**Arrays.** `Array(T, n)` is a type: `n` values of `T` at consecutive
addresses, `n: Nat`. It is a former of the prelude that the checker and
the backend know, as they know `Ptr`:

```
pub extern Array: function (T: 1 Type, n: Nat) -> 1 Type;
```

It has the class of `T`, by a rule of the checker, and `Array(T, 0)` is
`*`. Its layout is `n` times the layout of `T`, so as a local, a field or a
tuple entry `n` has to be a closed term, or it is the layout error of
section 5: "`Array(u64, count)` has no layout here: `count` runs; allocate
it". Behind a `Ptr` it may be anything: `alloc_array` gives
`Ptr(Array(T, nat(count)), id)`. Two array types have the same layout when
3.1 decides their lengths equal. `[e; n]` and `[a, b, c]` are its values
(section 2.11); there is no other spelling of the type.

The content of an `Array(T, n)` is a `List(Content(T))` of length `n`. The
checker knows that length, and it is the one equation of an array it takes
on trust, `array_len` of `memory.lus`:

```
pub extern array_len: 0 function (T: Type, n: Nat, a: 0 Array(T, n)) -> Eq(length(a), n);
```

A ghost of type `Array(T, n)`, as `a` is here, is its content, and so is an
array cell in an erased position. A `List(T)` where a `List(Content(T))` is
expected is the list of its full cells, `contents(items)`, and the printer
shows `items`.

`x[i]` with `i: u64` owes `Lt(nat(i), n)`, a hole of 3.1. The state at `i`
is `content_at(content, nat(i))`, brought to a constructor by the steps of 3.1.
`x[i]` and `x[j]` are one cell unless 3.1 decides
`Not(Eq(nat(i), nat(j)))`. A lend of `x[i]` beside a write to `x[j]`, or two
lends that it makes one cell, are then the error "`buf[i]` may be `buf[j]`,
written at line 8: neither equal nor apart is decided", with the
counterexample (LUS4008).

```
.Some(value = (p = buf, fresh = fresh)) = alloc_array(state = mut heap, count = 4, T = u64) else {
    .None { ... }
};                                             // fresh: Eq(buf.deref, [.Uninit; 4])
mut buf[0] = 10;                               // cell 0 of what buf points to
mut buf[1] = 20;
total = buf[0] + buf[1];                       // 30
x = buf[2];                                    // error: buf[2] is uninit
```

**`Ptr(T, id)`.** The pointer of the library, which the checker and the
backend know, as they know `u64`:

```
pub extern Ptr: function (T: 1 Type, id: Region = heap, whole: Whole = .Whole) -> 1 Type;
pub Whole = 0 type { pub Whole, pub Part(of: Nat, from: Nat) };
```

`Ptr(T, id)` is one word, the address of a cell of `T` that the allocator
with identity `id` gave. It is never null: `Option(Ptr(T, id))` is one word
too, `.None` the zero (section 5). It is of class `1`: it is the right to
free, it is freed once, by the `free` of that allocator (section 4.2), or it
is the error "`p` holds a cell of `heap`: it cannot be dropped". `id` is an
erased index, a `Region`: the declared constant `heap`, or the identity of
another allocator, and the type then mentions it (section 4.7). `whole` is
`.Whole` for what an allocator gave, and `.Part(k, o)` for a piece of an
allocation of `k` cells that starts at cell `o`. A piece is not freed: it
is joined back.

Every `Ptr` also carries the identity of its allocation: an erased index
that is never written and that unification finds. `alloc`, `alloc_array`,
`alloca` and an `extern` that returns a `Ptr` make a fresh one at each call.
`split`, `join`, `whole` and `resize` keep it. So two pieces of two
allocations never join.

`Ptr(T, static)` is of class `*`, by a rule of the checker: nothing frees
static memory or a device register. It needs `T` of class `*`, or two
copies would move one `1` out twice (LUS2019). Its content is never known:
a read of it is never checked for fullness, gives a value the checker knows
nothing of, and no fact is read from it; a write needs nothing, since the
hardware may change the cell with no write. Its reads and writes are
`volatile` (section 5). `extern UART0: Ptr(u64, static);` is a value form,
and so is a constant offset on it (section 2.15).

A `Ptr` moves as a word. Passing `p` passes the cell with its right to free.
`Ptr(Ptr(T, id), id)` is a pointer to a pointer, and
`Ptr(Array(Ptr(Node(id), id), n), id)` an array of them.

A `Ptr` that is a field of an erased value, or a ghost, names no cell of the
program: its `.deref` is stuck, and facts equate it (rule 1 of 1.3). `Holds`
in `chain.lus` says what a node holds this way:

```
Cons(
    p: Ptr(Node(id), id),
    item: u64,
    next: Option(Ptr(Node(id), id)),
    tail: List(u64),
    is: Eq(p.deref, .Node(item, next)),
    rest: Self(next, tail),
): Self(.Some(value = p), .Cons(item, tail)),
```

**Cutting and mending.** An array behind a `Ptr` is cut in two and mended
by externs of `memory.lus`, and moved by one more:

```
pub extern split: function (
    T: 1 Type,
    n: Nat,
    id: Region,
    w: Whole,
    buf: Ptr(Array(T, n), id, w),
    at: u64,
    fits: Le(nat(at), n),
) -> (
    left: Ptr(Array(T, nat(at)), id, part_of(w, n, 0)),
    right: Ptr(Array(T, sub(n, nat(at))), id, part_of(w, n, nat(at))),
    cut: Eq(left.deref, take(nat(at), buf.deref)),
    rest: Eq(right.deref, drop(nat(at), buf.deref)),
);

pub extern join: function (
    T: 1 Type,
    m: Nat,
    n: Nat,
    id: Region,
    k: Nat,
    o: Nat,
    left: Ptr(Array(T, m), id, .Part(k, o)),
    right: Ptr(Array(T, n), id, .Part(k, add(o, m))),
) -> (p: Ptr(Array(T, add(m, n)), id, .Part(k, o)), mended: Eq(p.deref, append(left.deref, right.deref)));

pub extern whole: function (T: 1 Type, k: Nat, id: Region, p: Ptr(Array(T, k), id, .Part(k, 0)))
    -> (q: Ptr(Array(T, k), id), same: Eq(q.deref, p.deref));

pub extern move_array: function (
    T: 1 Type,
    n: Nat,
    count: u64,
    same: Eq(nat(count), n),
    items: 0 List(Content(T)),
    src: Mut Array(T, n),
    dst: Mut Array(T, n),
    was: Eq(src.deref, items),
    room: Eq(dst.deref, [.Uninit; n]),
) -> (moved: Eq(dst.deref, items), emptied: Eq(src.deref, [.Uninit; n]));
```

`part_of(w, n, o)` is `.Part(n, o)` when `w` is `.Whole`, and
`.Part(k, add(o', o))` when `w` is `.Part(k, o')`: a piece of a piece names
the allocation and its own offset. `split` is an addition, one instruction.
`join` asks `right` to start where `left` ends, in one allocation, and
gives back one piece; `whole` gives back the right to free when the piece
is the whole allocation. Both are instructions that emit nothing.
`move_array` is `memmove` of `count` cells. `items` is a ghost of the
content `src` lends on entry, as `was` states. In its result `src.deref`
and `dst.deref` are the contents the two cells are left with (section
2.3), so `moved` says that `dst` holds what `src` held. These, the allocators of section
4.2 (`alloc`, `alloc_array`, `resize_array`, `free`, `free_array`),
`alloca`, `free_libc` and `array_len` are the trust boundary of memory:
the iterated separating conjunction of `array_v` of ATS, stated once.

```
// buf: Ptr(Array(u64, 4)), as alloc_array gave it
(left, right) = split(buf, at = 2);            // Ptr(Array(u64, 2), heap, .Part(4, 0)), and .Part(4, 2)
fill(n = 2, buf = mut right.deref, value = 1); // right.deref is [1; 2]
(p = joined) = join(left, right);              // Ptr(Array(u64, 4), heap, .Part(4, 0))
(q = whole_buf) = whole(p = joined);           // Ptr(Array(u64, 4)): the right to free again
```

**Writes in branches and loops.** Every write follows section 2.7, to a
local as to a pointee or an array: a write inside a `match` branch reaches
the enclosing block, with its content known per path, and a write inside a
`loop` body to a cell from outside leaves the content unknown after the
loop, a fresh erased value that a later write makes known again, unless a
state of the loop carries it. An array that a loop fills carries its
content as a `0` state (section 2.14).

**A type that holds a lend.** The type of a lend names the cell it lends
(section 4.6), and a `type` that holds a lend says which in its
parameters. The usual form takes the type of the field:

```
Token = type (Text: Type) { Token(text: Text, kind: u64) };
```

`Token(text = ref source, kind = 3)` is a `Token(Ref source)`, and while it
is alive `source` is not written; a function over tokens of any text takes
`t: Token(Ref Str)`. A type that speaks of parts of one cell takes a ghost
reader of it, and names the parts by paths through it:

```
Ends = type (src: 0 Ref Array(u64, 4)) { Ends(first: Ref src[0], last: Ref src[3]) };
```

`Ends(ref table)` holds two readers of cells of `table`. `Ref src` there
would be the cell of the ghost `src` itself, which has no address: the
error says to write `src.deref`. A reader in a ghost position locks
nothing; the fields that run are what lock.

**The one fact about memory the checker knows.** A record in a cell
occupies the cells of its fields, and an array of `n` cells is `n` cells
side by side. `Ptr` and `Array` are the two names it knows it for. It
cannot be a library: a library would state, for each record, where each
field is, in an `extern` written by hand, and a wrong offset there is a
memory bug inside the trusted base. Here a new record adds no `extern`. The
layout it relies on is the one of section 5: the runtime fields in the
order they are declared.

### 2.11 Literals

Decimal literals are typed by the expected type: `Nat` or `u64`. A `u64`
literal of `2^64` or more is an error. A string literal has type
`Ref Const Str`: a frozen reader of its bytes, which end in a zero byte, of
class `*` and static data (sections 2.15, 4.6). A literal is a value form
(section 2.15), so it never needs `const`.

**Lists and arrays.** `[a, b, c]` is a literal of `List(T)` or of
`Array(T, 3)`, by the expected type, and `[]` is the empty one. `[e; n]` is
`n` copies of `e`, which is `replicate(n, e)`. `e` has to be of class `*`,
or `.Uninit`: `n` copies of a `1` would be `n` copies of one resource, and
an `e` of class `1` is a usage error, `e` used `n` times (LUS4001). With no
expected type the error is "cannot infer the type of `[1, 2]`".
`[a, ..rest]` is not a pattern: the error says to write `.Cons(a, rest)`.

**`.Uninit`** is the content of an empty cell (section 2.10): a constructor
of `Content(T)`, found by the expected type. It is written in facts and in
`[.Uninit; n]`, never as a runtime value, so `x = .Uninit;` is an error,
a value of an erased type at runtime (LUS4002):

```
fresh: Eq(p.deref, [.Uninit; nat(count)])
```

`Nat` is declared in the prelude with `Zero` and `Succ`, and the checker
keeps closed `Nat` values in binary. `3` and `.Succ(.Succ(.Succ(.Zero)))`
are the same value, `match` sees `.Zero` and `.Succ`, and `pow2_64` is the
literal `18446744073709551616` instead of an extern. On closed values `add`,
`sub` and `half` compute in binary as well, so `sub(pow2_64, 1)` is one step
and not `2^64` of them.

The names the checker treats specially (`Nat`, `add`, `sub`, `half`, `nat`,
`Eq`, `Le`, `Lt`, `Not`, `List`, `length`, `Acc`, `wf_nat`, and the externs
`add_u64`, `sub_u64`, `half_u64`, `succ_u64`, `lt_u64`, `eq_u64` and
`add_u64_checked`) are the definitions of `prelude.lus` and `machine.lus`
themselves. A local definition with one of those names is just another
function, and an atom.

The checker knows two facts about `nat` from `machine.lus`. On a `u64` literal
it reduces to the same literal as a `Nat`, so `nat(1)` and `.Succ(.Zero)` are
definitionally equal. And decided arithmetic (section 3.1) assumes
`u64_bound` for every `nat(x)` it meets.

The seven externs of `machine.lus` that compute, the five the operators
stand for, `succ_u64` and `add_u64_checked`, reduce on literals to the
value their equation names, as section 2.15 states. `add_u64_checked` is

```
pub extern add_u64_checked: function (a: u64, b: u64)
    -> Result((sum: u64, same: Eq(nat(sum), add(nat(a), nat(b)))), Not(Lt(add(nat(a), nat(b)), pow2_64)));
```

Every other `extern` function has no equation and never reduces
(section 2.15).

### 2.12 Operators

Operators exist for machine integers only. The table is fixed: no user type
can use them and there is no overloading, so an operator is never a hidden
call. Each one is sugar for an extern of `machine.lus`, and each of those is
one instruction (section 5).

| Operator | Extern | Obligation, decided as in 3.1 |
|---|---|---|
| `a + b` | `add_u64` | `Lt(add(nat(a), nat(b)), pow2_64)` |
| `a - b` | `sub_u64` | `Le(nat(b), nat(a))` |
| `a / 2` | `half_u64` | none |
| `a < b` | `lt_u64` | none; the value is a `Dec` |
| `a == b` | `eq_u64` | none; the value is a `Dec` |

A field path binds tighter than every operator: `vector.len < vector.cap`.
`/` binds tighter than `+` and `-`, which bind tighter than `<` and `==`.
Arithmetic is left associative. `/` takes only the literal `2` for now.

`+` does not wrap and does not trap. It compiles only when the checker proves
that the sum fits, and when it cannot, the error is the counterexample. Where the
proof is not available the program calls the checked extern by name
(`add_u64_checked`) and handles the `Result`.

An operator expression is hoisted, left to right, into bindings in front of
the statement it appears in. `mid = lower + { upper - lower } / 2;` is

```
(diff = t1, eq = e1) = sub_u64(a = upper, b = lower);
(h = t2, eq = e2) = half_u64(x = t1);
(sum = mid, eq = e3) = add_u64(a = lower, b = t2);
```

with fresh names. The equations `e1`, `e2`, `e3` cannot be named by the
program, but they are in scope as hypotheses for every later hole. Code
that needs an equation by name, for a `cast` for instance, calls the extern
directly.

`{ upper - lower }` groups: a block with no statement inside an expression
is transparent, and its operators are hoisted in front of the statement the
block stands in. The body of a function, a lambda, a branch or a loop is a
block of its own: an operator in its last expression is hoisted in front of
that expression, after the block's own statements, so its equations stay in
scope where the names it mentions are: `.Some(value = x) { x + 1 }` binds
the sum inside the branch.

An operator in a type is an error: there is no statement to hoist it in
front of. Types speak of machine numbers through `nat` and the `Nat`
functions.

### 2.13 Tuple types

A tuple type is a list of binders in parentheses, one at least. It is how a
function returns several values:

```
extern succ_u64: function (x: u64, no_overflow: Lt(.Succ(nat(x)), pow2_64))
    -> (y: u64, eq: Eq(nat(y), .Succ(nat(x))));
```

- **Fields.** A later binder mentions an earlier one bare, as a parameter
  mentions an earlier parameter: `eq` mentions `y` above. Names resolve
  lexically, the innermost first, so a field with the name of something
  outside hides it from that point to the end of the tuple. To reach the
  outer name, rename the field. There is no self name. Inside a type
  everything counts 0, so an owned field may be mentioned without being
  consumed (rule 1 of 1.3).
- **Class.** A tuple type has the class of its fields, as a `type` with one
  constructor has (section 2.4). A mark in front states another one:
  `0 (got: T, same: Eq(got, stored))` is a ghost pair. A number is never
  applied, so `0 (` is a mark and not a call.
- **Values and patterns** follow the class of the tuple type, which is a
  callee like any other (section 2.3). On a runtime tuple type, a runtime
  field is `name = e` or the bare name, in the order of the declaration,
  and an erased field is left out and found, or written `name = e` after
  them. On an erased tuple type the fields are positional, and the ones
  that occur later are implicit. The same holds of a pattern (section 2.6):
  `(got = found, same = found_eq) = vec.get(ref vector, index = mid);`. A
  tuple value takes its type from the expected type, so it appears where one
  exists (a result, an argument, a binding with a declared type).
- **A default** on a field is the default of a parameter (section 2.3):
  `(count: u64, fuel: Acc(Lt, nat(count)) = wf_nat())`.
- **Equality is structural**: the same types in the same order, up to
  renaming of fields. Field names still serve for paths, `result.got`, with
  the rules of 2.10.
- **Not a resource.** Anyone can build a tuple. A resource stays a `type`
  with a private constructor (section 4.1); a tuple only carries resources.
- **Layout.** The runtime fields in order. `0` fields are gone, so
  `(y: u64, eq: ...)` is one register.
- **One field.** `(x: T)` is a tuple type of one field. It has the layout
  of `x`, and it is a type of its own: `(x: T)` is not `T`, and one where
  the other is expected is a type error whose message says to write
  `(x = e)` or `r.x`. Its value and its pattern write the field by name,
  `(x = e)` and `(x = p)`, on an erased tuple too, since `(e)` is the
  grouping error of section 2.1. A generator of tuple types gives `Unit` for
  a list of none: `()` does not exist.

A parenthesized list that stands as an expression or as a pattern is read by
its tokens alone, and nothing depends on the expected type:

| Entries | What it is |
|---|---|
| every entry `name : expr [= expr]` | a tuple type; `= expr` is a default |
| bare entries, `name = expr`, `name = pattern` | a tuple value, or a pattern |
| an entry with `:` beside one without | a syntax error |
| one entry `name = expr` or `name = pattern` | a tuple value, or a pattern, of one written entry |
| one bare entry | an error: a list of one bare entry is not a value, write `{ x }` |
| one entry with `:` | a tuple type of one field |

A tuple value or a tuple pattern of one written entry is the whole of a
tuple of one field, or one entry of a longer tuple whose other fields are
left out: `(got = got) = vec.get(ref vector, index);`. The expected type
says which. `()` does not exist. A tuple type where a value is expected is
an error that says "a tuple value writes a runtime field as
`name = value`". A tuple value where a type is expected, `(u64, u64)`, is
an error that says "a tuple type names its fields: `(a: u64, b: u64)`"
(LUS2036).

A tuple pattern on a module takes names from it, every field named, in any
order (section 2.9).

### 2.14 `loop`

```
loop (lower: u64 = 0, upper = count, upper_ok: Le(nat(upper), length(items))) {
    .Yes = lower < upper else {
        .No { .None }
    };
    mid = lower + { upper - lower } / 2;
    ...
    match key < found {
        .Yes { self(lower, upper = mid) }
        .No { self(lower = mid + 1, upper) }
    }
}
```

A `loop` is a function called where it is written. Its parameters are the
state, and a call to `self` is the back edge. `self` is the innermost
`loop` or `function`. The optional name after `loop` is a label, for a
nested loop that has to reach this one (section 2.2).

- **State.** A state is a parameter of the loop, and its `=` is where it
  starts. It has the class of its type, as every binder does (section
  1.1). A type may mention the states before it, so the list is a
  telescope, and the types together are the loop invariant. A state is
  written in one of four forms:
  - `name`: it starts from the variable of the same name, with its type:
    `vector` is `vector = vector`;
  - `name: T`: on a runtime state, the same with its type declared; on a
    state of class `0`, it is found by the checker at the entry and at
    every `self`, which may leave it out. `upper_ok` above is one: an
    invariant with no start value;
  - `name = e`: it starts at `e`, with the type of `e` as it stands;
  - `name: T = e`: it starts at `e`, at the type `T`.
- **Start values.** The states before a state are in scope in its start
  value, as variables, and hide the names outside. A state's own name in
  its start value is the outer one, so `vector` is still `vector = vector`.
  The type of a state is the type of its start value under those
  variables, and the entry checks it at the start values:
  `fuel = wf_nat(n = sub(nat(count), nat(i)))` mentions the state `i`.
- **What may be left out.** Write the type when it mentions another state
  (`upper_ok` speaks of `upper`, not of `count`) and when `e` is a literal.
  A type that was left out and turns out too narrow is never unsound: the
  first call that does not fit is a type error.
- **The result.** A `loop` writes no result type. Its result is the
  expected type, the same at every turn: an exit gives a value of that
  type, and `self` gives what the next turn gives. With no expected type
  the result is an unknown made outside the loop, as for a `match`
  (section 2.6), and a binding with a type gives one where it is needed:
  `index: u64 = loop (...) { ... };`. Where no value is expected, every
  exit of the loop has none, and the loop is a statement. What the result
  depends on from turn to turn is a state of class `0` with no start
  value.
- **Continue and exit.** A call to `self` gives a new value to every state
  and jumps to the top. A loop is a runtime callee wherever it stands
  (section 2.3): a state that runs is written by name at every `self`,
  `self(lower = mid + 1, upper)`, and a state of class `0` is left out and
  found, or given as `name = e`.
  Any other value in tail position leaves the loop and is the value of the
  loop. There is no `break` and no `continue`: a binding with exits
  (section 2.7) leaves early, and `a && b` of C, where `b` needs the proof
  of `a`, is two of them in a row. Several values leave as a tuple. The
  example after this list has both ways out. A loop with no exit has the
  type that is expected, whatever it is, since no value ever has to fit
  it: `abort` in `effects.lus` is such a loop at `Empty`. With no expected
  type, the error is "cannot infer".
- **Tail position.** A loop's `self`, or a loop's label, may be called in
  tail position only, and anywhere else it is an error. It is not a value:
  it cannot be passed or stored. The tail positions of a block are its last expression,
  or its last statement when the block has no value, the branches after `else` of any binding with exits in
  it, and, when the last one is a `match`, a block or a `loop`, the tail
  positions of each branch body, of that block, or of that loop's body. An
  argument is never in tail position, and neither is the body of a lambda.
  An operator inside the call is hoisted in front of it (section 2.12) and
  does not move it. No destructor runs after a call, so a call in tail
  position is always a real tail call.
- **Nested loops.** A loop that is the last statement of another loop's
  body may call the outer loop's label in its own tail positions. That call
  gives every state of the outer loop a value by name and jumps to the
  outer head, as `self` does for the inner one. For the inner loop it is an
  exit; for the outer one it is a call to its name and owes what a `self`
  of the outer loop owes. An inner loop bound to a name,
  `row = loop (...) { ... };`, is not in tail position and cannot jump.
- **Capture.** The body runs many times, so it captures the `*` and `0`
  variables of the enclosing scope, a reader and a writer among them (the
  uses of one turn of a writer come before the next, section 4.6). What
  does not change is captured (`items`, `key`). What is owned is state.
- **Writes.** A write inside the body to a variable from outside is a
  `mut` lend the body holds for the whole loop: it reaches the enclosing
  block, and after the loop the content is unknown, a fresh erased value
  with no fact (section 2.7). What the program knows of it goes in a state
  instead, and what the loop computes comes out in its value, as `found`
  does in the nested example below. An array filled by a loop carries its
  content as a `0` state (section 2.10).
- **Cells and lends.** A state with a size is a cell (section 2.10), and
  `self` moves its content. An array being filled is a state whose
  invariant says how far it is filled. A lend made outside the loop and
  used inside dies after the loop. A lend made inside the body dies inside
  the body, on every turn, unless the body stores it in a state; then the
  state's type cites the cell, and the cell is lent as long as the loop
  runs and the state lives after. A lend of a cell of the body stored in a
  state is refused at the `self` that carries it. An owner with a lend
  alive is not a state that `self` moves. A `Ptr(T, stack)` is never a
  state (section 4.2).

```
loop (
    i: u64 = 0,
    buf,
    done: List(u64) = .Nil,
    filled: Eq(buf.deref, append(done, [.Uninit; sub(n, nat(i))])),
) {
    ...
    mut buf[i] = value;
    self(i = i + 1, buf, done = snoc(done, value), filled = ...)
}
```

An invariant is a state of class `0` with no start value, and the result
type may depend on the states through it:

```
// Seq(T, n): a list of length n, spec data
filled: Seq(T, m) = loop (k: Nat = m, j: Nat, acc: Seq(T, j) = .Nil, inv: Eq(add(k, j), m)) {
    match k {
        .Zero { acc }                                           // inv is Eq(j, m) here: 3.4 casts acc
        .Succ(rest) { self(k = rest, acc = .Cons(item, acc)) }  // j by unification, inv by 3.1
    }
};
```

`j` is found at the entry from `.Nil` and at each `self` from the type of
`acc`. `inv` is proved at the entry, `add(m, 0) = m`, and at each `self`
from the `inv` before it. At the exit it is the equation the cast of 3.4
uses.

**How it ends.** A `loop` that says `unbounded` owes nothing. A `function`
with a body, or a `loop` that says nothing, that calls itself is accepted by
the first of these that holds:

1. **Structural.** The checker takes the first parameter, in order, for
   which every self call passes a piece (section 2.8). A parameter or state
   `fuel: Acc(less, x)` is a parameter like any other, and
   `fuel.below(p)` is a piece of it. So a loop over a list is structural on
   the list, and a loop over any well-founded order is structural on its
   fuel.
2. **Inferred measure.** Otherwise the checker tries a fixed list, in this
   order, and takes the first one that goes down at every self call:
   `sub(nat(b), nat(a))` for each test `a < b` in the body with a side that
   leaves; `nat(x)` for each `u64` state or parameter; `x` for each `Nat`
   one; `length(x)` for each `List` one. The fuel is then made by the
   translation below. The list is finite and each check is decided, so
   this is a hole like any other. It is tried for one function or one
   loop: a cycle of two or more forward-declared functions that no
   parameter proves writes its fuel.
3. **Error.** "Cannot prove that it ends": what was tried, the
   counterexample of the best candidate, and the two ways out, a written
   `fuel` or `unbounded` on a loop. With `self(lower = mid, upper)` in
   place of `mid + 1` above, the counterexample is `lower = 0, upper = 1`.

The fuel the checker finds is erased, so which measure it found changes
nothing that runs. The measure on entry is also a bound on the number of
turns.

A written fuel is a state or a parameter. It starts from `wf_nat` with the
measure, `fuel = wf_nat(n = length(rest))` in a loop head and
`fuel: Acc(Lt, m) = wf_nat()` in a parameter list (section 2.8), and
every `self` writes it:

```
loop (node, rest, fuel = wf_nat(n = length(rest))) {
    ...
    self(node = next, rest = tail, fuel = fuel.below(shorter(tail)))
}
```

Write the fuel when the bound on the turns should be read in the source,
when the measure is not in the list above, when the proof that it goes down
is a lemma and not arithmetic, or when the order is not `Lt` on `Nat`.

**`unbounded`** has no measure and owes nothing. It stands on a `loop` only,
after the state list. It is for a loop with no proof that it ends: a
server, or a loop that waits for a command to stop. It may still leave. It
makes the definition around it one that may not end (section 2.8).

```
found: Option(u64) = loop (index: u64 = 0) {
    .Yes = index < count else {
        .No { .None }                           // leaves: not found
    };
    (got = item, same = item_eq) = vec.get(ref vector, index);
    match item == key {
        .Yes { .Some(value = index) }           // leaves: found
        .No { self(index = index + 1) }         // goes around
    }
};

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

serve = function (host: Ref Host) {
    loop () unbounded {
        .Some(value = command) = poll(host) else { .None { self() } };
        match command {
            .Stop { }
            _ { self() }                                  // Command has more than two constructors
        }
    }
};
```

`loop` adds nothing to the core. With `m` the measure the checker found,

```
loop (x1: T1 = e1, ..., xn: Tn = en) { body }
```

is the function

```
function (x1: T1, ..., xn: Tn, fuel: Acc(Lt, m)) -> R {
    body
}
```

with `R` the result of the loop, applied to the start values and
`wf_nat()`, where every `self(a1, ..., an)` in `body` is
`self(a1, ..., an, fuel = fuel.below(_))`. `Acc` and `wf_nat` are in the
prelude (section 2.8). A `function` whose measure the checker found is the
same translation, on an inner function that the declared one calls with
`wf_nat()`, so its callers see the declared parameters. An `unbounded` loop
is the same without `fuel`, and it is the one recursion the core takes on
trust not to be structural.

### 2.15 Constants and keys

`const e` says the checker computes `e`, and nothing more. `Const T` is the
type of a `T` the checker computed. A key, `name: Const T`, is given such a
value at every call, and the definition is compiled once per value. A
function whose result is `Const U` runs in the checker at every call. `0`
does not change: it says what is not in the running program, and a ghost
may depend on the input (section 1.1).

**Grammar.** `const` is a prefix of an expression. It binds tighter than an
operator and looser than an application: `const f(x) + y` is
`{ const f(x) } + y`, and `const { f(x) + y }` covers both. With other
prefixes it stands last: mark, `ref` or `mut`, `const` (section 2.1).
`Const T` is a type (section 2.1). It stands at the head of the type of a
binder, where it makes the binder a key or, in a function the checker
runs, a binder of that function; at the head of a result, where it makes
the function one the checker runs; as the content of a reader,
`Ref Const T`; and at the head of a reader, `Const Ref T`. Anywhere else it
is an error (LUS2018), as `0 u64` is only at the head (section 1.2).

**One modality.** `const e` has the type `Const T` when `e` has the type
`T`, and a value form of `T` fits `Const T` too. A value of `Const T` stands
wherever a `T` is expected, and the code receives its value form: a key is
compared, `n == 0`, as any `u64` is. A `T` never stands where a `Const T` is
expected unless the checker computes it: a term that mentions a runtime
variable there is LUS2030. So what the checker computed may reach the
running program, and what the running program computes never reaches the
checker.

**Value forms, and what is closed.** A **value form** is a literal, a
string, a constructor or a tuple applied to value forms with its erased
fields dropped, a lambda (it captures erased variables only, section 2.5),
the name of a function, a type (`Type`, a `type`, a function type, a tuple
type), an `extern` value with a size, or a path or a constant offset on
one: a constant offset on `UART0`, a `Ptr(u64, static)`, is an address
constant the linker resolves, as in C.

A term is **closed** when it mentions no runtime variable: a parameter, a
loop state or a name bound by a pattern, of class `1` or `*`. An erased
binder is not one, so a record of lambdas built from erased arguments only
is closed, and its lambdas are code addresses. Top-level names are not
variables. A binding is transparent (section 2.7), so a name bound to a
closed term is closed, and a pattern on a closed value form binds closed
names. A key is not a runtime variable, and neither is any other binder of
type `Const T`.

`const e` normalizes `e`. When the normal form is a value form, that is the
value of `const e`. Otherwise it is an error that names the head that
stopped it (LUS2029): "stuck at `input`, a parameter", "stuck at `puts`, an
extern with no equation", "stuck at `spin`, which may not end". The
evaluation has a limit of 10,000,000 steps, and a `const` cut short there
is a limit of the compiler, not of the language (LUS9005, section 8).

**In runtime code.** A value of `Const T` that runtime code receives is
materialized, and the code receives the value form:

- Class `*`: an immediate at each mention. A record of `*` fields is its
  fields as immediates, and a function is its code address. A `const` of
  more than a few words, a table, is copied at each mention. To read it in
  place the program binds the frozen reader, `table = ref const
  crc_table();`, static data (below and section 4.6). A string literal is
  such a reader already, a `Ref Const Str` (section 2.2). Until the backend
  has an emitter for constant data, `ref const e` on anything but a string
  literal is refused as a limit (LUS9004, section 8).
- Class `1`: a fresh value at each mention, consumed once as any `1`. It is
  always a constructor with no token inside, because a token has no value
  form.
- Class `0`: nothing at runtime, but the value is closed, so a type stuck on
  it has a layout, and a `match` on it in runtime code is decided.

A materialized value is copied into every place it stands, so it holds no
token and no lend of the checker's memory (below): either would be one
resource in many places. One that does is LUS2035. This is why a key is
never a writer: `x: Const Mut T` on a function that runs is LUS2018, "a key
is copied into every copy of the body, and a writer is unique". Inside what
the checker runs nothing is materialized, and a `Const` is used at its class
like any value.

**The frozen reader.** `ref const e` is a reader of computed content: the
checker computes `e`, the value goes into read-only static data, and the
reader reads it there. Its type is `Ref Const T`, of class `*`, and it never
dies: no owner waits for it (section 4.6). It is the one spelling of the
frozen reader, and there `const` is allowed on a value that is `Const`
already: `ref const n`, `ref const crc_table(poly = 3988292384)`. A
`Const` has no cell in runtime code, so `ref n` and `mut n` on one there
are LUS2035: "`n` is computed and has no cell here: write `ref const n`, or
call a function the checker runs". `Mut Const T` is LUS4015: nothing
computed is a cell that runtime code writes.

`Const Ref T` is a reader whose address the checker knows: a symbol and a
constant offset, never a number, since the linker and the loader choose the
number. Only static memory has such an address. As a key it compiles the
body once per address.

**A closed computation.** A maximal subterm of runtime code, of class `1`
or `*` in a runtime position, that is closed and is not a value form is a
**closed computation**. Without `const` it is an error at that subterm
(LUS2028): "`crc_step(crc = 255)` depends on nothing: write
`const crc_step(crc = 255)` for the checker to compute it, or give it an
input". A value form is never this error, so `x = 4096`,
`origin = .Point(x = 0, y = 0)` and `f = function (n) { .Succ(n) }` write
no `const`. A call that reaches an `extern` with no equation, or a
definition that may not end, is not a closed computation: nothing could
compute it, so it runs as written.

"Maximal" means the `const` goes on the largest closed term:
`crc_step(crc = 255) + crc_step(crc = 1)` takes one `const` on the sum. A
runtime variable between two closed computations separates them, and the fix
is a binding. Several constants from one `const` are a tuple, bound with
its type so that the tuple has one (section 2.13), and a pattern:

```
limit = 4096;                                  // a value form: an immediate
limit = const { 4000 + 96 };                   // the checker adds: an immediate 4096
limit = 4000 + 96;                             // error: depends on nothing
k = const { crc_step(crc = 255) + crc_step(crc = 1) };
total = next + k;
both: Const (mask: u64, seed: u64) = const (mask = low_bits(bits = 12), seed = crc_step(crc = 255));
(mask, seed) = both;
```

**What adds nothing.** `const` inside `const`, `const` on a value form, and
`const` on a term of class `0`, a type, a proof, a `Nat`, add nothing and
are errors, as a mark equal to the class is (section 1.2, LUS2018). A term
of class `0` is the checker's by its class and never writes `const`. The one
place `Const` says something about a `0` type is a key, and the one place
`const` stands on a value form or on a `Const` is `ref const e`, where it
makes the reader frozen.

**Keys.** A binder `name: Const T` of a function that runs is a **key**. At
a call it is written as an implicit binder is: left out and found, or
`name = e` (section 2.3). The term found or written has to be closed, and
the checker computes it as `const` computes: its value form is the key's
value. A closed term that is stuck, `t = read(); scan(input = x, n = t)`,
is an error at the call (LUS2029, naming the head), since no copy of the
body could be compiled for it. So a key of class `1` is a constructor with
no token inside, as a `const` of class `1` is. A term that mentions a
runtime variable of the caller is an error at the call (LUS2030): "`n` is a
key: give it a constant", and for an instance, "`ord` is a key: give it an
instance, `ord = ord.of_u64`", with the instances of that type in scope
listed. At the call a key is erased: nothing is passed, and the value is
chosen.

The definition is compiled once per value of its keys, together with its
`Type` binders. Inside the body a key is a closed value of its type. It
stands as an immediate. A `match` on a key of an inductive type is decided
per instance and compiles to the branch taken. A key of `u64` is compared,
`n == 0`, and the `Dec` is closed. A `const`, or a key's argument at a
call, that is stuck only at keys of the definition is computed in each
copy, once the keys have their values; one that is still stuck there is
LUS2029 at that copy. A type stuck on a key has a layout. `T: Type` and a
binder of a family of types are keys without the word. A key of class `*`,
`n: Const u64`, is Rust's `const N: usize`. A key of class `0` is a value
the layout of a runtime binder may depend on. A key of class `1` is
allowed, and is a fresh value at each mention. An instance of a trait,
`ord: Const Ord(T)`, is a key whose fields are code addresses, so every
call through it is direct (section 4.7). A default on a key is closed by
its rule (section 2.3) and is allowed. `0` on a key is an error: a key is
erased at the call already.

A definition has one body per distinct value of its keys reached from
`main`, as per `Type` argument, and that is code size: a key that takes many
values is an input, not a key. A self call, or a call inside the cycle of
forward declarations, passes every key unchanged, as it passes `T`
(LUS6004). A computation over a key's value is a `const`, not a recursion.

```
scan = function (input: u64, n: Const u64) -> u64 {
    step = const crc_step(crc = 255);   // an immediate
    next = crc_step(crc = input);       // runs
    base = crc_step(crc = n);           // error: closed, since n is a key; write const
    bad = const crc_step(crc = input);  // error: stuck at input
    ...
};

scan(input = x, n = 8);                 // scan compiled for n = 8
```

**Constants that change.** A local of type `Const T`, `n = const 4;` or
`n: Const u64 = 4;`, is a constant: it has no cell in runtime code, and
each mention is its value as it is there. `mut n = e` writes it in the
checker. `e` has to be closed, and the write has to stand on a path the
checker decides: not in a branch of a `match` on a runtime value, and not
in the body of a loop that runs, where the value after it would depend on
the input (LUS2034). A key is written the same way. A local bound to a
value form with no `Const`, `count = 0;`, is a cell like any other.

```
n: Const u64 = 4;
scan(input = x, n = n);                 // scan compiled for n = 4
mut n = const { n + n };
scan(input = x, n = n);                 // and for n = 8
```

**The checker's memory.** Under `const`, and in a function the checker runs,
the checker has memory of its own: cells, `ref` and `mut`, `Ptr`, with the
layouts of the target (section 5). The allocators of `memory.lus`,
`alloc`, `alloc_array`, `resize_array`, `free` and `free_array`, and
`alloca`, have equations there, as the externs of `machine.lus` have on
literals, so `Vec`, and an allocator written in Luminus over `malloc` or
`alloca`, run there unchanged. `memory.checker_heap` is a function the
checker runs that gives the state of the checker's `malloc`, and
`memory.close_checker_heap` closes it. Tokens move and are counted as in
any code, and a materialized value holds no token, so every allocation made
there is freed before the value leaves. An `extern` with no equation is
stuck there, and so is a term that asks for the number of an address of the
checker's memory, which the running program never has. A `ref` or a `mut`
of a cell of the checker's memory is allowed in what the checker runs and
nowhere else (LUS2035).

**Functions the checker runs.** A function whose result type is `Const U`
runs in the checker at every call, as a `consteval` function of C++ does.
A call writes no `const`. Each runtime binder of such a function is a
`Const`, or its declaration is LUS2033: "`f` runs in the checker: write
`x: Const u64`". Every argument is then closed, and a binder may be a
`Const Mut T`, a `Const Ref T` or a token of the checker's memory, which
never reach runtime code. Its body runs with the checker's memory. A call
stands on a path the checker decides, as a write to a constant does
(LUS2034), and its result is materialized where runtime code uses it. A
function that only changes what it is lent returns `Const Unit`:

```
bump = function (x: Const Mut u64) -> Const Unit { mut x.deref = x.deref + 1 };
crc_table = function (poly: Const u64) -> Const Array(u64, 256) { ... };

n: Const u64 = 4;
bump(x = mut n);                        // runs in the checker: n is 5
table = ref const crc_table(poly = 3988292384);
```

`const e` still calls any function in the checker, once, where the program
asks. A function with a `Const` result is one that only the checker runs.
A function whose result is a type is the checker's already (section 2.5),
and its body may use the checker's memory the same way.

**The top level.** A definition at the top level follows the rules of this
section with no runtime variable in scope, and section 2.2 states them.

**What the checker evaluates.**

- An extern of `machine.lus` applied to literals reduces to the value its
  equation names: `add_u64(a = 4000, b = 96)` is `4096` with the proof
  `.Refl`, `lt_u64(a = 3, b = 4)` is `.Yes`, and so for `sub_u64`,
  `half_u64`, `succ_u64` and `eq_u64`. `add_u64_checked(a, b)` reduces to
  `.Ok` of the sum when it fits and to `.Error` when it does not, and the
  `.Error` carries the refutation `Not(Lt(add(nat(a), nat(b)), pow2_64))`
  in its type, so the checker has no rule of its own for it. These are
  among the names the checker treats specially (section 2.11). Equality
  changes with them: `nat(add_u64(a = 1, b = 2).sum)` and `3` are equal by
  computation, not by the equation of the call.
- The allocators and `alloca` reduce in the checker's memory, as above.
- Any other `extern function` has no equation and never reduces. A `const`
  that reaches it is stuck at it, and a closed call of it in runtime code
  runs. Whether a call reduces is read off signatures and never off a body.
- A definition that may not end never reduces (section 2.8). A `const` that
  reaches one is stuck at it, and a closed call of it runs.
- Everything else reduces as the checker reduces erased code, bodies of
  runtime functions included: `loop`, `match` on a `Dec`, tuples, field
  paths, writes to the checker's cells.

**What stays.**

- `0`, and rule 1 of 1.3: in a type or a proof every variable counts 0, and
  `const` is not looked at there either.
- The inference of 1.2 for a result of unknown class: a runtime mention of a
  `const` value is not a runtime use of a variable of class `0`, so a
  definition that mentions one is not inferred erased by it.
- Section 2.7: a binding is transparent, which is what makes a bound closed
  term closed.
- Nothing about `1` and `*` in code that is not closed. What runs, runs.

## 3. Proofs

A proposition is an inductive type. A proof is a value of it, in an erased
position. Proofs come from five places:

- library lemmas: total definitions, checked like any other code. The prelude
  proves every lemma it states;
- a runtime decision: a function returning `Dec(P)`, whose `.Yes` branch
  brings an erased proof of `P` into scope and whose `.No` branch brings an
  erased refutation. At runtime `Dec` is one tag;
- a `match`: each branch refines the context by the indices of the
  scrutinee's type, and has the hypothesis `Eq(e, .C(fields))` between the
  scrutinee and its constructor (section 2.6);
- a declaration whose type is a proposition: an assumption about the
  machine, such as `u64_bound`. These are the only unproved statements in a
  program;
- a hole `_`, for what the checker decides: linear arithmetic (section 3.1),
  `Empty` from the hypotheses (3.1), equalities (3.2) and `NoSize` (3.3). A
  hole whose type is a function type to one of those is decided the same
  way, under the parameters, which are hypotheses like the rest of the
  scope: the laws `trans` and `total` that `ord.of_u64` leaves out are found
  so (section 4.7).

Carrying a proof next to a value is a tuple with a `0` field:
`(got: T, same: Eq(got, stored))`. It erases to just the value.

Transport is `cast`: `match eq { .Refl { value } }` on an erased `Eq`,
allowed by rule 5 of 1.3, compiling to `value`.

### 3.1 Decided arithmetic

A hole `_` in an erased position (section 2.3) whose expected type is
`Eq(a, b)` over `Nat`, `Le(a, b)`, `Lt(a, b)`, `Not` of one of these, or
`Empty`, is decided by the checker instead of being read as a proof:
`mid_ok: Lt(nat(mid), length(items)) = _;`. A `Lex` over these (section 2.8)
is decided as its two cases.

- **Terms.** `Nat` literals, `.Zero`, `.Succ`, `add`, `sub` (truncated) and
  `half` are interpreted. Any other term of type `Nat` is an atom:
  `nat(len)`, `length(items)`.
- **Hypotheses.** Every erased variable in scope whose type has one of the
  goal forms; every such field that a pattern matched with `_` or left out
  (section 2.6); the erased fields of a record in scope (section 2.10); the
  equations that operators leave behind (section 2.12); the fact a
  statement `e;` leaves (section 2.7); and the hypotheses of each branch:
  its `Eq(e, .C(fields))` and the index equations that unification left
  open (section 2.6). An `Eq` between terms that are not `Nat` identifies
  atoms: with `Eq(a, b)` between two `u64` in scope, `nat(a)` and `nat(b)`
  are one atom. A `Not(Eq(a, b))` between two `u64`, which is what the
  `.No` branch of `==` gives, says that `nat(a)` and `nat(b)` differ.
  `nat_inj` in `machine.lus` is the assumption behind that reading.
- **Built in.** `Lt(nat(x), pow2_64)` for every atom `nat(x)`.
- **When.** The goal is decided last, after unification has fixed the
  expected type, so a hole can stand for a field or an argument whose type
  depends on its neighbours.

A fact that `_` matched, or that a pattern left out, is a hypothesis as a
named one is, with no name: it cannot be mentioned, and `_` still binds
nothing. A field whose type is not a goal form, a proof of `Acc` or a lemma
about `List`, is not a hypothesis here: the procedure could not read it.
Left out by a pattern, it stays in the value, and 3.2 reads it by its path
(section 2.6); a fact outside both is used by name, through a lemma.

`Empty` has no atoms, so every hypothesis is set aside from it, and what is
decided is that the hypotheses contradict each other. `absurd()` asks it
(section 2.6). The certificate refutes the hypotheses alone, and the
counterexample is a model of them.

This fragment is linear integer arithmetic with division by a constant, which
is decidable. A hole of these types therefore has two outcomes and no third:
the goal holds, or the error is a counterexample, an assignment of numbers to
the atoms that satisfies the hypotheses and breaks the goal. There is no
timeout and no heuristic, and a goal outside the fragment (a product of two
variables, a fact about `List`) is rejected for that reason and proved by a
lemma as before.

The procedure always ends, and its cost is said here. `sub` is truncated, so
each `sub` in play is two cases, and in the worst case the work doubles
with each one. Two things keep it small, and neither loses a proof. A `sub`
is split only when the goal is not decided without it. And the hypotheses
that share no atom with the goal, directly or through other hypotheses, are
set aside and only checked for a contradiction among themselves. `half(n)`
costs one unknown `h` with `2h <= n <= 2h + 1`, and no case. A fact with no
name is a hypothesis like the others, so it is never free: a `Not(Eq)` or a
truncated `sub` in it is a case split in whichever group it lands. The
repair for a slow goal is a lemma, as for a named fact.

Atoms are opaque, so a counterexample may give `length(items)` and
`length(.Cons(item, items))` numbers that no list has. The goal is then true
and outside the fragment: the missing fact is a lemma, and once it is in
scope as a hypothesis the hole closes.

The error lists the hypotheses it read by name, and one with no name by
where it comes from: "the proof of `i < n` bound by `_` at line 12", "the
hypothesis of the branch `.Succ(n)` at line 30" (LUS3001).

The procedure does not build a term of `Le` and `Eq`: closed `Nat` values are
binary and a unary derivation about `2^64` cannot be written down. It builds
a **certificate**, and a separate small checker verifies it. A certificate
is a tree of four steps over the hypotheses and the negated goal, read as
inequalities between unknown numbers; for `Empty` there is no goal to
negate. Add inequalities, each multiplied by a number that is not negative.
Divide an inequality by a common factor of its coefficients and round the
constant. Split on `t <= c` or `t >= c + 1` for a term `t`, with one
subtree for each side. End a branch at `0 <= -1`. Two readings feed those
steps: a truncated `sub(a, b)` is an unknown `d` with two guarded facts,
`d = a - b` when `a >= b` and `d = 0` when `a < b`, and a step uses one once
its guard is an inequality in hand; `Not(Eq(a, b))` over `Nat` is
`a != b`, and a branch may end where `a <= b` and `a >= b` are both in
hand. Checking a certificate is multiplying and adding big integers, a page
of code, and that page is the trusted part. The search that finds it is not
trusted.

In the core the filled hole is a `decided` term: the goal, the hypotheses it
used and the certificate. The certificate speaks of the atoms as unknown
numbers, so it stays valid whatever the atoms turn out to be later. Two
`decided` terms with the same goal are the same term, whatever they used:
`nth(items, index, _)` written twice is one value. It produces no code, like
every other proof.

**Contents.** The content of an array is the list of the contents of its
cells (section 2.10), and what a read needs is the content at an index.
Before a goal is decided, and before a read is checked, the checker brings
every `content_at` and every `length` of a content to a constructor where it
can, by these steps. Each asks 3.1 for its condition and uses the decided
proof:

- `content_at(update(c, i, v), j)` is `v` when 3.1 decides `Eq(i, j)` and
  `Lt(j, length(c))`, and `content_at(c, j)` when it decides `Not(Eq(i, j))`;
- `content_at(append(l, r), i)` is `content_at(l, i)` when 3.1 decides
  `Lt(i, length(l))`, and `content_at(r, sub(i, length(l)))` when it decides
  `Le(length(l), i)`;
- `content_at([e; n], i)` is `e` when 3.1 decides `Lt(i, n)`;
- `content_at(take(n, c), i)` is `content_at(c, i)` when 3.1 decides `Lt(i, n)`,
  and `content_at(drop(n, c), i)` is `content_at(c, add(n, i))`;
- `content_at(contents(items), i)` is `.Init(nth(items, i, p))` when 3.1 decides
  `p: Lt(i, length(items))`;
- `length(update(c, i, v))` is `length(c)`, `length(append(l, r))` is
  `add(length(l), length(r))`, `length([e; n])` is `n`,
  `length(contents(items))` is `length(items)`, `length(take(n, c))` is `n`
  when 3.1 decides `Le(n, length(c))`, `length(drop(n, c))` is
  `sub(length(c), n)`, `length(set_nth(items, i, v))` is `length(items)`,
  and `length(a)` of the content of an `Array(T, n)` is `n` (section 2.10).

When 3.1 decides neither `Eq(i, j)` nor its negation, the goal is checked
twice, once under each, as 3.1 splits a `sub`. It holds when both sides
hold, or give the constructor it needs. Otherwise the error shows the side
that fails and its counterexample (LUS4008). A goal that needs more than
eight such splits is refused as a limit of the compiler, not of the
language (LUS9006, section 8).

A cell is **full** when the closure of 3.2 over `content_at(content, i)`, after
these steps, holds a term `.Init(v)`, and then `v` is what a read gives.
`content_at` and `update` are total: out of range, `content_at` is `.Uninit` and
`update` changes nothing. No proof stands inside them, so the congruence of
3.2 applies at every position. The bound of an index is owed by the path
(section 2.10), not by these functions. Each step is a lemma of the prelude,
`content_at_update_same`, `content_at_append_left` and the others, so what the
checker builds is a term the core checks, and the trusted base gains
`array_len` alone.

`get` in `vec.lus` is one read:

```
pub get = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: 0 Allocator(id),
    vector: Ref Vec(items, A = A),
    index: u64,
    in_bounds: Lt(nat(index), length(items)),
) -> (got: T, same: Eq(got, nth(items, nat(index), in_bounds))) {
    any_bound = nth_same(items, nat(index), in_bounds, _);
    (got = vector.buf[index])
};
```

`vector.buf[index]` owes `Lt(nat(index), nat(vector.cap))`, which 3.1
decides from `in_bounds`, `len_ok` and `cap_ok`. Its cell is
`content_at(vector.buf.deref, nat(index))`, and `buf_ok` makes the content
`append(contents(items), [.Uninit; sub(nat(vector.cap), nat(vector.len))])`.
The `append` step goes left, since `length(contents(items))` is `length(items)` and
`in_bounds` says `nat(index)` is below it. The `contents` step gives
`.Init(nth(items, nat(index), p))` with the decided `p`: the cell is full,
and `got` is that element. `same` asks it with `in_bounds` in the place of
`p`, and `any_bound`, the lemma instance that says `nth` does not depend on
its bound, closes it by 3.2: its `_` is decided to the same `p`.

There is still no SMT solver.

### 3.2 Decided equality

A hole whose expected type is `Eq(a, b)`, at any type, is decided by
congruence closure over the `Eq` hypotheses in scope. The hypotheses are the
ones of 3.1: erased variables, the facts `_` kept, erased fields of records
in scope, equations left by operators, and the hypothesis `Eq(e,
.C(fields))` of each branch (section 2.6).

- Both sides and every hypothesis are first brought to normal form by
  computation. Computation includes the externs of `machine.lus` on
  literals, so `nat(add_u64(a = 1, b = 2).sum)` and `3` are equal by it
  (section 2.15), and the steps of the contents of 3.1. The closure itself
  does not compute.
- `a` and `b` are equal when the hypotheses say so up to symmetry,
  transitivity and congruence: equal functions applied to equal arguments.
- Two `Nat` arguments in the same position count as equal when 3.1 decides
  `Eq(x, y)`. It is asked, it never asks back.
- Congruence is taken at the argument positions that nothing depends on: no
  later parameter's type and not the result type mentions that parameter.
  `cong` of the prelude proves exactly these steps. At a position that
  something depends on, such as `items` and `index` of
  `nth(items, index, in_bounds)`, the two arguments have to be equal by
  computation. A lemma covers the rest, once for each such function:
  `nth_same`.

Ground congruence closure is decidable and needs no heuristic, so this too
is a proof or an error, and the error shows the two normal forms and the
first place where they differ. It emits a term, a chain of `trans`, `sym` and
`cong` that the core checks, so it adds nothing to the trusted base. Its
arithmetic leaves are the `decided` terms of 3.1.

A lemma is used by bringing the instance into scope:
`grown = length_append(items, .Cons(item, .Nil));` in `push` of `vec.lus`.
The program says which facts matter and the checker chains them. No rule
about `List` is built in, so there is no set of rewrite rules to choose or
to keep confluent. The one exception is the steps of the contents of 3.1:
they rewrite `content_at` and `length` over the lists that are the contents of
cells, which the checker makes itself, and each of them is a lemma of the
prelude, so the chain stays a term the core checks.

### 3.3 No size

`NoSize(T)` in the prelude says that a `T` occupies nothing at runtime. A
hole of that type is decided by looking at `T`:

- a declared type has a size when it is in the backend's table, `u64` and
  `Ptr`, and none otherwise: `Heap`, `Host`, `Region`. `Str` has none of its
  own: its bytes are held behind a lend or a `Ptr` (section 2.2);
- a `Ptr` has a size, one word, whatever it points to. A `Ref T` and a
  `Mut T` are one word, and have no size when `T` has none: a lend of a
  token is nothing. An `Array(T, n)` has no size when `T` has none;
- a tuple type has no size when every runtime field has none;
- a `type` has no size when every runtime field of every constructor has
  none, `Self` counting as having none, and no two constructors have result
  types that unify. `Self` is the former at the same parameters of type
  `Type` or of a family type, whatever its value parameters and indices,
  since a size cannot depend on an erased value: `Self(T)` inside `.Cons`
  of `List`, `Self(next, tail)` inside `.Cons` of `Holds` in `chain.lus`.
  `Box(u64)` inside `Box(Box(u64))` is not `Self` and is read by the rules.
  `Eq`, `Acc`, `Unit`, `Empty` and `Holds` have no size. `Dec` and
  `Maybe` have one: `.Yes` and `.No` have the same result type, so it takes
  a tag to tell them apart;
- a function type has a size;
- a hypothesis `NoSize(T)` in scope counts. So does a hypothesis
  `function (x: A, ..) -> NoSize(S)`, for every type its parameters make
  from `S`: `flat: function (n: Nat) -> NoSize(R(n))` covers
  `R(.Succ(.Zero))`. Which `n` it is comes from matching `R(n)` against the
  type, first order, with the parameters of the hypothesis as the only
  unknowns: a name of the program is never solved by it. A parameter the
  matching does not bind leaves the hypothesis out: it may be one that
  nothing can supply. This is how a generic declaration states what it
  needs of its content.

Class and size are two questions. The class says how many times a value is
used, and the size how many bytes it takes. `Heap` is of class `1` and has
no size. `Unit` is of class `*` and has none. `u64` is `*` and has eight
bytes, and `stored: 0 u64` has none at that binder, since a `0` binder has
no bits.

Whether two result types unify is asked as in 2.6, with the fields of both
constructors as variables. An equation left open counts as "may unify", so
the type has a size and the error shows the equation. The types of a cycle
of forward declarations are taken to have no size while the cycle is looked
at, as `Self` is, and the answer stands when every one of them passes.

This is the judgment behind rule 5 of 1.3, behind the check on a
`0 function` (section 2.2), and behind the rule that such code produces
nothing (section 5). To pin a layout at the declaration, state it:
`holds_flat: NoSize(Holds(head, items)) = _;`.

### 3.4 Equal types

When a value of type `A` is used where `B` is expected, and the two are the
same type former applied to arguments that differ, the checker tries to
prove each pair of differing arguments equal by 3.1 and 3.2, and inserts the
`cast`. It does so only when both types are fully known, after the other
arguments of the call have been checked, and never for an argument of type
`Type`. On failure the error is the ordinary type mismatch, followed by the
equation it could not prove.

The cast goes one argument at a time, left to right. With `A` as
`F(a1, ..., an)` and `B` as `F(b1, ..., bn)`, the step for position `i` has
the family `function (x) { F(b1, ..., x, ..., an) }`: the arguments before
`i` already replaced, the ones after not yet. Each family has to be a type by
itself. When the type of a later argument depends on position `i` it is
not, and the checker tries nothing else: the error is the ordinary
mismatch, and the program writes the `cast` with its `Family`. `F` is a
`type`, a declared former, or a stuck call of a type former. Tuple types and
function types are compared as they are. `Ptr` and `Array` are formers the
checker knows, and both are injective: unification takes `Ptr(a1, a2, a3)`
against `Ptr(b1, b2, b3)` apart into three equations, and `Array(T, m)`
against `Array(U, n)` into two, as it does a `type`.

```
(p = old_joined, mended = old_mended) = join(left = src, right = src_rest);
(q = spent, same = spent_same) = whole(p = old_joined);
```

In `grow` of `vec.lus`, `old_joined` is the old block mended after the move:
a `Ptr(Array(T, add(nat(len), sub(nat(cap), nat(len)))), id, .Part(nat(cap), 0))`.
`whole` wants a `Ptr(Array(T, k), id, .Part(k, 0))`. Unification takes `k` from
the array, and the two `Whole` arguments then differ: `.Part(nat(cap), 0)`
against `.Part(add(nat(len), sub(nat(cap), nat(len))), 0)`. That is
arithmetic with `cap_ok`, `Le(nat(len), nat(cap))`, in scope, and the
checker inserts the cast. Nothing runs either way: a `cast` compiles to its
argument, and the layout rule of section 5 is what makes that true. `cast`
is still written where the target type is written nowhere.

## 4. Resources

### 4.1 Private constructors

`Ptr`, `Heap`, `Host`, `Vec` and `Stack` are resources. Two things make one.
Its type is of class `1`, by declaration (`Ptr`, `Heap`, `Host`) or by a
field (`Vec` holds a `Ptr`, and `Stack` an `Option` of one), so every value
of it is used exactly once. And no constructor is reachable: either the type
is declared with `extern` and has no constructors, or its constructor is not
exported. Every value of such a type therefore comes out of a function, and
lands in a binder that the function's type controls.

A resource made of copyable data declares its class, and keeps its
constructor private: `Fd = 1 type { Fd(raw: u64) }`, taken apart only in
its module. A `* type` over a field of class `1` is an error at the
declaration (section 2.4), so a resource field cannot be made copyable by
mistake.

### 4.2 Tokens and capabilities

**`Host`.** `Host` is the root capability: the right to do anything
observable, and what every other capability opens from. It is a token, a
`1 Type` with no size, declared in `effects.lus`. `main` receives it lent
and has no value:

```
main = function (host: Ref Host) { ... };
```

`main` has this type and no other (LUS6005). Everything the program can do
opens from `host`.

**Capabilities.** A capability is a `1 Type` with no size, and a lend of it
has none (section 3.3). It is lent to what reads it, and consumed by what
closes it. An effect is a function whose signature takes a capability. A
function whose signature takes none is one the checker may evaluate
(section 2.15). Which capability an effect takes is the library's choice:
the root, `puts(host, text = "hello")`, or one opened from it,
`vec.new(state = mut heap, cap = 16, T = u64)`. A branch opens from the
root or from another branch, by an `extern` or by a definition over one.
`effects.lus` declares the root and what opens from it:

```
pub extern Host: 1 Type;
pub extern puts: function (host: Ref Host, text: Ref Str);
pub extern exit: function (host: Ref Host, status: u64);
pub extern open_heap: 0 function (host: Ref Host) -> Heap;
pub extern close_heap: 0 function (host: Ref Host, heap: Heap);
```

Order is the textual order of the statements (section 2.7). A capability is
lent and gives nothing back, so nothing is threaded.

**`Heap`.** `Heap` is the state of `malloc`, the allocator of the library
(section 4.7), and a token with no index. `main` opens one from the host
with `open_heap` and closes it with `close_heap`, and neither is code.
Allocating and freeing lend it, `state: Mut Heap`, so a data-structure
library depends on `Heap` and not on the host. The state of another
allocator opens from what it is built on: a pool's from a `Heap`.

A resource never comes from nothing. A declared or top-level value of class
`1` is an error (section 2.2), and a function that returns one returns a
value of a type of class `1`, which its caller uses once, whatever it
consumed.

**Allocation.** An allocator gives and takes back cells by five operations,
the fields of `Allocator(id)` (section 4.7). For `malloc` they are the
externs of `memory.lus` over `Heap`:

```
pub extern alloc: function (X: 1 Type, state: Mut Heap)
    -> Option((p: Ptr(X), empty: Eq(p.deref, .Uninit)));

pub extern alloc_array: function (T: 1 Type, state: Mut Heap, count: u64)
    -> Option((p: Ptr(Array(T, nat(count))), fresh: Eq(p.deref, [.Uninit; nat(count)])));

pub extern resize_array: function (
    T: 1 Type,
    n: Nat,
    state: Mut Heap,
    buf: Ptr(Array(T, n)),
    count: u64,
    spare: Eq(drop(nat(count), buf.deref), [.Uninit; sub(n, nat(count))]),
) -> Result(
    (
        p: Ptr(Array(T, nat(count))),
        kept: Eq(p.deref, append(take(nat(count), buf.deref), [.Uninit; sub(nat(count), n)])),
    ),
    (p: Ptr(Array(T, n)), same: Eq(p.deref, buf.deref)),
);

pub extern free: function (X: 1 Type, state: Mut Heap, ptr: Ptr(X), empty: Eq(ptr.deref, .Uninit));

pub extern free_array: function (
    T: 1 Type,
    n: Nat,
    state: Mut Heap,
    ptr: Ptr(Array(T, n)),
    empty: Eq(ptr.deref, [.Uninit; n]),
);
```

`alloc` is `malloc(size_of(X))`, with `X` known after monomorphization.
`alloc_array` is `malloc(count * size_of(T))`, the product checked. `.None`
is what a null from `malloc` becomes, and a count whose size does not fit.
What each leaves and wants is in its type, as `Eq` facts on its paths. A
fresh cell is `.Uninit`. `free` wants its cell `.Uninit`, and `free_array`
every cell of its array, which a cell of class `*` always is (section 2.10).
`resize` wants the cells it may drop `.Uninit`, grows or shrinks in place,
and gives back the kept prefix with the new cells `.Uninit`; when it cannot,
it gives back the same `Ptr` with the content it had, and the caller
decides. The state goes in as `mut` and is written in place.

Nothing drops an owned value, so nothing leaks. An allocation returns a
`Ptr`, the right to free it, and only a `free` consumes one; a piece from
`split` is joined back first (section 2.10). A `main` that returns has freed
every cell it allocated, and `close_heap` has nothing to count. The two ways
around that are visible in the source: an `unbounded` loop that never
leaves, and `abort`.

**The stack.** An array on the stack whose length arrives at runtime is
C99's variable-length array:

```
pub extern stack: Region;
pub extern alloca: function (T: 1 Type, count: u64)
    -> (p: Ptr(Array(T, nat(count)), stack), fresh: Eq(p.deref, [.Uninit; nat(count)]));
```

`stack` is an identity with no allocator. A `Ptr(T, stack)` is not freed and
cannot be `.None`: it dies at the `}` of the block that made it, as a local
does, under the same condition on its content, and that death is its one
use. It never leaves its frame: stored, returned, made a loop state or
passed to a tail call, it is an error (LUS4013). `alloca` inside a loop body
is an error (LUS4014): the frame would grow at every turn. The block that
calls `alloca` saves the stack pointer and restores it at its `}`
(section 5).

**C's memory.** Each way C hands out memory is an identity. `libc` is memory
that C allocated and C's `free` takes back. Nothing allocates in it from
Luminus, so it has a `free` and no `Allocator`. `static` is static data and
device registers, with no `free` at all (section 2.10):

```
pub extern libc: Region;
pub extern free_libc: function (X: 1 Type, ptr: Ptr(X, libc), empty: Eq(ptr.deref, .Uninit));
pub extern static: Region;
```

An `extern` that returns memory says whose it is:
`extern strdup: function (s: Ref Str) -> Option(Ptr(Str, libc));` is freed
with `free_libc`, and a `Ptr(Str, heap)` given where a `Ptr(Str, libc)` is
asked is a type error. An `extern` that returns a pointer into one of its
arguments, `strchr`, is declared returning an offset, `Option(u64)`: no type
says which cell it points into. An arena, a block asked for once and given
back once, is not an allocator: it is a type of the program whose pieces are
lends of cells of its block (section 4.6).

**Threads.** A thread is given a `Host` of its own by the extern that
starts it, and its handle is `1`:

```
pub extern Thread: function (T: Type) -> 1 Type;
pub extern spawn: function (
    T: Type,
    S: Type,
    host: Ref Host,
    state: S,
    body: function (state: S, host: Ref Host) -> T,
) -> Thread(T);
pub extern join: function (T: Type, host: Ref Host, thread: Thread(T)) -> T;
```

A lambda captures erased variables only, so what the body needs at runtime
is its `state`, and the body is a plain function value. What goes into the
state goes by move: a `1` value, a piece from `split`, or a lend, which
comes back in `T` (section 4.6). The parent's reader, passed as `host`, does
not cross: the type of the result does not cite it, so the thread holds
nothing of it. The body receives a `Host` of the same type as the parent's.
A body that allocates opens its own `Heap` from it: there is one `malloc`
behind every `Heap`, so a `Ptr(T, heap)` allocated in the child and returned
in `T` is freed under the parent's `Heap`. `Thread(T)` is joined, or stored
in a `1` field that carries the obligation, and never dropped: there is no
detached thread. Each `Host` is one sequence, and between two there is no
order until `join`, a mutex or a channel gives one. `spawn` and `join` are
instructions of the backend's table, lowered per `T` and `S`. The file that
declares them is not written yet.

**A runtime.** Who runs tasks is a trait with a `State`, as `Allocator` is.
A task is a state `S`, its first value and a `step`, which returns the next
state and what it waits for, or the result:

```
pub Runtime = * type {
    pub Runtime(
        State: Type,
        Task: function (S: Type, T: Type) -> Type,
        spawn: function (
            T: Type,
            S: Type,
            state: Mut State,
            start: S,
            step: function (state: Mut State, s: S, event: Event) -> Step(S, T),
        ) -> Task(S, T),
        join: function (T: Type, S: Type, state: Mut State, task: Task(S, T)) -> T,
        cancel: function (T: Type, S: Type, state: Mut State, task: Task(S, T)) -> Result(T, S),
    ),
};
```

The instance is a key, `R: Const Runtime`, so `R.Task(S, T)` is another type
for every `R`, and only that runtime's `join` and `cancel` take it back.
`cancel` gives the result, or the state the task stopped in, which holds
what the task held, so nothing linear is dropped. The default instance's
state opens from the root, `rt = open_threads(host);`. The file is not
written yet, and `Event` and `Step` are not decided.

### 4.3 Copyable data

Machine integers are plain data, and so is every type of class `*`: `u64`,
a function type, a `Ref T`, a `Ptr(T, static)`, and a `type` whose runtime
fields are all `*`. A `Vec` declares `len: u64, cap: u64,
buf: Ptr(Array(T, nat(cap)), id)`, so taking a `Vec` apart yields copyable `len`
and `cap` alongside the owned `buf`.

Specification data is of class `0`: `Nat`, whose fields are all of class
`0`, and `List`, declared `0 type`. It exists in erased positions only.

A generic body copies a `T` only when its sort says so. `T: * Type` is a
type whose values are copied: `vec.get` reads an element and leaves it in
its cell, so it takes `T: * Type`, and `vec.get` at `T = Heap` is an error
at the call. The class of an applied type is computed after substitution,
so `Option(u64)` is `*` and a value that comes out of `.Some` at `u64` is
copied, with nothing written. There are no multiplicity variables.

### 4.4 Returning a token with a result

A function that gives back more than one thing returns a tuple
(section 2.13), and the class of each field's type says what the caller may
do with it:

| Returned | Type |
|---|---|
| a lent state and a resource result that may fail | `alloc: function (X: 1 Type, state: Mut Heap) -> Option((p: Ptr(X), empty: Eq(p.deref, .Uninit)))` |
| an address with its content | `(p: Ptr(X), empty: Eq(p.deref, .Uninit))` |
| a copyable result and a fact about it | `get -> (got: T, same: Eq(got, nth(items, nat(index), in_bounds)))` |
| an owned result with a fact | `pop -> (got: u64, same: Eq(got, item), stack: Stack(rest, id))` |
| a witness and what depends on it | `size -> (count: u64, same: Eq(nat(count), length(items)))` |

A lent state is not in the result: `alloc` writes it in place.

### 4.5 Lambdas

A lambda captures erased variables only (section 2.5), so a function value
is a code address, owns nothing, and may be called any number of times or
none. What a function value needs at runtime goes in as explicit state,
an argument that the function takes and gives back. A `fold` would pass the
accumulator to its function with each item, and an `unwrap_or_else` would
take `state: S` and `make: function (state: S) -> (state: S, value: T)` and
give the state back on both paths. A fallback that consumes a resource the
other path does not use is not a library function: it is a `match` at the
use site, and both branches say where the resource goes.

### 4.6 Lends

`ref x` lends the cell `x` to be read, and `mut x` lends it to be written.
`x` is a variable or a path: `ref vector`, `mut p.deref`, `ref buf[i]`. A
lend is one word at runtime, the address, and it is written at the call
and at the binding, so what is read and what is written is in the text
(section 2.5). There is no `&`, no region variable, no lifetime and no
mutable binder: every write is written where it happens, `mut x = e`,
`mut p[i] = e`, `f(buf = mut x)`.

**The types.** `Ref e` is the type of a reader and `Mut e -> U` the type of
a writer whose cell holds a `U` when the lend ends; `Mut e` alone keeps the
type the cell has. The type of a lend names the cell it lends. That is all
a lend is to the checker, an erased index that costs nothing, and the
operand `e` says which cell:

- When `e` is a type, `Ref T`, the cell is any cell whose content is a
  `T`. In a parameter, each such type is a cell of its own, read off the
  text of the signature and found at the call by unification:
  `get(vector: Ref Vec(items))` takes a reader of whatever cell holds the
  `Vec`. A local binding may write it too, and its value fixes the cell.
- Otherwise `e` is a place, and names the cell: a path, `Ref vector`,
  `Ref p.a`, `Ref buf[i]`; `.deref` of any expression of lend type,
  `Ref src.deref`, or `Ref f(x).deref` for a cell a ghost function
  computes; or a `match` whose branches are places,
  `Ref match side { .Left { a } .Right { b } }`. A path names its own cell
  (section 2.10): `Ref r` with `r: Ref Str` is a reader of the cell of `r`,
  and `Ref r.deref` a reader of the string.

The value `ref x` has the type `Ref x`, and `mut x` the type `Mut x`. A
result and a field name their cell: `-> Ref p.a`, `-> Ref s.deref`,
`-> (side: 0 Side, r: Ref match side { .Left { a } .Right { b } })`, and a
field through the parameters of its `type` (section 2.10). Nothing of a
signature is read off a body, so a result or a field `Ref T` with a type as
the operand is an error that says to name the cell (LUS4017). The one
exception is `Ref Const T`, a reader of static data, which has no owner
and locks nothing (section 2.15).

- `Ref e` is of class `*`: a reader is copied and mentioned freely.
- `Mut e -> U` is of class `1`, and unique: it is never copied, and it is
  used at most once whole, stored, returned or passed on, and any number of
  times through its paths. Unlike another `1`, it may die unused. A value
  that holds a writer whose promise is not kept yet is of class `1`.
- A lend type stands wherever a type does: a parameter, a field, a binding,
  a result, a loop state, and `Mut e -> U` with them.
- A lend is one word, the address, and none for a `T` with no size, where
  the lend is the token lent and is absent from a C prototype.
- A function type cites no cell: a lambda captures no lend.

**What may be lent.** `ref x` and `mut x` take a variable or a path whose
cell has a size, or is a `1` token. A lend of a call, a literal, an
operator or a ghost has no owner and is an error: "a lend needs an owner"
(LUS4015). `ref` on a cell of class `*` is allowed and passes the address
instead of copying the value, which for `Array(u64, 1024)` is the point. A
variable that holds a lend is a cell like any other: `ref r` with
`r: Ref T` is a `Ref r`, whose content is the reader, and `mut w` with
`w: Mut T` is a `Mut w`, a writer of the variable `w`. The cell a lend
lends is lent on with `.deref`: `ref r.deref`, `mut w.deref`. `mut r.deref`
with `r: Ref T` is the error "`r` is a reader". A doubled prefix,
`ref ref e` or `mut mut e`, is an error too: the inner lend is no cell, and
the message says to bind it first, `r = ref x; ref r` (LUS4015). At a call
the lend has to match the parameter (section 2.5, LUS4009).

**Passing a lend on.** A reader the caller holds is passed bare and copied:
`r` lives on. A writer the caller holds is passed bare to a binder of lend
type, a parameter or a field, and is lent on: while the callee runs, or
while the value built with it lives, `w` is not touched, and after that `w`
holds what the binder's type promised. The machine code is the same either
way: the address is passed. A writer moves only when it is returned, and
then the caller takes over its promise.

**Alive.** A value is alive, on a path, from where it is made to its last
mention at runtime on that path, in any order with the others
(section 2.7). A mention in a type or a proof does not count. A type
**cites** every cell its free variables can carry: the cell a `Ref e` or a
`Mut e` names, and every cell the types of the variables it mentions cite.
So a record that holds a lend keeps the cell lent while it lives, and so
does a reader of a writer, `Ref w` with `w: Mut T`. A cell is born from a
variable, an allocation or a path, never from a number, so no arithmetic
makes two cells one.

**The rule.** On every path: while a live value's type cites a cell, that
cell and every cell overlapping it are not written, moved, consumed or
freed by anyone else; and while the value is a writer, not read by anyone
else either. The error names the value: "`buf` is lent to `r`, still used
at line 3" (LUS4012). Cells overlap by prefix: a lend of `buf` covers
`buf[i]` and `buf.f`, and `buf[i]` and `buf[j]` overlap unless 3.1 decides
`i` and `j` apart (section 2.10); a proof of `Not(Eq(nat(i), nat(j)))` in
scope decides it. A branch that does not mention a lend again does not keep
it alive: the rule is read path by path.

```
r = ref p.deref;
mut p[0] = 5;                                  // error: p.deref is lent to r, still used at line 3
a = r[0];

r2 = ref p.deref;
s = ref p.deref;                               // two readers, fine
fill(n = 4, buf = mut p.deref, value = 0);     // error: p.deref is lent to r2 and s
b = r2[0] + s[0];
```

A cell dies at `free` or at `}` only when no live value cites it: "`buf` is
lent: `r`, left at line 9, is still alive" (LUS4012). A lend of a local
never outlives it: returned, stored in what leaves, carried out of the body
that made it by a `self`, or passed to a tail call, it is an error of scope
(LUS4013), as a `Ptr(T, stack)` is (section 4.2). It is the only error
needed: a lend that never dies is a value never consumed, and the cell that
cannot die says where it went.

**The body.** A parameter or a local `p: Ref e` is a reader:

- reading `p.deref`, `p.f`, `p[i]` is allowed and leaves the content;
- `mut p.deref = e;`, `mut p.f = e;` and `mut p[i] = e;` are the error
  "`p` is a reader: it cannot be written" (LUS4010); `mut p = e;` writes
  the variable `p` itself, which then reads another cell;
- moving a `1` out through it is the error "cannot be moved out of", and
  passing `p.deref` where a `T` of class `1` is asked is "`p` is a reader:
  it cannot be consumed" (LUS4010);
- storing `p` in a value, or returning it, keeps the cell lent while that
  value is alive, by its type.

A parameter `p: Mut e -> U` is the owner of the cell for the body:

- reading, writing and moving out through `p` are allowed as for an owned
  cell (section 2.10);
- freeing its cell, or storing the cell, is an error: the cell is the
  caller's (LUS4010). Storing the writer itself, `p`, or returning it, is
  allowed, once;
- `ref p.deref` and `mut p.deref` lend the cell on, and so does passing `p`
  to a binder of lend type; `p` is not touched while they live.

**`Mut e -> U`.** The type of the cell follows the writes, each of the same
layout, and `U` is fixed. The promise is kept where the lend ends: at the
`}` of a parameter, at the last mention of a local writer, where a value
that holds it is taken apart, or in a callee that takes the promise over.
There, on each path, the cell holds a `U`, or it is the error "`p` leaves
with a `T`: it promised a `U`" (LUS4011). `U` is elaborated with the result
type, under every parameter: it may depend on the arguments, on the fields
of the result, and on the content the cell is left with, since in the
result `.deref` of a `Mut` parameter is its exit content (section 2.3).
Nothing of it is read off the body. A local lent by `mut` in a block holds,
when the lend dies, the content the checker knows then; if it knows none,
it is the error "the content of `m`'s cell is not known here: state it in
the result" (LUS4011).

**Layout.** `Mut e -> U` needs the type of the cell and `U` of the same
layout, and so does every write that changes the type: the same type once
the erased indices are removed, with every array length in them that is not
behind a `Ptr` decided equal by 3.1. It holds for every `U` the type can
give. `Mut Vec(items) -> Vec(set_nth(items, i, x))`,
`Mut Ptr(Array(T, n), id) -> Ptr(Array(T, nat(count)), id)` and
`Mut Option(Ptr(Node(id), id))` pass. `Mut u64 -> Str`,
`Mut Ptr(T, id) -> T` and `Mut Array(T, n) -> Array(T, nat(count))` are the
error "`U` does not fit the cell of `T`" (LUS4016). An out parameter is a
`Mut T` with `Eq(p.deref, .Uninit)` as a parameter and the content in the
result: a cell that is `.Uninit` has the layout of its type, so it fits. A
function with a `Mut` parameter runs even when its result is a fact
(section 2.5).

**A lend stored in a value.** A value that holds a lend cites its cell, so
the cell stays lent as long as the value lives. A `type` names the cell of
a lend field through its parameters, a type or a ghost reader
(section 2.10):

```
Writer = type (View: Type) { Writer(view: View, index: u64) };

// p: Ptr(Array(u64, 4))
w: Writer(Mut p.deref) = .Writer(view = mut p.deref, index = 0);   // p.deref is closed while w lives
x = p[0];                                   // error: p.deref is lent to w, still used at line 4
.Writer(view) = w;                          // the writer is bound again, as view
mut view[0] = 7;                            // the write reaches p.deref
y = p[0];                                   // fine: view is not mentioned after line 5, and y is 7
```

A container of values that lend different cells names the cell in each
element: `Vec((i: 0 u64, t: Token(Ref source[i])))`. There is no subtyping
between lend types: a `Ref source` is not a `Ref Str` where a field names
the cell, only where a parameter leaves it to unification.

**A lend into the same value.** A field may lend a cell that an earlier
field owns behind a `Ptr`: `Parser(buf: Ptr(Buf), cur: Ref buf.deref)`. The
root of a cell behind a `Ptr` is its allocation, not the path to the `Ptr`,
so the record moves as a whole, and a move of it never moves the cell lent.
The lend field is what blocks: while `cur` lives, `buf.deref` is not
written, moved out of or freed. A lend of a field held inline, not behind a
`Ptr`, is refused (LUS4013), unless the record is built in place in a cell
of the heap and never moved: a move would leave the lend pointing at the
old place.

**Limits.** A lend covers the whole cell its path names: there are no view
types, and a function that needs part of a record takes that part. Two
writers into one container at indices the checker cannot separate need a
proof that the indices differ.

**Loops and threads.** A loop body may mention a reader or a writer made
outside it: the uses of one turn come before those of the next, and the
loop is one statement for the rule. A lend made outside the loop and used
inside dies after the loop; one made inside dies inside, unless the body
stores it in a state (section 2.14). A lend goes into a thread in its
state, by move, and comes back in `T`, or the `Thread(T)` would hide it;
`join` gives it back under a name, and it dies at its last mention
(section 4.2). Writers get pieces from `split`; readers get copies.

**The frozen reader.** `ref const e` is a reader of content the checker
computed (section 2.15), of type `Ref Const T`. It is of class `*` and never
dies: it is static data, and no owner waits for it, so it stands in a
result or a field with no cell named. A string literal is one, a
`Ref Const Str`.

**Prefixes.** The prefixes of an expression stand in one order: mark,
`ref` or `mut`, `const` (section 2.1). Each combination is one of these,
and the rest are errors: LUS2018 on a type, LUS4015 for a lend that is not
of a cell of the right kind:

| Prefix | On | Result |
|---|---|---|
| `0` | a type at the head of a binder's type, but `Const T` and `Type` | erased (section 1.2) |
| `0` | `Const T` | error: a key is erased at the call already |
| `0`, `1`, `*` | `Type` | a set of types (rule 2 of 1.3) |
| `0`, `1`, `*` | `type` | a declared class (section 2.4) |
| `0` | `function` | a function type of class `0` (section 2.5) |
| `1`, `*` | `function` | error: a function type is `*` already, and no function is used once |
| `1` | a type of class `*` | a copyable value consumed once |
| `1` | a type of class `1`, `Mut e` | error: redundant |
| `*` | any other type | error: a type is `*` by itself or cannot be |
| `ref` | a cell of class `1` or `*`, a `Ptr(T, id)`, a `1` token, a variable that holds a lend | a reader, `Ref x` |
| `ref` | a call, a literal, an operator, a ghost, a second `ref`: `ref ref e` | error |
| `mut` | a cell of class `1` or `*`, a `1` token, a variable that holds a lend | a writer, `Mut x`, or `Mut x -> U` when the type changes |
| `mut` | a path through a reader, `mut r.deref`; a call, a literal, an operator, a ghost, a second `mut` | error |
| `ref`, `mut` | a `Const` in runtime code | error: write `ref const n` (LUS2035) |
| `const` | an expression the checker computes | section 2.15 |
| `const` | a `Ptr(T, id)` or a cell | error: a cell is allocated, never known |
| `ref const e` | computed content, `Const` or not | the frozen reader, `Ref Const T` |
| `const ref e`, `mut const e` | | error: write `ref const e`; nothing computed is written |

And the formers of lend and constant types:

| Type | Result |
|---|---|
| `Ref T`, `Mut T -> U`, with `T` a type | a lend of any cell whose content is a `T`: in a parameter, or in a binding whose value fixes the cell |
| `Ref p`, `Mut p -> U`, with `p` a place | a lend of the cell `p` names |
| `Ref Const T` | a reader of static data, with no cell named |
| `Const T` | a `T` the checker computed: at the head of a binder or of a result, under `Ref`, over `Ref` |
| `Const Ref T` | a reader whose address the checker knows |
| `Mut Const T` | error (LUS4015): nothing computed is a cell that runtime code writes |
| `Const Mut T` on a function that runs | error (LUS2018): a key is copied into every copy of the body, and a writer is unique |

### 4.7 Traits and instances

A trait is a `type` with one constructor, over the type it constrains. Its
relations and laws are fields of class `0`, left out and found. Its
operations are fields of function type, of class `*`. A type it fixes, an
allocator's `State`, is a field of type `Type`.

```
pub Ord = * type (T: Type) {
    pub Ord(
        less: function (a: T, b: T) -> 0 Type,
        lt: function (a: T, b: T) -> Dec(less(a, b)),
        eq: function (a: T, b: T) -> Dec(Eq(a, b)),
        trans: function (a: T, b: T, c: T, ab: less(a, b), bc: less(b, c)) -> less(a, c),
        total: function (a: T, b: T, no_lt: Not(less(a, b)), no_eq: Not(Eq(a, b))) -> less(b, a),
    ),
};
```

A relation that is a field writes `-> 0 Type`, so that `less(a, b)` is of
class `0` (rule 2 of 1.3). `lt` and `eq` are `*`, so `Ord` is `*`, and
`* type` says so. At runtime it is its runtime fields, two code addresses.
A trait with no operations is a `0 type` with the laws as fields.

**An instance** is a value of the trait, a definition of a module:

```
pub of_u64: Ord(u64) = .Ord(lt = lt_u64, eq = eq_u64);
```

`Ord(T)` is a runtime type, so the constructor names its operations
(section 2.3). The erased fields the instance leaves out are found:
`less` by unification with the type of `lt_u64`, and `trans` and `total`
as holes of function type to `Lt`, decided by 3.1 under their parameters.
An order that is not arithmetic gives them by name. An instance is named
`of_` and its type, `ord.of_u64`: a definition named `u64` would hide the
prelude's `u64` in its own signature (section 2.9). Two instances of one
type are two values, and there is no coherence rule: the call says which
one runs.

**A constrained function** takes the instance as a key, `ord: Const
Ord(T)` (section 2.15). The call leaves it out when the other arguments'
types give it, or writes `ord = ord.of_u64`. The definition is compiled
once per instance, and every call through a field of it is direct. There is
no instance search, and no `T: Ord` for `T: Type, ord: Const Ord(T)`.

```
pub binary_search = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: 0 Allocator(id),
    vector: Ref Vec(items, A = A),
    key: T,
    ord: Const Ord(T),
    sorted: Sorted(ord.less, items),
) -> Found(items, key) { ... };

two = binary_search(ref vector, key = 2, ord = ord.of_u64, sorted = in_order);
```

`ord.lt(a = key, b = found)` is a field of function type applied, and the
names of the field's type are what the call writes, so a trait's binder
names are its interface. A proof parameter may mention the instance's
relation, `Sorted(ord.less, items)`, which `T: Ord` could not say.

**A function of a trait** is a function of its module that takes the
instance, written once for every instance:

```
pub max = function (T: * Type, ord: Const Ord(T), a: T, b: T) -> T {
    match ord.lt(a, b) {
        .Yes { b }
        .No { a }
    }
};

biggest = ord.max(a = x, b = y, ord = ord.of_u64);
```

A key passed on is closed inside the instance, so `max` is compiled per
instance through a function that passes it. A parameter named `ord` hides
the module `ord` inside its function, as any local hides a top-level name
(section 2.9): such a function binds what it needs first, `max =
std.ord.max;`, or names its parameter `order`.

**A trait with a type in it.** `Allocator` hands out values tied to the
instance, so it is indexed by an erased identity, and the values carry it:

```
pub Allocator = * type (id: Region) {
    pub Allocator(
        State: Type,
        alloc: function (X: 1 Type, state: Mut State)
            -> Option((p: Ptr(X, id), empty: Eq(p.deref, .Uninit))),
        alloc_array: function (T: 1 Type, state: Mut State, count: u64)
            -> Option((p: Ptr(Array(T, nat(count)), id), fresh: Eq(p.deref, [.Uninit; nat(count)]))),
        resize: function (
            T: 1 Type,
            n: Nat,
            state: Mut State,
            buf: Ptr(Array(T, n), id),
            count: u64,
            spare: Eq(drop(nat(count), buf.deref), [.Uninit; sub(n, nat(count))]),
        ) -> Result(
            (
                p: Ptr(Array(T, nat(count)), id),
                kept: Eq(p.deref, append(take(nat(count), buf.deref), [.Uninit; sub(nat(count), n)])),
            ),
            (p: Ptr(Array(T, n), id), same: Eq(p.deref, buf.deref)),
        ),
        free: function (X: 1 Type, state: Mut State, ptr: Ptr(X, id), empty: Eq(ptr.deref, .Uninit)),
        free_array: function (
            T: 1 Type,
            n: Nat,
            state: Mut State,
            ptr: Ptr(Array(T, n), id),
            empty: Eq(ptr.deref, [.Uninit; n]),
        ),
    ),
};

pub malloc: Allocator(heap) = .Allocator(alloc, alloc_array, resize = resize_array, free, free_array);
```

`malloc` is the one instance of the library, over the externs of section
4.2, and its identity is `heap`, a ghost constant. `State` is erased and
found from the type of `alloc`: for `malloc` it is `Heap`. A `Ptr(X, id)`
says which allocator gave it, so only an `Allocator(id)` takes it back, and
a `Ptr` of another allocator is another type (section 2.10). There is no
receipt beside the `Ptr`: the `Ptr` is the receipt, and it is `1`. The
state is `Mut State`: the write is said at the call, and nothing is
rebound. An instance gets its memory from a cell it owns, by `split` and
`join`, which is checked, or from an `extern`, which is that instance's
trust boundary and nothing else's.

**Fixing an instance in a type.** A type may take an instance as a
parameter with a default, and the instance is then in the type, for good,
and costs nothing:

```
pub Vec = type (T: 1 Type, items: List(T), id: Region, A: Allocator(id) = memory.malloc) { ... };
```

`Vec(items)` is a `Vec` of `malloc`, and `Vec(items, A = mine)` one of
another allocator, which is another type by its `id`. `id` is implicit,
found from `A`'s type. A function that mentions `A` only in types takes it
erased, `A: 0 Allocator(id)`: `size`, `get`, `set`, `push`, `clear`. A
function that calls through `A` takes it as a key, `A: Const
Allocator(id)`, and its state lent: `new`, `grow`, `free`. `Allocator` is
`*`, so `A: Allocator(id)` alone would be a runtime argument. An allocator
that is called through is always a key, because `A.State` is the type of a
runtime binder and needs a layout, which only a key gives.

```
pub new = function (
    T: 1 Type,
    id: Region,
    A: Const Allocator(id) = memory.malloc,
    state: Mut A.State,
    cap: u64,
) -> Option(Vec(.Nil, T = T, A = A)) { ... };

made = vec.new(state = mut heap, cap = 16, T = u64);   // A is malloc, and id is heap
```

`A.State` does not determine `A`, so `A` is the default or is given by
name.

**Fix or constrain.** Bodies that differ only in the operations take the
trait: one body, and the instance at the call. Bodies that differ are two
definitions, `sum_u64` and `sum_str`, with nothing at the call.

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
  whatever `T` is, the address of the cell `.deref` names, so a record may
  hold the address of its own type. A `Ref e` and a `Mut e` are one word
  each, the address of the cell they lend, or nothing when its content has
  no size. An `Array(T, n)` is `n` times the layout of `T`, with the
  alignment of `T`;
- a type of two constructors, one with no runtime field and one whose one
  runtime leaf is an address (a `Ptr`, a `Ref` or a `Mut`), is one word:
  the address, and zero for the constructor with none. `Option(Ptr(T,
  id))`, `Option(Ref T)` and `Option((p: Ptr(T, id), empty: Eq(p.deref,
  .Uninit)))` are one word, and a `match` on one compares with zero. An
  address that was allocated or lent is never zero;
- every `Type` binder is monomorphized, and so is every key (section 2.15)
  and every binder whose type is a function type to `Type`, a family such
  as the `Family` of `cast`: they are erased at the call, and the layout of
  what depends on them is fixed once they are known. A type that mentions
  a variable of the program mentions an erased value the layout cannot
  depend on, so two instances that differ only there are one. A binder
  whose type is of class `0` once the instance is known is erased there,
  and a runtime use of it in the generic body is refused at that instance
  (LUS6008, the paragraph below). From `main`
  outwards: `main` is `function (host: Ref Host)`, with no value, and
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
  `Any(T: Type, value: T)`; an `Array(T, n)` as a local, a field or a
  tuple entry whose `n` is not closed, "`Array(u64, nat(count))` has no
  layout here: `count` runs; allocate it"; and a type that holds a value of itself, or
  of a type of its cycle of forward declarations, in a runtime field not
  behind a `Ptr`, like `List(T)` or `Nat` at runtime: a value of it would
  hold itself, so a record holds the address of its own type and never
  the type. The same holds of a type that holds itself at a larger type,
  `Nest(T)` holding `Nest(Pair(T))`: its layout would never end, as a
  definition that calls itself at a larger type never ends to
  monomorphize. A declared type has a layout only when the backend's table
  gives it one (section 2.2): `u64`, `Ptr` and `Array` are the ones it
  knows. `Str` has none of its own and is held behind a `Ref` or a `Ptr`. This is also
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
  back produce nothing. A path through a `Ptr` or a lend is a load or a
  store at a constant offset from the word, and `x[i]` is the offset of `i`
  cells;
- an owned parameter that the function returns is updated in place: in
  registers when it has at most two words, through its address when it has
  more. Ownership makes that valid, since nobody else can see the value
  between the call and the return. It is what keeps consume-and-return free
  for a record of any size. Cogent threads linear values the same way, copied
  them, and measured about twice the CPU load of C for it. In
  `mut p = f(p, ...)` with `p` a path, `buf[i]` or `a.b.c`, the address of
  `p` is passed and nothing is copied;
- `f(ref x)` and `f(mut x)` pass the address of `x`, or nothing for a
  token, and a lend passed on bare passes the address it holds. A
  `Mut e -> U` parameter is passed as an owned parameter that comes back
  is, and nothing is returned or read back: the callee wrote the cell. A
  `*` value of any size is copied by `f(x)` and not by `f(ref x)`; for a
  value of at most two words `mut x = f(x)` stays in registers, and is the
  faster form;
- a call to a total definition whose result has no size, and whose body
  reaches no `extern`, produces no code. Neither does building or taking
  apart a value of no size. A twin, a fact, `.Init`, `contents`, a `Place`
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
  `ord: Const Ord(T)`, is the function the instance names, and the call is
  a direct call of it (sections 2.15, 4.7);
- a mention of a top-level definition that is not a function is its value
  form (section 2.15), as operands: an immediate, the address of a string,
  a record of constants, a code address, or the address of a data symbol.
  It is never a call. A declared value with a size, `UART0`, is a data
  symbol, and a constant offset on it is an address constant;
- `ref const e` is the address of its content in read-only static data,
  and a string literal is the address of its bytes. A function whose result
  is `Const` produces no code: the checker runs it, and what runtime code
  receives is its materialized value (section 2.15); Until constant data has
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
  is never a symbol, declared or defined. The root module is the file
  named on the command line of `lus build` or `lus run`, the one that holds
  `main`. A `pub` definition of it that is not a `0 function` is a symbol,
unless it has a `Type` binder or a key: then it has no one C type and is
not a symbol. An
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
    order. A `Ref T` is `const T *`. A `Mut T` is `T *`, and is not in the
    C result. A `Ptr(T, id)` is `T *`, and the identity is nowhere. Tokens,
    lends of tokens and erased binders are absent. So
    `extern fill: function (n: u64, buf: Mut Array(u64, nat(n)), value: u64)
    -> Eq(buf.deref, [value; nat(n)]);` is `void fill(size_t, uint64_t *,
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
`match e { }` with `e: Empty`, the code is unreachable. Both arguments need the erased
context to be consistent, and that rests on the externs: their types have to
be true of the machine, all together (section 2.2). That is what makes proofs
free.

A generic definition is compiled once per instance, and at an instance a
binder has the presence its class gives there. A body that matches on,
reads or stores a binder that the instance erases is refused at that
instance, naming the definition, the argument and the binder: give the
type parameter the class `*` or `1`, or match on a type with a tag.
`Option(Lt(i, n))` has no tag; `Maybe(Lt(i, n))` has one. The error is
LUS6008.

## 6. System library

All of it is `extern` declarations plus definitions. The library is in
`std/`, under the root `std`; the programs are in `examples/`.

| File | Contents |
|---|---|
| `prelude.lus` | `Unit`, `Empty`, `Not`, `absurd`, `Eq`, `sym`, `trans`, `cast`, `cong`, `Option`, `Result`, `Dec`, `Maybe`, `NoSize`, `Nat`, `add`, `sub`, `half`, `Le`, `Lt`, `Acc`, `wf_nat`, `Lex`, `wf_lex`, `List`, `length`, `append`, `replicate`, `take`, `drop`, `snoc`, `set_nth`, `nth`, `nth_same`, `Place`, `Content`, `contents`, `content_at`, `update`, `Array`, lemmas with proofs. `std.prelude`, always in scope |
| `machine.lus` | `u64` with its `Nat` shadow, `nat_inj`, `lt_u64`, `eq_u64`, `succ_u64`, `sub_u64`, `half_u64`, `add_u64`, `add_u64_checked`. `std.machine`, always in scope |
| `memory.lus` | `Region`, `heap`, `Heap`, `Whole`, `part_of`, `Ptr(T, id)`, `array_len`, the trait `Allocator(id)` and its one instance `malloc` over `alloc`, `alloc_array`, `resize_array`, `free`, `free_array`; `checker_heap` and `close_checker_heap`, the state of `malloc` in the checker's memory (section 2.15); `split`, `join`, `whole`, `move_array`; the identities `stack` with `alloca`, `libc` with `free_libc`, and `static` |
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
extern fopen: function (path: Ref Str, mode: Ref Str) -> Option(Ptr(File, files));
extern fclose: function (file: Ptr(File, files));
```

`fclose` is the `free` of `files`, and nothing allocates in it from
Luminus, so it is no instance of `Allocator`. An `extern` that returns a
pointer into one of its arguments, `strchr`, is declared returning an
offset, `Option(u64)`: no type says which cell it points into.

## 7. References

Theory the core follows:

- Atkey, *The Syntax and Semantics of Quantitative Type Theory*, LICS 2018.
  Semiring on binders; types in the erased fragment.
- McBride, *I Got Plenty o' Nuttin'*, 2016. Origin of `{0, 1, w}`.
- Brady, *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021.
  QTT as the core of a real language; resources without linear types.
- Theocharis and Brady, *Type Theory With Erasure*, 2026. Erased universe,
  match on erased data only in erased positions, non-interference theorem.
  Rule 5 of section 1.3 is not covered by it.
- Letouzey, *Extraction in Coq: An Overview*, CiE 2008. Singleton
  elimination: a match on a proof whose type has one constructor with only
  proof fields extracts to its branch. This is rule 5.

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

Systems the externs come from:

- Lattuada et al., *Verus: Verifying Rust Programs using Linear Ghost Types*,
  OOPSLA 2023. `PointsTo`, the zero-cost linear ghost state of a cell,
  which is the content of a cell here (section 2.10).
- Xi, ATS. Views `T@L`, `array_v` as iterated separating conjunction.
- Protzenko et al., *Verified Low-Level Programming Embedded in F\**,
  ICFP 2017. Specifications erased at extraction.
- Boyland, *Checking Interference with Fractional Permissions*, SAS 2003.
  Many readers of one cell and one writer, which `ref` and `mut` are here
  (section 4.6).
- Weiss et al., *Oxide: The Essence of Rust*, 2019, and the origins of
  Mojo. The type of a reference names what it borrows from, as `Ref e`
  names its cell (section 4.6).
- Ahmed, Fluet and Morrisett, *L3: A Linear Language with Locations*,
  Fundamenta Informaticae 2007. A strong update: the type of a cell changes
  with a write, as `Mut e -> U` does.
- Matsushita, Tsukada and Kobayashi, *RustHorn*, TOPLAS 2021. The final
  value of a mutable borrow as a prophecy, which `U` may name.
- Davies and Pfenning, *A Modal Analysis of Staged Computation*, JACM 2001,
  and Kovács, *Staged Compilation with Two-Level Type Theory*, ICFP 2022.
  `Const T` is a value of the earlier stage (section 2.15).
- Marshall, Vollmer and Orchard, *Linearity and Uniqueness: An Entente
  Cordiale*, ESOP 2022. Why a copyable `Const` holds no writer.
- Austral. Consumption rules and token sequencing without GC.
- Clean. `World` as uniqueness token.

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
| LUS1010 | a module or a root where a type or a value is asked | The path: "a module has no type: bind it, or reach a field"; "a root is the head of a path, not a value". |
| LUS1011 | a `pub` signature mentions a private name | The `pub` definition or constructor, and the private definition its type mentions: "`make` is `pub` and its type mentions `Secret`, which is not". |
| LUS1012 | a label is never mentioned | The label, and the `function`, `type` or `loop` it names. `self` or `Self` names the innermost one. |
| LUS1013 | a root that is not a directory, two roots with one name, one directory under two names, or a name that is a file and a folder | The `--root` arguments, or the path. |
| LUS2001 | type mismatch | Both types in normal form, as they are written, implicit arguments left out, and the first argument where they differ. When the two would print the same, that argument by name on both sides: "expected `Vec(items, T = u64)`, found `Vec(items, T = Str)`". When section 3.4 was tried, the equation it could not prove, with what LUS3001 and LUS3002 show. When a scrutinee was abstracted, the entry of the context that stayed unrefined. |
| LUS2002 | cannot infer | The expected type of the hole, the unknown that stayed open, and each equation that still waits on it. For a binder left out, "cannot infer `name`; write `name = ...`". |
| LUS2003 | unreachable branch | The earlier branch that covers it. When no branch covers it and the indices rule the constructor out, the two indices that cannot be equal. |
| LUS2004 | retired | Was "ambiguous constructor". A constructor is `.name` in the type the place expects, or `Type.name` (section 2.3). |
| LUS2005 | retired | Was "cannot decide whether a constructor fits". An index equation that no rule decides is a hypothesis of the branch (section 2.6). |
| LUS2006 | universe levels form a cycle | The definitions along the cycle, each with the use that put it there. |
| LUS2007 | retired | Was "a path on a permission whose stored value is not taken apart". There are no permissions (section 2.10). |
| LUS2008 | wrong number of arguments | The explicit parameters, by name, and how many arguments came. The same for the parameters of a lambda and the fields of a tuple value. |
| LUS2009 | no binder of that name | The name, and the binders of what is called: "`name` is not a binder of `f`". |
| LUS2010 | a value that is not a function is called | Its type. |
| LUS2011 | a value has no such field | The type, and its fields when it has any, the closest first. A module shows its `pub` names: "`memory` has no `Hepa`". A step goes through a `Ptr` or a lend, so `.deref` before a field or an index is "write `p.f`: the step goes through the pointer", and `.deref` on what is neither is "`x` points to nothing". |
| LUS2012 | a block has no value, and one is expected here | The block, the `;` or the binding it ends with, and the type that is expected. The fix is to drop the `;` of the last expression, or to add an expression. |
| LUS2013 | a match on a value whose type has no constructors to look at | The type, and whether it is declared with `extern`, or what it is when it is not a declared type: a function type, `Type`. |
| LUS2014 | a constructor has no branch | The constructors that fit and have none, each as the branch to write, with its fields named. |
| LUS2015 | a u64 literal does not fit | The literal. |
| LUS2016 | an operator cannot be used here | The reason: a type or an erased argument has no statement to put the operator in front of, or `/` has something other than the literal `2` on its right. |
| LUS2017 | a declaration writes bare `Type` | The declaration: "declare the class", `0 Type`, `1 Type` or `* Type`. |
| LUS2018 | a prefix that does not fit, says nothing, or stands inside a larger type | The prefix, the type it stands on, and its class: `* Heap` does not fit, `1 Heap` and `* u64` say nothing, `Option(0 Heap)` stands inside a larger type. So are `1 function` and `* function`, a mark before `type` that a field of class `1` does not allow, `const` on a value form, on a term of class `0`, on a cell or inside `const`, `0` on a key, `Const` anywhere but where section 2.15 puts it, and `Const Mut T` on a function that runs: "a key is copied into every copy of the body, and a writer is unique". |
| LUS2019 | a class argument does not fit | The argument, its class, and the class the binder asks for: a `T: * Type` given a type that is not `*`, a `T: 1 Type` given one of class `0`. A `Ptr(T, static)` over a `T` that is not `*`. |
| LUS2020 | an entry is not written as the callee asks | The entry and the rule: "missing `name = ...`", "`base` comes before `len`", "`T` is erased; write it after `cap`", "write `name`", "leave it out", "write `.Yes`", "`new` takes its arguments by name: write `cap = 16`", "`le_trans` takes its arguments by position". |
| LUS2021 | a hole in a runtime position | The hole, and the value unification gives: "write `head` here". |
| LUS2022 | a default on a binder the call cannot leave out | The binder and its type: "`u64` runs; a value that runs is written at the call". At a call, a default that does not fit there: the binder and its value. |
| LUS2023 | a tuple type where a value is expected | The list: "a tuple value writes a runtime field as `name = value`". |
| LUS2024 | an unknown constructor | The constructor, and the constructors of the type. Where a tuple type is expected, `.None` for one: a tuple type has no constructors. |
| LUS2025 | a constructor with nothing to give its type | The constructor: write `Type.name`, or declare the type of the binding. |
| LUS2026 | a catch-all that covers one constructor | The catch-all and the constructor: "`_` covers only `.None`; write `.None`", "`other` covers only `.Cons`; write `.Cons(_, _) as other`". |
| LUS2027 | a block has a value, and none is expected here | The expression, and the function or the branch that expects none. The fix is a `;`, or a `-> T` on the function. A binding of a call that has no value: the call, which "has no value". |
| LUS2028 | a closed computation without `const` | The subterm: "`crc_step(crc = 255)` depends on nothing: write `const crc_step(crc = 255)` for the checker to compute it, or give it an input". |
| LUS2029 | a `const` is stuck | The head that stopped it, and what it is: "stuck at `input`, a parameter", "stuck at `puts`, an extern with no equation", "stuck at `spin`, which may not end". |
| LUS2030 | a key given a term that is not closed | The key and the runtime variable the term mentions: "`n` is a key: give it a constant". For an instance, the instances of that type in scope: "`ord` is a key: give it an instance, `ord = ord.of_u64`". |
| LUS2031 | a declared or top-level value of class `1` | The declaration or the definition, and its type. Each mention would be a fresh resource from nothing; a module that hands out a resource writes a function. |
| LUS2032 | a binding takes a name already in scope | The name and where it was bound: "`x` already exists: write `mut x = e`". There is no shadowing (section 2.7). |
| LUS2033 | a function the checker runs has a runtime binder that is not `Const` | The function and the binder: "`f` runs in the checker: write `x: Const u64`" (section 2.15). |
| LUS2034 | a write to a constant, or a call the checker runs, on a path that depends on the input | The write or the call, and the `match` on a runtime value or the loop that runs around it (section 2.15). |
| LUS2035 | a computed value that cannot reach runtime code | The value and what it holds: a token or a lend of the checker's memory in a value runtime code receives, or `ref` or `mut` of a constant in runtime code: "`n` is computed and has no cell here: write `ref const n`, or call a function the checker runs" (section 2.15). |
| LUS2036 | a tuple value where a type is expected | The list: "a tuple type names its fields: `(a: u64, b: u64)`" (section 2.13). |
| LUS3001 | an arithmetic hole fails | The goal in normal form, the hypotheses that were read, by name, or by origin when they have none ("the proof of `i < n` bound by `_` at line N", the equation of a branch), and the counterexample: a number for each atom. |
| LUS3002 | an equality hole fails | The two normal forms, the first place where they differ, and the hypotheses that were read, by name or by origin. When the place is an argument that something depends on (section 3.2), the message says so. |
| LUS3003 | `NoSize` fails | The field that has a size, or the two constructors whose results unify or may unify. |
| LUS3004 | retired | Was "cannot infer the measure". A recursion that no rule proves to end is LUS5005. |
| LUS4001 | usage of `name` does not match its type | The path (`vector.buf`), the class of its type, the count that was found, and the branch or exit where it differs, with its line. `[e; n]` with `e` of class `1`: `e` is used `n` times. |
| LUS4002 | an erased definition is used at runtime | The definition, and the first thing in it that only works erased. For a `0 function` declaration, the parameter or result that has a size, or that it has no address when it is used as a value. `x = .Uninit;`: a value of an erased type at runtime. |
| LUS4003 | a runtime match on an erased value | The value, its type and its class, and what the type gives to look at: its constructors, or the field that is not of class `0`. |
| LUS4004 | a lambda or a local function captures a runtime variable | The variable and where the lambda mentions it. Runtime context goes in as explicit state (section 4.5). |
| LUS4005 | a read of a cell that is not full | The path, and where it was emptied: "`x` is uninit since line 12, where it was moved". A write to a field of a record cell whose content is `.Uninit` is refused the same way. |
| LUS4006 | a cell that cannot die | The cell and what it holds, at `}` or at `free`: "`x` holds a `Vec`: it cannot be dropped", "cannot be freed". |
| LUS4007 | a write that breaks a later field | The field whose type mentions the one written: "`buf_ok` depends on `buf`: take `vector` apart". |
| LUS4008 | two indices neither equal nor apart | The two paths, the write, and the side that fails with its counterexample: "`buf[i]` may be `buf[j]`, written at line 8: neither equal nor apart is decided". |
| LUS4009 | a lend at a call does not match the parameter | The argument and the parameter: a `ref` or a `mut` missing, wrong or extra. Or the two lends of one cell in one call, a `mut` or a move beside another lend. |
| LUS4010 | a reader is written, moved out of, or consumed | The reader and what was done to it: "`p` is a reader: it cannot be written", "cannot be moved out of", "cannot be consumed". |
| LUS4011 | a `mut` leaves with a content it did not promise | The parameter: "`p` leaves with a `T`: it promised a `U`", or "the content of `m`'s cell is not known here: state it in the result". |
| LUS4012 | a cell is used while it is lent | The cell, what was done to it, the live value whose type cites it and its next use on that path: "`buf` is lent to `r`, still used at line N". At `free` or `}`: "`buf` is lent: `r`, left at line N, is still alive". |
| LUS4013 | a stack address or a lend of a local leaves its frame | The `Ptr(T, stack)` or the lend, the local, and where it goes: a field, a result, a loop state, a tail call. A field that lends a field held inline, not behind a `Ptr`, of the same record (section 4.6). |
| LUS4014 | `alloca` inside a loop body | The `alloca` and the loop. |
| LUS4015 | a lend of something that is not a cell of the right kind | The lend and what it stands on: a call, a literal or an operator ("a lend needs an owner"), a value of class `0`, a doubled prefix `ref ref e` or `mut mut e` ("bind it first: `r = ref x; ref r`"), `mut r.deref` of a reader ("`r` is a reader"), `Ref src` of a ghost reader ("`src` is erased and has no address: write `src.deref`"), and `Mut Const T` ("nothing computed is a cell that runtime code writes"). A variable that holds a lend is a cell: `ref r` lends it. |
| LUS4016 | the `U` of a `mut` does not fit the cell | The two types, and where their layouts differ: "`U` does not fit the cell of `T`". A write `mut x = e` whose `e` has another layout is the same error. |
| LUS4017 | a lend type names no cell where it must | The result or the field, and its type: a `Ref T` or a `Mut T` whose operand is a type, "name the cell: `-> Ref p.deref`" (section 4.6). |
| LUS5001 | recursion is not structural | The call. The message says to write a `fuel`, or to write a `loop`. |
| LUS5002 | a call to a loop is not in tail position | The call, and what runs after it. Inside a lambda, `self` is the loop: a label on the enclosing `function` reaches it. |
| LUS5003 | something that may not end is in an erased position | The `unbounded` loop it comes from. |
| LUS5004 | a type mentions itself where it is not strictly positive | The field, the occurrence, and the function type or the former that puts it there. |
| LUS5005 | cannot prove that it ends | What was tried: the parameters for structural recursion, then each measure of section 2.14 with the counterexample of the best one. And the two ways out: write a `fuel`, or `unbounded` on a loop. |
| LUS6001 | a `0 function` written to run handles a value with a size | The parameter or result, and why its type has a size. |
| LUS6002 | a runtime binder has no layout | The erased value the type is stuck on, or the length that runs: "`Array(u64, nat(count))` has no layout here: `count` runs; allocate it". |
| LUS6003 | retired | Was "a recursive call needs a new lambda type at every turn". A lambda captures no runtime variable (section 2.5). |
| LUS6004 | a definition calls itself at a larger type | The call, and the two instances, with their `Type` arguments and keys: the one being built and the larger one it asks for. |
| LUS6005 | `main` has the wrong type | Its type, and the one it has to have: `function (host: Ref Host)`, with no value. |
| LUS6006 | an `extern` symbol has two C types | The two declarations, or the two instances of one generic `extern`, and the C types each gives the symbol. A `0 function` and an instruction of the backend's table are no symbols. |
| LUS6007 | retired | Was "a function value with captures is stored or returned". A function value is a code address (section 5). |
| LUS6008 | an instance erases a binder the generic body reads or matches on | The definition, the argument and the binder: "give `T` the class `*` or `1`, or match on a type with a tag". |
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
syntax error is not checked further, and neither is a module that reaches
it. In a module that is checked, each top-level definition gives at most one
error, the first one in it: what follows a first error in a body is mostly
its echo. A definition that failed keeps its declared type, so the ones that
mention it are still checked. With no declared type they are not, and the
run lists them as not checked. A module that reaches a file with a syntax
error, a module that was not found, or a module on a cycle, is listed the
same way: `not checked: NAME (imports NAME)` in the text form, where
`imports` is the word the command prints for "reaches", and an object
`{"not_checked": NAME, "because": NAME}` after the errors in the JSON form.
A definition is `not checked: MODULE.NAME (mentions NAME)`, with the first
name it mentions that has no type, and the same object. Errors come in the order of the modules, a
module after the ones it reaches and ties by path, and inside a module by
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
