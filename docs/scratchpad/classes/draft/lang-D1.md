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
the checker, and a key, `name: const T`, is closed at every call
(section 2.15). The two axes cross in four combinations:

| | Class | Known by the checker | Example |
|---|---|---|---|
| a constant | `*` | yes | `limit = 4096;`, `const crc_step(crc = 255)` |
| a ghost | `0` | no | the `items` of a `Vec` |
| a resource | `1` | no | a `Heap` |
| a key | the class of its type | in the body; erased at the call | `n: const u64`, `ord: const Ord(T)` |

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
- A result of class `1` or `*`, no result, or a `mut` parameter: runs. The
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
   value has a projection `val`, the content of the cell it names, a
   `Cell(T)`: computed when the cell is in scope, stuck otherwise, and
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
   not reduce counts as `1`. The classes of `Ptr`, `[T; n]`, `ref T` and
   `mut T -> U` are in sections 2.10 and 4.6.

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
   when its type has at most one constructor and all of that constructor's
   fields are `0` (a subsingleton). Such a match has one branch, binds nothing
   at runtime, and compiles to the branch body, so it is no use of the value
   it looks at. `Eq` is the main example; it is how `cast` works. A `match` with no branch on an erased value is
   allowed in a runtime position as well when no constructor fits its type
   by the rules of section 2.6: it looks at nothing and compiles to nothing,
   as `nth` refutes `Lt(n, zero)`. The same goes for an owned value of a type with no
   size (section 3.3). Such a type may have several constructors and still no
   tag, so runtime code may take its value apart only where exactly one
   constructor unifies with its type. The program first learns which one,
   from a runtime test and a lemma, and then the match is no instruction
   (`pop` in `chain.lus`).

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
          | pattern = expr ;                          a binding, or a write through a path (blocks only)
          | name : expr = expr ;                      a binding with a type (blocks only)
          | pattern = expr else { branch* } ;         a binding with exits (blocks only)
          | expr ;                                    a statement (blocks only)
block   ::= { stmt* [ expr ] }                        the last expression has no ;
expr    ::= prefix* operand | expr op expr
prefix  ::= mark | ref | mut | const                  in this order, each at most once
mark    ::= 0 | 1 | *
operand ::= primary postfix*                          no postfix after a primary that ends in }
postfix ::= ( arg, ... ) | . name | [ expr ]
primary ::= Type | self | Self | name | number | string | _ | . Ctor
          | ( binder, binder, ... )                   a tuple type
          | ( arg, arg, ... )                         a tuple value
          | [ expr, ... ] | [ expr ; expr ]           a list or an array, a type or a value
          | block
          | [mark] type [name] [ ( binder, ... ) ] { ctor, ... }
          | [mark] function [name] ( binder, ... ) [ -> expr ] [ block ]
          | function ( field, ... ) block             a lambda
          | match expr { branch* }
          | loop [name] ( state, ... ) [unbounded] block
          | mut operand -> operand                    the type of a writer that changes the type
binder  ::= name : expr [ = expr ]
arg     ::= expr | name = expr
field   ::= [pub] pattern | [pub] name = pattern
ctor    ::= [pub] Ctor [ ( binder, ... ) ] [ : expr ]
state   ::= name [ : expr ] [ = expr ]
branch  ::= pattern block
pattern ::= . Ctor [ ( field, ... ) ] | ( field, field, ... ) | name | _
          | pattern as name | name step step*         the last only in a binding
step    ::= . name | [ expr ]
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
  `type`, `function`, `(`, `[`, `ref`, `mut`, `const` or `Self`. Otherwise
  `0` and `1` are numbers, and `*` is an error.
- **Prefixes** stand in the order mark, `ref` or `mut`, `const`, each at
  most once. Out of order or repeated is an error: `const ref e` is "write
  `ref const e`". A prefix binds tighter than an operator and looser than a
  postfix: `ref x.f[i]` lends the path, and `const f(x) + y` is
  `{ const f(x) } + y`. What a prefix means on what it stands on is in
  sections 1.2, 4.6 and 2.15.
- **`mut X -> Y`.** After `mut` and its operand, a `->` belongs to the
  `mut`. The `->` of a function type follows its `)`, so the two never
  meet.
- **`(`.** The first entry decides what a parenthesized list is. `name :`
  starts a tuple type, and every entry is then a binder. Anything else
  starts a tuple value or a pattern, whose entries are arguments or fields.
  A `:` entry beside an entry without `:` is an error. One entry without
  `:` is an error unless it is `name = expr`, or `name = pattern` in a
  pattern: `(e)` is "write `{ e }`", since `{ e }` groups, and a bare
  pattern of one entry is written without the parentheses. One entry
  with `:` is an error: there is no tuple of one. `()` does not exist.
  `name : e` in an argument list, a tuple value included, is the error
  "an argument by name is `name = e`".
- **`name =`** at the start of an entry is a label. `==` is another token,
  and a statement never stands inside parentheses.
- **`.`** where an operand or a pattern is expected starts a constructor.
  After an operand it is a field step.
- **No postfix follows a primary that ends in `}`**: a block, a `match`, a
  `loop`, a `type`, a `function` with a body, a lambda. Its `}` ends the
  operand. So after a branch's `}` the next `.` starts a pattern, and a
  function that is computed is bound before it is called:
  `h = compose(f, g); h(x)`.
- **`[`** where an operand is expected starts a list `[a, b]` or an array
  `[e; n]`, each a type or a value by where it stands. After an operand it
  is an index. A pattern never starts with `[`: `[a, ..rest]` is "write
  `.Cons(a, rest)`".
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
- **A binding against a statement.** `pattern = expr ;` is a binding, read
  by the first `=` at the depth of the block. With a path as its pattern it
  writes through that path (section 2.10). A path nested inside a tuple
  or a constructor pattern is the error "a path is not a pattern": a
  write to two paths from one call is two statements. At the top level a
  tuple pattern is a pattern on a module (section 2.9), and no other
  pattern binding stands there. A top-level statement that starts with a
  name is a definition or a declaration, so `cell.value = 1;` there is
  "found `.`, expected `=`".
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
`continue`, a mark of mutability on a binder, operator overloading,
implicit destructors, implicit copies, unwinding, type classes with
instance search.

**Tokens.** A source file is UTF-8, and outside comments and string literals
it is ASCII. White space only separates tokens.

- The punctuation is `(` `)` `{` `}` `[` `]` `,` `:` `;` `.` `=` `==` `->`
  `=>` `*` `<` `+` `-` `/`. `=>` is read as one token and no rule takes
  it, so it is always a syntax error.
- A comment runs from `//` to the end of the line. There is no block
  comment.
- A name is a letter or `_`, followed by letters, digits and `_`. Case has no
  meaning to the checker. `_` by itself is the hole.
- The reserved words are `Type`, `type`, `function`, `match`, `as`, `else`,
  `loop`, `unbounded`, `pub`, `extern`, `self`, `Self`, `const`, `ref` and
  `mut`. None of them can be a name. `tuple`, `return`, `decreases`,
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

`puts(ref host, text = "hello")` is a call and `open_heap(ref host)` is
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
extern fill: function (n: u64, buf: mut [u64; nat(n)], value: u64) -> Eq(buf, [value; nat(n)]);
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
pub extern mutex_new: function (host: ref Host) -> Mutex;
```

An opaque C type is declared with no size and held behind a `Ptr` whose
identity is the C side's, which owns the memory (section 6). Declaring a
`function` that returns an opaque type by value is a false prototype, of
the same kind as declaring `puts` without `text`. Every `extern` is the
trust boundary, and the prototype is part of what it asserts.

One declared type is neither a layout nor a token: `Str`, the bytes of a
string, ending in a zero byte. `extern Str: * Type` has no size of its own,
so a `Str` is never a local or a field, and it is held behind `ref` or
`Ptr`. `ref Str` is `const char *`. A string literal is a `ref Str` of
class `*` that never dies, static data (sections 2.11, 4.6).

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
callee in a runtime position and an erased one in an erased position
(section 2.14). A module is neither: every field of it is named, in any
order (section 2.9). Nothing marks a binder, and a binder has one name.

**A runtime callee.** Its binders of class `1` or `*` are **named**, and
its binders of class `0` are **implicit**.

- A named binder is written `name = e`, or the bare `name` when the value
  is the variable of that name, or `ref name` or `mut name` when the
  argument is that lend of the variable of that name. A lend on a path is
  written by name: `buf = mut vector.buf`. `name = name` written out is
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
    vector: ref Vec(items, A = A),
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
whose name occurs in the type of a later binder or in the result type,
where unification can find it, is **implicit**. An occurrence counts when
it is bare, or an argument of a constructor, of a `type`, of a declared
former, of a function type, of a tuple type, of `ref`, of `mut` or of
`[T; n]`, through any depth of those. It never counts under a defined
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
callee is the same, with its positional entries first. So a call that
gives the same arguments has one spelling. A pattern on a runtime value
follows the same order (section 2.6). A pattern on a module is in any order
(section 2.9).

**What is left out.** A slot the entries do not fill is found by
unification with the other arguments and the expected type, as below, then,
when its type is a goal form, by sections 3.1 to 3.3. What is still open is
the error "cannot infer `name`; write `name = ...`". A slot that runs is
never found. Unification finds a binder where it stands as an argument of a
constructor, of a `type` or of a declared former in the type of another
argument or in the expected type: `T` and `items` in `Vec(items)`. Under a
function it does not: a `0` binder of a runtime callee that occurs only as
`nat(at)` stays open whatever is passed, and the call writes it, `at = 1`.

**Defaults.** A binder written `name: T = e` has a default. A call leaves it
out, and the argument is `e`; or writes it, `name = e'`, with the implicit
entries. A default goes only on a binder that a call may leave out: one of
class `0`, a key (section 2.15), or any binder of an erased callee, a
`type` included (section 2.4). On any other binder it is an error: "`u64`
runs; a value that runs is written at the call". `e` is checked at the
declaration under the binders before it, and only those: a telescope has
no other order. Of a runtime callee, a binder with a default is left out or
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

**Keys.** A key, `name: const T` (section 2.15), is written at a call as an
implicit binder is: left out and found, or `name = e`. What is found or
written has to be closed; a term that mentions a runtime variable of the
caller is the error "`n` is a key: give it a constant". An instance of a
trait is passed as a key, `ord = ord.of_u64` (section 4.7), and a default
on a key is allowed.

**Lends.** A `ref` or a `mut` is written on the argument at the call:
`vec.get(ref vector, index = mid)`, `vec.new(state = mut heap, ...)`,
`fill(n = 4, buf = mut p.val, value = 0)`. Which lend a parameter asks is
in its type (section 2.5). The `U` of a parameter `mut T -> U` is
elaborated with the result type, under every parameter. In the result type
the name of a `mut` parameter is the exit content of its cell, and in the
parameter list it is the entry content: `fill -> Eq(buf, [value; nat(n)])`
says what `fill` leaves in `buf`.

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
tuple type is expected it is an error. The parameters of its `type` are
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
type with no `->` has no result and is `*`. So is one with a `mut`
parameter, even when its result is a fact about what it writes,
`fill -> Eq(buf, [value; nat(n)])`: it writes, so it runs. A mark before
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

**Parameters that lend.** A parameter `p: ref T` is a reader of a cell of
the caller's, and `p: mut T -> U` a writer, which holds a `T` on entry and
a `U` when the lend ends; `mut T` alone is `mut T -> T` (section 4.6). At
the call the argument is `ref x` or `mut x`, on a variable or on a path,
with `x` a variable in scope whose cell at that path holds a `T`. A missing
`ref` or `mut`, the wrong one, or an extra one is an error.
`f(a = ref x, b = ref x)` is two readers of one cell and is allowed.
`f(a = mut x, b = ref x)`, `f(a = mut x, b = mut x)` and
`f(a = x, b = ref x)` are errors: a `mut` or a move beside another lend of
the same cell in one call. After the call the cell holds a `U`, with the
content the result states, when `p` was `mut T -> U`, and what it held when
`p` was `ref T`, unless the body kept the lend, and then the result's type
says so. What the body may do with a reader and a writer is section 4.6.

**A function with no value.** `function (binders) { body }` without
`-> T` has no value. Its body has none, and a call of it is a statement:
`puts(ref host, text = "hello");`. Binding the result of such a call is an
error: it has no value. Such a function runs: its type is not of class `0`.
`main` is one:

```
main = function (host: ref Host) {
    puts(ref host, text = "hello");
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
explicit state: a record, and a function that takes the state and the
input, as `fold` and `unwrap_or_else` do (section 4.5). So a lambda is a
code address, as a named function is, and nothing stands behind a function
value. A lambda captures no lend either: what its body reads through goes
in as state (section 4.6).

Lambdas stay in runtime code because most of what a body uses in this language
is erased context: indices, invariants, the facts a hole reads. A named
function has to restate each of them in its signature. A lambda captures them,
and a `0` capture costs nothing.

A lambda binds no `self`. Inside a lambda `self` is the enclosing function,
`acc(function (lower) { self(lower) })`. A lambda's body is never in tail
position (section 2.14), so a `self` of an enclosing `loop` inside a lambda
is an error, and the message says to label the enclosing `function` to
reach it. A function that must recurse on itself is written with a
declared type.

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
walk = function (node: ref Node, rest: List(u64), fuel: Acc(Lt, length(rest)) = wf_nat()) -> u64 { ... };
```

calls itself with `fuel = fuel.below(shorter(tail))`, and `rest` is found
from it. A written fuel is a parameter, so it is part of the function's
type.

### 2.15 Constants and keys

`const e` says the checker computes `e`. `name: const T` says every call
gives `name` a value the checker knows, and the definition is compiled once
per value. `0` does not change: it says what is not in the running program,
and a ghost may depend on the input (section 1.1).

**Grammar.** `const` is a prefix of an expression, and of the type of a
binder, where it makes the binder a key. Anywhere else in a type it is an
error, as `0 u64` is only at the head (section 1.2). `const` binds tighter
than an operator and looser than an application: `const f(x) + y` is
`{ const f(x) } + y`, and `const { f(x) + y }` covers both. With other
prefixes it stands last: mark, `ref` or `mut`, `const` (section 2.1).

**Value forms, and what is closed.** A **value form** is a literal, a
string, a constructor or a tuple applied to value forms with its erased
fields dropped, a lambda (it captures erased variables only, section 2.5),
the name of a function, a type (`Type`, a `type`, a function type, a tuple
type), an `extern` value with a size, or a path or a constant offset on
one: `UART0[1]` is an address constant the linker resolves, as in C.

A term is **closed** when it mentions no runtime variable: a parameter, a
loop state or a name bound by a pattern, of class `1` or `*`. An erased
binder is not one, so a record of lambdas built from erased arguments only
is closed, and its lambdas are code addresses. Top-level names are not
variables. A binding is transparent (section 2.7), so a name bound to a
closed term is closed, and a pattern on a closed value form binds closed
names. A key is not a runtime variable.

`const e` normalizes `e`. When the normal form is a value form, that is the
value of `const e`. Otherwise it is an error that names the head that
stopped it (LUS2029): "stuck at `input`, a parameter", "stuck at `puts`, an
extern with no equation", "stuck at `spin`, which may not end". The
evaluation has a limit of 10,000,000 steps, and a `const` cut short there
is a limit of the compiler, not of the language (LUS9005, section 8).

**In runtime code.** A `const` value stands where a value of its type is
expected, and the code receives the value form:

- Class `*`: an immediate at each mention. A record of `*` fields is its
  fields as immediates, and a function is its code address. A `const` of
  more than a few words, a table, is copied at each mention. To read it in
  place the program binds the frozen reader, `table = ref const
  crc_table();`, static data (section 4.6). A string literal is such a
  reader already, a `ref Str` (section 2.2). Until the backend has an
  emitter for constant data, `ref const e` on anything but a string
  literal is refused as a limit (LUS9004, section 8).
- Class `1`: a fresh value at each mention, consumed once as any `1`. It is
  always a constructor with no token inside, because a token has no value
  form.
- Class `0`: nothing at runtime, but the value is closed, so a type stuck on
  it has a layout, and a `match` on it in runtime code is decided.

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
is a binding. Several constants from one `const` are a tuple and a pattern:

```
limit = 4096;                                  // a value form: an immediate
limit = const { 4000 + 96 };                   // the checker adds: an immediate 4096
limit = 4000 + 96;                             // error: depends on nothing
k = const { crc_step(crc = 255) + crc_step(crc = 1) };
total = next + k;
(mask, seed) = const (mask = low_bits(bits = 12), seed = crc_step(crc = 255));
```

**What adds nothing.** `const` inside `const`, `const` on a value form, and
`const` on a term of class `0`, a type, a proof, a `Nat`, add nothing and
are errors, as a mark equal to the class is (section 1.2, LUS2018). A term
of class `0` is the checker's by its class and never writes `const`. The one
place `const` says something about a `0` type is a key, and the one place it
stands on a value form is `ref const e`, where it makes the reader frozen.

**Keys.** A binder `name: const T` is a **key**. At a call it is written as
an implicit binder is: left out and found, or `name = e` (section 2.3). The
term found or written has to be closed. One that mentions a runtime
variable of the caller is an error at the call (LUS2030): "`n` is a key:
give it a constant", and for an instance, "`ord` is a key: give it an
instance, `ord = ord.of_u64`", with the instances of that type in scope
listed. At the call a key is erased: nothing is passed, and the value is
chosen.

The definition is compiled once per value of its keys, together with its
`Type` binders. Inside the body a key has the class of its type and is a
closed value. It stands as an immediate. A `match` on a key of an inductive
type is decided per instance and compiles to the branch taken. A key of
`u64` is compared, `n == 0`, and the `Dec` is closed. A type stuck on a key
has a layout. `T: Type` and a binder of a family of types are keys without
the word. A key of class `*`, `n: const u64`, is Rust's `const N: usize`. A
key of class `0` is a value the layout of a runtime binder may depend on. A
key of class `1` is allowed, and is a fresh value at each mention. An
instance of a trait, `ord: const Ord(T)`, is a key whose fields are code
addresses, so every call through it is direct (section 4.7). A default on a
key is closed by its rule (section 2.3) and is allowed. `0` on a key is an
error: a key is erased at the call already.

A definition has one body per distinct value of its keys reached from
`main`, as per `Type` argument, and that is code size: a key that takes many
values is an input, not a key. A self call, or a call inside the cycle of
forward declarations, passes every key unchanged, as it passes `T`
(LUS6004). A computation over a key's value is a `const`, not a recursion.

```
scan = function (input: u64, n: const u64) -> u64 {
    step = const crc_step(crc = 255);   // an immediate
    next = crc_step(crc = input);       // runs
    base = crc_step(crc = n);           // error: closed, since n is a key; write const
    bad = const crc_step(crc = input);  // error: stuck at input
    ...
};

scan(input = x, n = 8);                 // scan compiled for n = 8
```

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
- Any other `extern function` has no equation and never reduces. A `const`
  that reaches it is stuck at it, and a closed call of it in runtime code
  runs. Whether a call reduces is read off signatures and never off a body.
- A definition that may not end never reduces (section 2.8). A `const` that
  reaches one is stuck at it, and a closed call of it runs.
- Everything else reduces as the checker reduces erased code, bodies of
  runtime functions included: `loop`, `match` on a `Dec`, tuples, field
  paths. Nothing here allocates: `alloc`, and every function that takes a
  `mut` or a `Ptr`, needs a cell that no closed term has, so a `const` that
  reaches one is stuck there.

**What stays.**

- `0`, and rule 1 of 1.3: in a type or a proof every variable counts 0, and
  `const` is not looked at there either.
- The inference of 1.2 for a result of unknown class: a runtime mention of a
  `const` value is not a runtime use of a variable of class `0`, so a
  definition that mentions one is not inferred erased by it.
- Section 2.7: a binding is transparent, which is what makes a bound closed
  term closed.
- Nothing about `1` and `*` in code that is not closed. What runs, runs.
