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
  integers) enters as a name with a type and no body. The type is what the
  checker assumes about it. `extern name: T;` is something that exists when
  the program runs, and its implementation lives in C or in the backend.
  `axiom name: T;` is something only the checker sees: it has no size and
  produces no code (section 2.2). The checker knows that `CellPerm` is a value
  that must be used exactly once and that `write` requires a `CellPerm` in
  state `uninit`, and it reads both from their types. This is the design of
  Verus (linear ghost permissions) and ATS (views): memory is a library. The
  one fact about memory in the theory is that a record in a cell occupies the
  cells of its fields (section 2.10).

The `extern` and `axiom` declarations are the trust boundary of a program.
Everything else in the source is checked.

The checker is trusted too, and it is more than the rules of section 1.
Four parts of it are named here so that nobody has to find them: closed
`Nat` values computed in binary (section 2.11), the rule for a record in a
cell (2.10), the checker of arithmetic certificates (3.1), and the backend's
table of instructions (section 5). A search that only proposes, such as the
one that finds a certificate or an equality proof, is not trusted: what it
proposes is checked.

## 1. Core theory

### 1.1 Multiplicities

Every binder in a type carries a multiplicity. A binder is a function
parameter or a constructor field.

| Multiplicity | Written | Name | Meaning |
|---|---|---|---|
| `0` | nothing | erased | Exists only for the checker. Never present at runtime. |
| `1` | `1` | owned | Used exactly once at runtime. |
| `*` | `*` | copyable | Used any number of times, including zero. |

A binder with no mark is erased, and `0` is never written. So the marks in a
signature are exactly what exists when the program runs:
`function (T: Type, items: List(T), 1 vector: Vec(T, items), * index: u64)`
takes two things at runtime. Forgetting a mark errs on the safe side: the
first runtime use of that name is an error. This text still says `0` for the
multiplicity.

The checker counts how many times each name is used in a body and compares the
count with the binder. Counts add across the body and multiply by the position
a use appears in:

```
 +  | 0  1  *          x  | 0  1  *
 0  | 0  1  *          0  | 0  0  0
 1  | 1  *  *          1  | 0  1  *
 *  | *  *  *          *  | 0  *  *
```

A `*` name satisfies any count. An owned name must reach exactly 1. An erased
name must stay at 0. There is one error for everything the older
"consumption rules" used to list (not consumed, consumed twice, branches
disagree): "usage of `name` does not match its binder".

A name that holds a record is counted field by field (section 2.10), so the
error may name a path: "usage of `vector.perm` does not match its binder".

### 1.2 Where marks are written and where they are inferred

Marks are written on signatures: the binders of a `function`, of a function
type, of a tuple type, of a constructor, of an `extern` and of an `axiom`. A
signature is what a caller reads, and most of them have no body to count
uses in.
Everywhere else a body exists and the checker infers the smallest mark that
works:

- **Bindings** (`x = e;`, at top level or in a block) carry no mark. Zero
  runtime uses of `x` gives `0`, exactly one in every branch gives `1`,
  anything else gives `*`. This is safe because every resource is created by
  consuming a token (section 4.2): an unused resource binding leaves that
  token unconsumed, and that is reported. A name that holds a record gets
  the smallest mark that fits every path of it (section 2.10). When the mark
  comes out `*`, the value is needed any number of times, so an owned name
  inside it fails, and that error names the binding that asked for it.
- **Loop state** (section 2.14) carries no mark either. It is counted like a
  binding, and an argument of a call to the loop counts at the mark of the
  state variable that receives it. The checker starts with every state
  variable erased and only raises marks, until each one covers the uses on
  every path. Then it checks that a variable at `1` is used exactly once on
  every path; when an owned value is not, the error names the path, not the
  mark. One case has no use to count: a variable that is only ever passed on.
  It is `1` when leaving it erased would leave its first value unconsumed
  outside the loop, and erased when not. The checker decides it by counting
  the rest of the enclosing block with the variable erased: when an owned
  name that the first value mentions ends at 0 there, the variable is `1`.
  This only comes up in a loop with
  no exit, because when a loop leaves, an owned value has to go somewhere,
  and that is a use.
- **Erased definitions** are inferred. The checker tries a definition's body in
  runtime mode. Three kinds of error there mean "this only works erased": a
  `match` on an erased value outside rule 5 of 1.3, a mention of an erased
  definition or of an axiom that runtime code may not call (section 2.2),
  and a runtime use of a name bound at `0`. When every error found is of
  these kinds, the definition is erased and the errors are dropped. Any
  other error is reported, and so are these three in a definition that may
  not end, which is never erased (section 2.8), and in a function whose
  signature marks a parameter `1` or `*`: a mark counts uses at runtime, so
  that function was written to run. This is what makes the error stand where
  the mistake is. Without it a function that calls a lemma at runtime would
  turn erased without a word, then its caller, and so on up to `main`. An erased definition can
  only be referenced from erased positions; a runtime use is reported at the
  use. Everything that passes in runtime mode also passes in erased mode, so
  the result is deterministic. In a cycle of forward declarations every
  definition starts as runtime. When one turns out erased, the others are
  checked again, since a mention of it is now one of the three errors. A
  definition only goes from runtime to erased, so this ends.
- **Lambdas** and **pattern variables** inherit marks from the expected type
  and from the constructor.

Whether a definition may not end is inferred too (section 2.8). What is
written is the word `unbounded` on the loop that causes it.

### 1.3 Rules

1. **Types only see the erased fragment.** Every occurrence inside a type
   counts 0. An owned value may appear in a type without being consumed; that
   occurrence is its "erased shadow". It is what lets
   `CellPerm(T, ptr, init(value), whole)` mention the `value` that was moved
   into the cell.
2. **Multiplicity lives on binders, not on types.** There is no "linear type"
   and no "copyable type". A type behaves as a resource when its constructors
   are private, because then the only way to hold a value is through a binder
   that some library function returned. A type behaves as plain data when its
   values are bound with `*`. Section 4 says how the library keeps this sound.
3. **Types are erased.** Every binder of type `Type` is `0`. No type
   descriptors at runtime, no `match` on a `Type`. Generic code is compiled by
   monomorphization (section 5). A function may return a `Type`; it is then
   only usable in type positions.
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

## 2. Syntax

### 2.1 Grammar

```
program ::= stmt*

stmt    ::= [pub] name = expr ;                           definition
          | [pub] name : expr = expr ;                    definition with declared type
          | [pub] name : expr ;                           forward declaration
          | [pub] extern name : expr ;                    exists at runtime, implemented outside
          | [pub] axiom name : expr ;                     assumed, never at runtime
          | import module [ ( name, ... ) ] ;             top level only (section 2.9)
          | pattern = expr ;                              irrefutable binding (inside blocks only)
          | pattern = expr else { branch, ... } ;         binding with exits (inside blocks only)
          | expr ;                                        (inside blocks only)

expr    ::= Type
          | type [Self] ( binder, ... ) { ctor ; ... }    inductive type
          | type [Self] { ctor ; ... }                    inductive type, no parameters
          | function [self] ( binder, ... ) -> expr       function type
          | function [self] ( binder, ... ) -> expr [decreases expr] { stmt* }   function
          | function ( field, ... ) { stmt* }             lambda, types from context
          | tuple [self] ( binder, ... )                  tuple type (section 2.13)
          | ( arg , arg, ... )                            tuple value; an implicit field may go by name
          | expr ( arg, ... )                             application
          | expr . name                                   field path, or a name of a module
          | match expr [as name return expr] { branch, ... }
          | { stmt* }                                     block
          | loop name ( state, ... ) [-> expr] ends { stmt* }   loop (section 2.14)
          | expr op expr                                  machine operator (section 2.12)
          | ( expr )                                      grouping
          | name | Ctor | literal
          | _                                             hole (sections 2.3 and 3.1)

op      ::= + | - | / | < | ==

module  ::= name { . name }
binder  ::= [ 1 | * ] name : expr                         no mark: erased
state   ::= name [ : expr ] [ = expr ]
ends    ::= decreases expr | unbounded
path    ::= name . name { . name }
ctor    ::= [pub] Ctor [ ( binder, ... ) ] [ : expr ]
arg     ::= expr | name : expr
branch  ::= pattern => expr
pattern ::= Ctor [ ( field, ... ) ] | ( field , field, ... ) | name | _
          | path                                          rebinds a field; in a binding only (section 2.10)
field   ::= pattern | name : pattern                      the second form binds an implicit field by name
```

Punctuation: `;` ends a statement, including a definition whose body ends in
`}`. `,` separates items of a list (parameters, arguments, constructors'
fields, match branches); a trailing `,` is allowed. The value of a block is its
last statement.

Things that do not exist: `&`, `?`, `return`, `if`, `while`, `for`, `break`,
mutable variables, operator overloading, implicit destructors, implicit
copies, unwinding, type classes with instance search.

**Tokens.** A source file is UTF-8, and outside comments and string literals
it is ASCII. White space only separates tokens.

- A comment runs from `//` to the end of the line. There is no block
  comment.
- A name is a letter or `_`, followed by letters, digits and `_`. Case has no
  meaning to the checker. `_` by itself is the hole.
- The reserved words are `Type`, `type`, `function`, `tuple`, `match`, `as`,
  `return`, `else`, `loop`, `decreases`, `unbounded`, `import`, `pub`,
  `extern` and `axiom`. None of them can be a name. The one exception is the
  argument `decreases: proof` of a call to a loop (section 2.14).
- A number is decimal digits and nothing else: no sign, no separator, no
  other base.
- A string is between `"` and `"` on one line. The escapes are `\n`, `\t`,
  `\\`, `\"`, `\0` and `\xHH` for one byte in hexadecimal.
- The marks `1` and `*` are marks only at the start of a binder.

### 2.2 Definitions

`name = expr;` binds a name. It is not recursive: recursion goes through the
self name of a `type` or `function` expression (section 2.4, 2.5). For mutual
recursion, write a forward declaration `g: T;` and define `g` later in the same
file. A forward declaration with no definition in the file is an error:
otherwise it would be an assumption without the word.

A top-level name is in scope from the statement after its definition to the
end of the file, and with a forward declaration from the statement after the
declaration. Nothing is in scope before it is written. A definition that
follows a forward declaration says `pub` exactly when the declaration does.
`pub`, `extern`, `axiom`, `import` and a forward declaration are for the top
level only; a pattern binding and an expression statement are for blocks
only.

Two words declare a name with a type and no body. In both the type is what
the checker assumes, so both are the trust boundary. They differ in whether
the thing is there when the program runs, which the types cannot tell:
`u64` has eight bytes and `Heap` has none, `flush(world)` is a call and
`open_heap(world)` is nothing, and each pair looks the same.

- `extern name: T;` exists at runtime and is implemented outside the
  language. A type (`u64`, `Ptr`, `Str`) gets its layout from the backend. A
  function is an instruction or a call (section 5).
- `axiom name: T;` exists for the checker only. A type (`Heap`, `World`,
  `CellPerm`, `ArrayPerm`, `Block`) has no size. A function whose runtime
  parameters and result all have no size (section 3.3) may be called in
  runtime code and produces no code: `split`, `join`, `clear_cell`,
  `open_heap`, `nat_inj`. The checker verifies that, so "this is not an
  instruction" is checked and not a comment. In that check every parameter
  of a list is a hypothesis for every other one of the list and for the
  result, whatever its order: a call gives every argument of a list at once,
  so `new` in `pool.lus` may state `flat` after the `content` it speaks of.
  Any other axiom is erased and may only be mentioned in erased positions:
  `nat`, `u64_bound`. An axiom whose signature marks a parameter `1` or `*`
  was written to run, so one that handles a value with a size is an error
  at its declaration (LUS6001, section 8). It is then read as if it
  produced no code: the definitions that call it are checked against its
  declared type and report only their own errors.

A declared type is not an inductive type with no constructors: the checker
knows nothing of its values, and a `match` on one is an error.

The assumed types have to be true together, because the checker believes
them. One shape is always false: a declaration whose result is `Empty`.
Taking a `World` does not save it. In an erased position every count is 0, so
a proof may call it on the erased shadow of a token and hold an `Empty`.
A function that never returns is written as a definition with an `unbounded`
loop (`abort` in `effects.lus`), which the checker never erases
(section 2.8).

Top-level names are unrestricted: any definition may mention them any number
of times.

### 2.3 Application and implicit parameters

A call gives its explicit arguments in declaration order. A parameter is
**implicit** when it is erased and its name occurs in the type of a later
parameter or in the result type. Implicit parameters are omitted at the call
and in patterns; the checker infers them by unification with the other
arguments and the expected type. When inference fails, the argument is passed
by name. Only an implicit parameter is passed by name; an explicit one has its
position. An argument by name may stand anywhere in the list; the library
writes them after the positional ones. Whether a name "occurs" is read off
the text of the signature, so it never depends on what the checker inferred.
The order of the arguments by name does not decide whether a call checks: an
argument that takes its type from where it stands (a constructor name, a
number, a lambda, a tuple) is checked after the others when its type is
still unknown, so `f(item: uninit, T: CellState(T))` and
`f(T: CellState(T), item: uninit)` are the same call:

```
length(items)                        // T inferred from items
nth(items, index, in_bounds)         // in_bounds is not mentioned later: positional
vec.get(vector, index, copy, in_bounds: proof)   // in_bounds appears in the result: named
vec.new(heap, 16, T: u64)            // nothing to infer T from
cast(perm, eq, Family: function (cells) { ArrayPerm(T, base, cells, whole); })
```

A lambda lists the explicit parameters too, and binds an implicit one by
name when it needs it: `function (smaller, y: pair) { ... }`.

Two lambdas are the same function when their binders are the same, mark for
mark, type for type, implicit for implicit, and their bodies are the same
under the same variables. A binder carries its mark (1.1), so `function (1 x:
Nat) { x }` and `function (* x: Nat) { x }` are two functions. A lambda and a
value that is not one are compared applied to the same fresh variables.

Type formers, meaning `type` expressions and functions whose result is `Type`,
have no implicit parameters: `List(u64)`, `Eq(Nat, a, b)`, `Lt(a, b)`.

Constructors follow the same rule. Their `type`'s parameters are never
written; they come from the expected type: `nil`, never `nil(u64)`. The name
comes from there as well. `none` is looked up among the constructors of the
type that is expected, and in a pattern among those of the type that is
matched, so two types may share a constructor name and a constructor needs
no import and no qualified form. The expected type is asked first: where a
`Fraction` is expected, `half(part)` is the constructor of `memory.lus`, even
with `half` of the prelude in scope. It is the rule of patterns
(section 2.6), and the definition stays reachable as `prelude.half`. With no
expected type to look in, the error is "ambiguous constructor", and the
binding declares its type. A
constructor with no explicit fields is written bare (`refl`, `zero`); a
function with no explicit parameters is called with empty parentheses
(`le_zero()`).

Unification is higher-order pattern unification: an unknown applied to
distinct bound variables is solved, and any other equation waits until the
rest fixes it. Named arguments are checked before positional ones, so in the
`cast` above `Family` is known when the type of `perm` is compared with
`Family(from)`. Erased unknowns get one more step: two applications of the
same defined function that do not reduce are unified argument by argument, so
`append(left, right)` against `append(contents(taken), rest)` gives both
lists. That step may choose one solution among several. In an erased position
that is harmless: the solution is checked like any term and nothing of it
runs. A runtime unknown never takes that step, and an equation that mentions
one does not either. A runtime unknown is also solved only by what holds
where it stands: an equation made inside a `match` branch that the unknown
was made outside of rests on what the branch taught, and waits.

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

`_` in place of an expression is a hole: the checker finds the value. It
tries unification first. In a runtime position that is all it tries, because
there the value matters and it has to be the only one that fits. In an erased
position any proof will do, so a hole that unification leaves open is decided
by the checker when its type allows: arithmetic (section 3.1), an equality
(3.2), or `NoSize` (3.3). A hole whose type is a function into one of those
is decided under its parameters, which become atoms:
`function (shares) { _; }` may be written `_`. A hole that nothing fills is
the error "cannot infer", and the program writes the term.

### 2.4 Inductive types

`type Self(params) { ctors }` is an expression whose value is a type (or a
function returning a type when it has parameters). `Self` is optional and is
how constructors and fields refer to the type being defined. A constructor
declares its fields and, optionally, its exact result type. When the result
type is omitted it is the type applied to its own parameters.

```
Nat = type Nat {
    zero;
    succ(* pred: Nat);
};

Eq = type Eq(T: Type, left: T, right: T) {
    refl: Eq(T, left, left);
};

Le = type Le(m: Nat, n: Nat) {
    le_refl: Le(m, m);
    le_step(k: Nat, rest: Le(m, k)): Le(m, succ(k));
};
```

The checker classifies each parameter as a *parameter* (the same variable in
every constructor's result) or an *index* (varies). Constructor fields may
introduce erased variables for indices, like `k` above.

The parameters are a prefix: once one is an index, the ones after it are
too. The classification is read off the text of the results, like the
implicit parameters of 2.3, so it never depends on what the checker
inferred. Inside the constructors only the parameters are names. The name of
an index stands for nothing there: a constructor binds its own field for
it, as `le_step` binds `k`. So a constructor of a type that has an index
writes its result type. With it omitted there would be nothing to put at
the index.

A type with one constructor is a record; a type with several is a variant; a
type with none (`Empty`) has no values. There is no other construct.

`Self` may appear in a field only in a strictly positive position: as the
type of the field, or as the result of a function type, never as a parameter
of one. `Acc` in the prelude is the one library type with a field of the
second kind. The check is made after type formers are unfolded, so
`Not(Self)` is caught. The same goes for every type of a cycle of forward
declarations.

`Self` inside an argument of another type former follows that former. For a
`type`, the checker reads from its body whether the parameter is only used
in strictly positive positions, so `List(Self)` is accepted. A declared
former (`extern` or `axiom`) has no body. It is taken to be strictly positive
in its parameters of type `Type`, and that is part of what the declaration
assumes: `Ptr(Self)` and `CellPerm(Self, ...)` are accepted, which is what a
linked structure needs. `Self` inside any other argument is rejected, so
`Share(region, function (shares) { Self; })` is: a pool that could hold its
own last share would strand its content.

A field's multiplicity is its mark. Taking a value apart with multiplicity `m`
brings each field into scope with `m x mult(field)`. So a `*` field of an owned
value is copyable, and every field of a `*` value is copyable. A `0` field
only appears in types.

Constructor names belong to their type (section 2.3), so two types may use
the same one.

### 2.5 Functions

`function self(binders) -> T { body }` is a function with a declared type.
`self` is optional and is the only way to recurse. `function (patterns) { body }`
is a lambda whose parameter types and marks come from the expected type. A
lambda parameter is a name or an irrefutable pattern (section 2.7):
`function ((heap, log), item) { ... }`.
`function (binders) -> T` with no body is a function type.
`function self(binders) -> T decreases m { body }` recurses on a measure
(section 2.8).
A `{` after the result type, or after the measure, starts the body of the
nearest `function`. In `function (x: A) -> function (y: B) -> C { ... }` the
body is the inner function's, and the outer one is a type. To give the outer
one a body, the result type goes in parentheses.

Named definitions are the same expression bound to a name:

```
add = function add(* a: Nat, * b: Nat) -> Nat {
    match a {
        zero => b,
        succ(a1) => succ(add(a1, b)),
    };
};

Lt = function (m: Nat, n: Nat) -> Type {
    Le(succ(m), n);
};
```

A function whose result is `Type` is a type former: it is unfolded when types
are compared, has no implicit parameters, and is only usable in type positions.

**Capture.** In an erased position a lambda captures anything; nothing there
runs. In a runtime position capture follows the usage count and needs no rule
of its own. A lambda that captures an owned variable counts as one use of it,
so the lambda is itself a value to be used once; passing it where a `*` is
expected scales the count and fails. What a lambda may capture is therefore
decided by the binder that receives it:

| The lambda is bound by | It may capture | Rust calls it |
|---|---|---|
| `* f: function (...) -> T` | `*` and `0` variables | `Fn` |
| `1 f: function (...) -> T` | anything, owned variables included | `FnOnce` |

There is no third kind for a lambda with mutable state (`FnMut`). Mutation is
rebinding everywhere in the language, so the state of such a lambda goes in as
an argument and comes out in the result:
`heap = fold(items, heap, function (heap, item) { log(heap, prefix, item); });`.
Here `heap` is threaded and `prefix` is captured. A rebind inside a lambda does
not reach the enclosing scope, exactly as in a `match` branch.

Lambdas stay in runtime code because most of what a body uses in this language
is erased context: indices, invariants, the facts a hole reads. A named
function has to restate each of them in its signature. A lambda captures them,
and a `0` capture costs nothing.

**Exactly once.** On a lambda, `1` means exactly once, not at most once. There
are no implicit destructors, so an owned lambda that is never called would
strand what it captured. Whoever receives `1 f` calls it, passes it to another
`1` binder, or stores it in an owned field, which then carries the obligation.
It cannot be discarded, and it cannot be taken apart to get the captures back.
For the caller this is a guarantee that Rust's `FnOnce` does not give: the body
ran. Section 4.5 says what this means for library signatures.

### 2.6 `match`

`match` is the dependent eliminator. In each branch the indices of the
scrutinee's type are unified with the constructor's result type, and the
equalities that produces are applied to the whole context (Agda style, with
the K rule). A branch whose constructor cannot unify is omitted, and a `match`
with no branches is allowed when no constructor fits (`match absurd { }`).

Unifying the indices goes equation by equation, left to right, with five
rules. A variable against a term that does not mention it is solved, on
either side. Two applications of one constructor give an equation for each
pair of fields. Two different constructors do not unify. A variable against
a term that has it under a constructor does not unify. An equation between
two terms that are already equal is dropped, which is the K rule. A closed
`Nat` counts as `zero` or `succ`. An equation that no rule fits, such as
`add(a, b)` against `succ(n)`, leaves the question open, and the answer is
then neither yes nor no: it is the error "cannot decide whether a
constructor fits", with the equation. A wrong yes would ask for a branch
that cannot be written, and a wrong no would drop a case that can happen.
The same procedure answers rule 5 of 1.3 and the question of 3.3.

Taking a value apart consumes it. Field multiplicities follow 2.4. A name
or a path is taken apart at its own mark. Any other scrutinee is first a
binding with no name, and its mark is inferred as in 1.2. A catch-all branch
does not take the value apart: its name is the scrutinee itself, and a use of
it is a use of the scrutinee. Usage
counts are computed per branch and every branch must agree. A `match` with no
branches agrees with any usage. Control never gets past it, so an owned
value still in scope is not lost there: either the scrutinee never returns
(`match abort(world, 1) { }`) or the hypotheses are contradictory and this
code does not run. A branch that ends in such a `match` is a path like any
other up to that point: what it reads adds to what its path read before it,
and counts in the mark that 1.2 infers. Only what it leaves unused is
excused, and only there. A `match` whose every branch ends that way never
returns itself, and excuses what all of them leave unused.

When the scrutinee is a binding with no mark yet, the fields its patterns
bind are paths of it (section 2.10), and their uses are what infers its
mark: a field used more than once, or left unused, in a branch makes the
binding `*`, and a field used exactly once in every branch leaves it at
`1`. The field is then bound at its own mark times the mark inferred.

Patterns list the explicit fields of a constructor in order; implicit fields
are omitted and may be bound by name (`le_step(rest, k: k)`). Patterns may
nest (`some((value, proof))`): the core sees one level and the
surface expands nesting into chained matches. A constructor still has one
branch. The nested pattern becomes a `match` of its own inside that branch,
so it covers its type alone: `succ(succ(k))` beside `zero` leaves `succ(zero)`
with no branch, and the program writes the inner `match`. `_` ignores a
field, which is allowed only when that field is `0` or `*`.

A bare name in a pattern is a constructor when the type being matched has a
constructor of that name, and a variable otherwise. A variable or `_` as a
whole branch is a catch-all: it takes the scrutinee as it is, refines no
index, and `_` needs the scrutinee to be `0` or `*`. A branch that can never
be taken is an error. That is what makes a misspelled constructor harmless.
With fields, `soem(x)` is not a constructor and is an error. Without them,
`nill` is a catch-all: if a branch follows, that branch is unreachable, which
is the error, and if it is last it covers exactly what `nil` would have, with
no index refined, so a proof that needed the refinement fails there.

The result type (the "motive") is inferred from the expected type. When the
expected type depends on the scrutinee in a way unification cannot recover,
write `match e as x return T { ... }` where `T` may mention `x`. There is no
form that binds the indices by name, as `in` does in Coq. Indices are unified,
and where unification is stuck the match moves into a helper function that
takes the index as a parameter.

### 2.7 Blocks

`{ x = e; rest; }` binds `x` for the rest of the block. The binding is
transparent: the checker may unfold it. It is not recursive. Repeating a name
is a rebind, which is how an owned value is "mutated":
`world = puts(world, text);`. Evaluation order is textual order. This is the
only sequencing construct. Its value is its last statement.

A statement may bind a pattern instead of a name. Both forms are sugar for
`match`, so indices refine and usage is counted exactly as in 2.6.

- **Irrefutable binding.** `pattern = e; rest` is `match e { pattern => { rest } }`.
  It is accepted when exactly one constructor can unify with the type of `e`:
  `(world, heap) = open_heap(world);`, `refl = proof;`. A bare
  name on the left is a constructor when the type of `e` has one of that
  name, as in any pattern.
- **Binding with exits.** `pattern = e else { branch, ... }; rest` is
  `match e { pattern => { rest }, branch, ... }`. The branches after `else`
  cover the other constructors, and each one is a value of the enclosing
  block: `yes(has_room) = len < cap else { no(_) => grow(heap, vector) };`.

A binding pattern may have a path where it has a name, and that position
rebinds the field (section 2.10):
`(found, same, content.value_perm) = read(ptr, content.value_perm, copy);`.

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
piece too: with `acc(below) = fuel;`, the value `below(less)` is a piece of
`fuel`.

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
core. `Acc(n)` says that every chain `n > m1 > m2 > ...` is finite. It has one
constructor, whose field gives an `Acc(m)` for every `m` below `n`, and
`wf_nat` proves `Acc(n)` for every `Nat`. A function that takes
`fuel: Acc(m)` and calls itself with `below(less)` recurses structurally on
`fuel`. `Acc` has one constructor and only `0` fields, so rule 5 of 1.3 lets
runtime code take it apart, and nothing of it is left at runtime. The
`decreases` clause of a `loop` (section 2.14) or of a `function` is sugar for
exactly this.

`Acc(T, less, x)` is over any type and any order, and `wf_nat` is the case of
`Nat` with `Lt`. `decreases (a, b)` has two measures, the first counting
more: a call owes `Lex`, which is "`a` goes down, or `a` stays and `b` goes
down", and a hole decides it as that. `wf_lex` in the prelude proves that
pairs are accessible when both parts are. More measures nest:
`decreases (a, (b, c))`.

On a `function` the clause reads the same as on a loop:
`function walk(...) -> T decreases m { body }`. The function that the name
stands for takes the declared parameters. Inside, it is the function with
`fuel`, every self call owes the decrease, and the outside call starts it
with `wf_nat()` or `wf_lex(...)`. `unbounded` is for loops only.

Such a function is total, so total code may call it, but the checker cannot
unfold it past the point where it takes an unknown `fuel` apart. Its type is
its specification.

A `function` that calls itself, directly or through a forward declaration,
must do so structurally, on an argument or on the `fuel` of a `decreases`.
Every occurrence of the self name, or of a forward declared name inside its
own cycle, has to be such a call: the name is not a
value there, so it cannot be passed to another function that would call it
back. Anything else is an error, and the message says to write a `loop`. A
`loop` says how it ends: `decreases` with a measure, or `unbounded`
(section 2.14). With neither it is an error, so a missing proof of
termination is never silent.

A definition **may not end** when it has an `unbounded` loop in it or
mentions a definition that may not end. A mention is enough, a call is not
needed: `apply(spin)` hands `spin` to someone who calls it. The checker works
this out; nothing is written on the definition. Such a definition runs, and
runtime code calls it freely. It is opaque to the checker: never unfolded,
not allowed in types, never erased, so it cannot stand for a proof. Without
that rule `function bad() -> Empty` with a loop that never leaves would prove
anything, since proofs are erased and never run. The error for such a use
names the `unbounded` loop it comes from.

The same holds for an expression. An `unbounded` loop, or a mention of a
definition that may not end, is an error in an erased position. A binding of
one is never inferred `0`, even with no runtime use of its name: it runs
where it is written. So `absurd: Empty = loop spin() unbounded { spin(); };`
does not give a proof to the lines after it. It runs, and they are never
reached. Since the value runs, its name is at least `1`, and an owned result
has to be used like any other: `match absurd { };`.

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

```
import memory;                     // memory.alloc_array, memory.ArrayPerm
import vec (Vec, new, get, free);  // these names bare; the rest as vec.name
import std.vec;                    // folder std, file vec.lus; the name bound is vec
```

- The module is the file name without its extension, looked up from the
  roots the compiler was given. A `.` separates folders.
- `module.name` reaches a `pub` name, with the `.` of a field path. A module
  is not a value: it cannot be passed or stored. A binding may not take the
  name of an imported module, so `a.b` is never in doubt: `a` is a module
  when an `import` at the top says so.
- A list after the module brings those names in bare. There is no form that
  brings in everything: with one, a library that adds a `pub` name breaks the
  files that import it, and a reader cannot tell where a name comes from.
- A constructor needs no import (section 2.3). Its type's module has to
  export it.
- `prelude.lus` and `machine.lus` are always in scope: their `pub` names
  bare, and `prelude` and `machine` as module names. They are part of the
  language already: the checker knows `Nat`, `Eq` and `Acc` by name, and the
  operators are sugar for `machine.lus`.
- Imports come before the first definition of a file, and a module is
  imported by one `import` only. The roots are tried in the order they were
  given, and the first one that has the file wins.
- At the head of a path, `a.b`, a module name is found before a name of the
  prelude: `import add;` and then `add.x` is the module, while a bare `add` is
  still the function.
- Imports do not form a cycle, and there is no re-export. A forward
  declaration is local to a file, so recursion never crosses one.

### 2.10 Records: field paths

For a type with one constructor, and for a tuple, `v.field` names one field
of `v`. A path may go deeper: `v.inner.field`. It needs the constructor to be
visible (section 2.9), so outside its module a resource still leaves only
through an exported function.

**A record is its fields.** Usage is counted per path:

- `v.field` is a use of that path and of no other. A `*` or `0` field is read
  any number of times. An owned field is moved out, once.
- `v` by itself is one use of every field of `v`.
- Every owned path must reach exactly 1, and the branches of a `match` must
  agree path by path.

```
perm = cast(vector.perm, ...);        // moves one field out
(filled, spare) = split(perm, _, split_at: vector.len);
...
vector.perm = cast(perm, ...);        // puts it back
(found, same, vector);                // the whole Vec again
```

**Rebind.** `v.field = e;` rebinds that path, and only that path. Like every
rebind it may change the type. A use of `v` as a whole is the constructor
applied to the fields as they are now, checked in one go, so fields that
depend on each other may be replaced one after the other and the error, if
any, is at the whole use. A field that was moved out and not put back makes
the whole use an error that names the path.

What this adds to the core is projection: `v.field` is the field of a tuple
or of a constructor application, and is stuck on anything else. A type needs
it, since `Lt(nat(vector.len), nat(vector.cap))` has no block to bind the
fields in. There is no rule that makes `v` equal to its constructor applied
to its projections. A pattern binding, `ctor(f1, ..., fn) = v;` or
`(first, second) = pair;`, is what teaches the checker that, and from there
on `v.f1` is `f1`. A path is for a type with one constructor that refines no
index; any other value is taken apart with a binding. A lambda that
mentions `v.len` captures that field and not `v`. At runtime a path is a
register or a move.

**A record in memory is its fields in memory.** `Ptr(T)` is the address of a
`T`. When `T` is a record and `ptr: Ptr(T)`, `ptr.field` is the address of
that field, a `Ptr` of the field's type: `&p->field` in C, one addition that
folds into the load. With `perm: CellPerm(T, ptr, init(ctor(v1, ..., vn)), part)`,
`perm.field` is the permission over that one field,
`CellPerm(Tf, ptr.field, init(vf), part)`, and with `uninit` every field is
`uninit`. Usage is counted per path exactly as above:

```
// perm : CellPerm(Node, head, init(node(first, next)), whole)
(item, same, perm.item) = read(head.item, perm.item, copy_u64);    // one load at an offset
perm.item = write(head.item, clear_cell(perm.item, copy_u64), 7);  // one store
// perm as a whole is now CellPerm(Node, head, init(node(7, next)), whole)
```

`perm` as a whole exists when every field is `init`, and it is then
`init` of the constructor applied to what the fields hold now, or when every
field is `uninit`. Reading one field needs `Copy` of that field only, so a
`len` can be read out of a `Vec` that sits in a cell. Writing one field is
for fields nothing else depends on: after a new `len`, the old `len_ok` no
longer fits and the whole does not check, so such a record is taken out,
changed and put back. Erased fields and fields with no size occupy no cell.
They are part of the stored value and have no path in memory. A field whose
type mentions an earlier field has no path either: an address alone does not
say what the earlier fields hold, so the type of that field cannot be written
from the pointer. A variant has a tag and is read whole.

A path on a permission needs the state in one of those two forms. When it is
`init(stored)` with `stored` a variable, the program takes `stored` apart
first, in an erased binding: `node(item, next) = stored;`. That is no
instruction, and from there on the type of `perm` names the fields. There is
no rule that makes a record equal to the constructor applied to its own
fields, so the core needs none. An `ArrayPerm` has no paths: its cells are
reached with `at`.

This is the one fact about memory that the checker knows, and `Ptr` and
`CellPerm` are the two names it knows it for. It cannot be a library: a
library would state, for each record, where each field is, in an axiom
written by hand, and a wrong offset there is a memory bug inside the trusted
base. Here a new record adds no axiom. The layout it relies on is the one of
section 5: the runtime fields in the order they are declared.

### 2.11 Literals

Decimal literals are typed by the expected type: `Nat` or `u64`. A `u64`
literal of `2^64` or more is an error. String literals have type `Str`. A
literal has no free variables, so it is usable at `*`.

`Nat` is declared in the prelude with `zero` and `succ`, and the checker keeps
closed `Nat` values in binary. `3` and `succ(succ(succ(zero)))` are the same
value, `match` sees `zero` and `succ`, and `pow2_64` is the literal
`18446744073709551616` instead of an extern. On closed values `add`, `sub`
and `half` compute in binary as well, so `sub(pow2_64, 1)` is one step and
not `2^64` of them.

The names the checker treats specially (`Nat`, `add`, `sub`, `half`, `nat`,
`Eq`, `Le`, `Lt`, `Not`, `List`, `length`, `Acc`, `wf_nat`) are the
definitions of `prelude.lus` and `machine.lus` themselves. A local
definition with one of those names is just another function, and an atom.

The checker knows two facts about `nat` from `machine.lus`. On a `u64` literal
it reduces to the same literal as a `Nat`, so `nat(1)` and `succ(zero)` are
definitionally equal. And decided arithmetic (section 3.1) assumes
`u64_bound` for every `nat(x)` it meets.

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
(`add_u64_checked`) and handles the `Option`.

An operator expression is hoisted, left to right, into bindings in front of
the statement or branch body it appears in. `mid = lower + (upper - lower) / 2;`
is

```
(t1, e1) = sub_u64(upper, lower, _);
(t2, e2) = half_u64(t1);
(mid, e3) = add_u64(lower, t2, _);
```

with fresh names. The equations `e1`, `e2`, `e3` cannot be named by the
program, but they are in scope as hypotheses for every later hole. Code
that needs an equation by name, for a `cast` for instance, calls the extern
directly.

An operator in a type is an error: there is no statement to hoist it in
front of. Types speak of machine numbers through `nat` and the `Nat`
functions.

### 2.13 Tuples

A tuple type is a list of binders. It is how a function returns several
values, and each field carries its own mark:

```
extern take_cell: function (T: Type, * ptr: Ptr(T), stored: T, 1 perm: CellPerm(T, ptr, init(stored), whole))
    -> tuple out (1 got: T, same: Eq(T, out.got, stored), 1 perm: CellPerm(T, ptr, uninit, whole));

extern succ_u64: function (* x: u64, no_overflow: Lt(succ(nat(x)), pow2_64))
    -> tuple out (* y: u64, eq: Eq(Nat, nat(out.y), succ(nat(x))));

(found, same, perm) = take_cell(ptr, perm);
```

- **Self name.** `tuple self (...)` names the tuple being described, in the
  style of `function self` and `type Self`. A field is mentioned only through
  it: `out.got`. Field names are never in scope bare. This matters because
  rebinding makes results reuse the names of parameters: in a function that
  takes `1 perm` and returns a field `perm`, a bare `perm` inside the result
  type means the parameter and nothing else. The name is omitted when no
  field mentions another: `tuple (1 world: World, 1 heap: Heap)`.
- **Order.** `self.field` reaches only fields declared earlier, so a tuple
  type is an ordinary dependent telescope. Inside a type everything counts 0,
  so an owned field may be mentioned without being consumed (rule 1 of 1.3).
- **Values and patterns** are positional: `(found, same, perm)`. A `0` field
  that a later field mentions through the self name is implicit, as for
  constructors: omitted, inferred, and bound by name when needed,
  `(opened, content, others: others)`. A tuple value takes its marks from the
  expected type, so it appears where one exists (a result, an argument, a
  binding with a declared type). There is no tuple of one; `(e)` is grouping.
- **Equality is structural**: same marks and types in the same order, up to
  renaming of fields and of the self name. Field names still serve for
  paths, `result.ptr`, with the rules of 2.10 for each mark.
- **Not a resource.** Anyone can build a tuple. A resource stays a `type`
  with a private constructor (section 4.1); a tuple only carries resources.
- **Layout.** The runtime fields in order. `0` fields are gone, so
  `tuple out (* y: u64, eq: ...)` is one register.

Constructor fields keep the older convention: a later field names an earlier
one bare, `vec(* base: Ptr(T), ..., 1 perm: ArrayPerm(T, base, ...))`. A `type`
declaration has no parameters of the same name nearby to confuse them with.

### 2.14 `loop`

```
loop search(vector, lower: u64 = 0, upper = count, upper_ok: Le(nat(upper), length(items)) = _)
    decreases sub(nat(upper), nat(lower))
{
    yes(nonempty) = lower < upper else {
        no(_) => (none, vector),
    };
    mid = lower + (upper - lower) / 2;
    ...
    match key < found {
        yes(_) => search(vector, lower, mid, _),
        no(_) => search(vector, mid + 1, upper, upper_ok),
    };
};
```

A `loop` is a function with a self name, called where it is written. Its
parameters are the state, and calling the name is the back edge.

- **State.** `name: T = e` declares a state variable, its type and its first
  value. It reads like a binding and follows the rules of one: it carries no
  mark (section 1.2). A type may mention the state variables before it, so
  the list is a telescope, and the types together are the loop invariant.
- **What may be left out.** Without `: T` the type is the type of `e` as it
  stands. Without `= e` the first value is the variable of the same name:
  `vector` is `vector = vector`. Write the type when it mentions another
  state variable (`upper_ok` speaks of `upper`, not of `count`) and when `e`
  is a literal. A type that was left out and turns out too narrow is never
  unsound: the first call that does not fit is a type error.
- **Continue and exit.** A call to the name gives a new value to every state
  variable, in order, and jumps to the top. Any other value in tail position
  leaves the loop and is the value of the loop. The type of that value comes
  from the expected type, as for `match`, or from `-> T`. There is no `break`
  and no `continue`: a binding with exits (section 2.7) leaves early, and
  `a && b` of C, where `b` needs the proof of `a`, is two of them in a row.
  Several values leave as a tuple. The example after this list has both
  ways out.
  A loop with no exit has the type that is expected or that `-> T` gives,
  whatever it is, since no value ever has to fit it: `abort` in
  `effects.lus` is such a loop at `Empty`. With neither, the error is
  "cannot infer".
- **Tail position.** The name may be called in tail position only, and
  anywhere else it is an error. It is not a value: it cannot be passed or
  stored. The tail positions of a block are its last
  statement, the branches after `else` of any binding with exits in it, and,
  when the last statement is a `match` or a block, the tail positions of each
  branch body or of that block. An argument is never in tail position, and
  neither is the body of a lambda. An operator inside the call is hoisted in
  front of it (section 2.12) and does not move it. No destructor runs after a
  call, so a call in tail position is always a real tail call.
- **Capture.** The body runs many times, so it captures like a lambda bound
  with `*` (section 2.5): `*` and `0` variables of the enclosing scope. What
  does not change is captured (`items`, `key`). What is owned is state.
- **Scope.** A rebind inside the body does not reach the enclosing block, as
  in a `match` branch. What the loop changed comes out in its value:
  `(found, vector) = loop search(...) { ... };`.
- **How it ends.** Every loop says it, in one of three ways. A loop that says
  nothing is an error.
- **`decreases m`** gives the measure, an erased `Nat` written with the state
  variables. Every call to the name owes `Lt(m after, m now)`. The checker
  fills it as a hole (section 3.1), and when the measure does not go down the
  error is the counterexample: with `search(vector, mid, upper, upper_ok)`
  above it is `lower = 0, upper = 1`. A proof outside that fragment is passed
  by name: `walk(next, tail, decreases: shorter(tail))`. The measure does not
  have to be a machine number: a walk over a linked structure decreases
  `length(rest)`, the erased list of what is left. The measure on entry is
  also a bound on the number of turns.
- **`decreases _`** asks the checker for the measure. It tries a fixed list,
  in this order, and takes the first one that goes down at every call:
  `sub(nat(b), nat(a))` for each test `a < b` in the body with a side that
  leaves; `nat(x)` for each `u64` state variable; `x` for each `Nat` one;
  `length(x)` for each `List` one. The list is finite and each check is
  decided, so this is a hole like any other: filled, or the error "cannot
  infer the measure", and then the program writes it. The measure is erased,
  so which one was found changes nothing that runs. Write it when the bound
  on the turns should be read in the source.
- **`unbounded`** has no measure and owes nothing. It is for a loop with no
  proof that it ends: a server, or a loop that waits for a command to stop.
  It may still leave. It makes the definition around it one that may not end
  (section 2.8).

```
(found, vector) = loop find(vector, index: u64 = 0) decreases _ {
    yes(in_range) = index < count else {
        no(_) => (none, vector),                  // leaves: not found
    };
    (item, _, vector) = vec.get(vector, index, copy_u64, in_bounds: _);
    match item == key {
        yes(_) => (some(index), vector),          // leaves: found
        no(_) => find(vector, index + 1),         // goes around
    };
};

loop serve(world, heap) unbounded {
    world = puts(world, "tick");
    serve(world, heap);                           // heap is only passed on: it is `1`
};
```

`loop` adds nothing to the core. With `m1 ... mn` the inferred marks,

```
loop name(x1: T1 = e1, ..., xn: Tn = en) -> R decreases m { body }
```

is the function

```
function name(m1 x1: T1, ..., mn xn: Tn, fuel: Acc(Nat, Lt, m)) -> R {
    acc(below) = fuel;
    body
}
```

applied to `(e1, ..., en, wf_nat())`, where every call `name(a1, ..., an)` in
`body` is `name(a1, ..., an, below(_))`. `Acc` and `wf_nat` are in the prelude
(section 2.8). With `decreases (a, b)` the fuel is over pairs under `Lex` and
starts as `wf_lex(wf_nat, wf_nat)`. A `function` with a `decreases` clause
is the same translation. An `unbounded` loop is the same without `fuel`, and
it is the one recursion the core takes on trust not to be structural.

## 3. Proofs

A proposition is an inductive type. A proof is a value of it, in an erased
position. Proofs come from five places:

- library lemmas: total definitions, checked like any other code. The prelude
  proves every lemma it states;
- a runtime decision: a function returning `Dec(P)`, whose `yes` branch brings
  an erased proof of `P` into scope and whose `no` branch brings an erased
  refutation. At runtime `Dec` is one tag;
- indices of an indexed type: `match` on the value refines the context;
- an `axiom` whose type is a proposition: an assumption about the machine,
  such as `u64_bound`. These are the only unproved statements in a program;
- a hole `_`, for what the checker decides: linear arithmetic (section 3.1),
  equalities (3.2) and `NoSize` (3.3). A hole whose type is a function type
  to one of those is decided the same way, under the parameters, which are
  hypotheses like the rest of the scope: `flat: function (shares: Nat) ->
  NoSize(R(shares))` in `pool.lus` takes `_`.

Carrying a proof next to a value is a tuple with a `0` field:
`tuple out (* got: T, same: Eq(T, out.got, stored))`. It erases to just the
value.

Transport is `cast`: `match eq { refl => value }` on an erased `Eq`, allowed by
rule 5 of 1.3, compiling to `value`.

### 3.1 Decided arithmetic

A hole `_` in an erased position (section 2.3) whose expected type is
`Eq(Nat, a, b)`, `Le(a, b)`, `Lt(a, b)` or `Not` of one of these is decided
by the checker instead of being read as a proof:
`mid_ok: Lt(nat(mid), length(items)) = _;`. A `Lex` over these (section 2.8)
is decided as its two cases.

- **Terms.** `Nat` literals, `zero`, `succ`, `add`, `sub` (truncated) and
  `half` are interpreted. Any other term of type `Nat` is an atom:
  `nat(len)`, `length(items)`.
- **Hypotheses.** Every erased variable in scope whose type has one of the
  goal forms, including the erased fields of a record in scope
  (section 2.10) and the equations that operators leave behind
  (section 2.12). A variable bound with `_` in a pattern is not in scope. An
  `Eq` between terms that are not `Nat` identifies atoms: with
  `Eq(u64, a, b)` in scope, `nat(a)` and `nat(b)` are one atom. A
  `Not(Eq(u64, a, b))`, which is what the `no` branch of `==` gives, says
  that `nat(a)` and `nat(b)` differ. `nat_inj` in `machine.lus` is the
  assumption behind that reading.
- **Built in.** `Lt(nat(x), pow2_64)` for every atom `nat(x)`.
- **When.** The goal is decided last, after unification has fixed the
  expected type, so a hole can stand for a field or an argument whose type
  depends on its neighbours.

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
costs one unknown `h` with `2h <= n <= 2h + 1`, and no case.

Atoms are opaque, so a counterexample may give `length(items)` and
`length(cons(item, items))` numbers that no list has. The goal is then true
and outside the fragment: the missing fact is a lemma, and once it is in
scope as a hypothesis the hole closes.

The procedure does not build a term of `Le` and `Eq`: closed `Nat` values are
binary and a unary derivation about `2^64` cannot be written down. It builds
a **certificate**, and a separate small checker verifies it. A certificate
is a tree of four steps over the hypotheses and the negated goal, read as
inequalities between unknown numbers. Add inequalities, each multiplied by a
number that is not negative. Divide an inequality by a common factor of its
coefficients and round the constant. Split on `t <= c` or `t >= c + 1` for a
term `t`, with one subtree for each side. End a branch at `0 <= -1`. Two
readings feed those steps: a truncated `sub(a, b)` is an unknown `d` with
two guarded facts, `d = a - b` when `a >= b` and `d = 0` when `a < b`, and a
step uses one once its guard is an inequality in hand; `Not(Eq(Nat, a, b))`
is `a != b`, and a branch may end where `a <= b` and `a >= b` are both in
hand. Checking a certificate is multiplying and adding big integers, a page
of code, and that page is the trusted part. The search that finds it is not
trusted.

In the core the filled hole is a `decided` term: the goal, the hypotheses it
used and the certificate. The certificate speaks of the atoms as unknown
numbers, so it stays valid whatever the atoms turn out to be later. Two
`decided` terms with the same goal are the same term, whatever they used:
`nth(items, index, _)` written twice is one value. It produces no code, like
every other proof.

There is still no SMT solver.

### 3.2 Decided equality

A hole whose expected type is `Eq(T, a, b)`, for any `T`, is decided by
congruence closure over the `Eq` hypotheses in scope. The hypotheses are the
ones of 3.1: erased variables, erased fields of records in scope, equations
left by operators.

- Both sides and every hypothesis are first brought to normal form by
  computation. The closure itself does not compute.
- `a` and `b` are equal when the hypotheses say so up to symmetry,
  transitivity and congruence: equal functions applied to equal arguments.
- Two `Nat` arguments in the same position count as equal when 3.1 decides
  `Eq(Nat, x, y)`. It is asked, it never asks back.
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
`grown = length_append_one(items: items, item: item);`. The program says
which facts matter and the checker chains them. No rule about `List` is
built in, so there is no set of rewrite rules to choose or to keep
confluent.

### 3.3 No size

`NoSize(T)` in the prelude says that a `T` occupies nothing at runtime. A
hole of that type is decided by looking at `T`:

- a type declared with `axiom` has no size, and a type declared with
  `extern` has one;
- a tuple type has no size when every runtime field has none;
- a `type` has no size when every runtime field of every constructor has
  none, `Self` counting as having none, and no two constructors have result
  types that unify. `Self` is the former at the same parameters of type
  `Type` or of a family type, whatever its value parameters and indices,
  since a size cannot depend on an erased value: `List(T)` inside `cons`,
  `Chain(next, tail)` inside `chain_node`. `Box(u64)` inside
  `Box(Box(u64))` is not `Self` and is read by the rules. `Eq`, `Acc`, `Unit`, `Empty`, `Cells` in `rc.lus` and
  `Chain` in `chain.lus` have no size. `Dec` has one: `yes` and `no` have the
  same result type, so it takes a tag to tell them apart;
- a function type has a size;
- a hypothesis `NoSize(T)` in scope counts. So does a hypothesis
  `function (x: A, ..) -> NoSize(S)`, for every type its parameters make
  from `S`: `flat: function (shares: Nat) -> NoSize(R(shares))` in
  `pool.lus` covers `R(succ(zero))`. Which `shares` it is comes from
  matching `R(shares)` against the type, first order, with the parameters
  of the hypothesis as the only unknowns: a name of the program is never
  solved by it. A parameter the matching does not bind leaves the
  hypothesis out: it may be one that nothing can supply. This is how a
  generic axiom such as `new` states what it needs of its content.

Whether two result types unify is asked as in 2.6, with the fields of both
constructors as variables. An equation left open counts as "may unify", so
the type has a size and the error shows the equation. The types of a cycle
of forward declarations are taken to have no size while the cycle is looked
at, as `Self` is, and the answer stands when every one of them passes.

This is the judgment behind rule 5 of 1.3, behind the check on `axiom`
(section 2.2), and behind the rule that such code produces nothing
(section 5). To pin a layout at the declaration, state it:
`chain_flat: NoSize(Chain(head, items)) = _;`.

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
the family `function (x) { F(b1, ..., x, ..., an); }`: the arguments before
`i` already replaced, the ones after not yet. Each family has to be a type by
itself. When the type of a later argument depends on position `i` it is
not, and the checker tries nothing else: the error is the ordinary
mismatch, and the program writes the `cast` with its `Family`. `F` is a
`type`, a declared former, or a stuck call of a type former. Tuple types and
function types are compared as they are.

```
emptied = shape_empty(empty, spare: sub(nat(vector.cap), nat(vector.len)));
free_array(heap, vector.base, vector.block, vector.perm);
```

`free_array` wants `replicate(nat(cap), uninit)` and `vector.perm` is over
`shape(items, cap - len)`. `emptied` says the shape is all empty cells, and
`cap - len` against `cap` is arithmetic. Nothing runs either way: a `cast`
compiles to its argument, and the layout rule of section 5 is what makes that
true. `cast` is still written where the target type is written nowhere, as
when `get` in `vec.lus` first views the block as prefix, element and rest.

## 4. Resources

### 4.1 Private constructors

`CellPerm`, `ArrayPerm`, `Block`, `Heap`, `World` and `Vec` are resources. Nothing in their
types says "linear". They are resources because no constructor is reachable:
either the type is declared with `axiom` or `extern` and has no constructors,
or its constructor is not exported. Every value of such a type therefore comes out of a function, and
lands in a binder that the function's type controls.

Marking a resource field `*` by mistake is not unsound: the constructor then
demands `*` uses of a value that only exists at `1`, so the struct can never
be built. The error shows at the construction site rather than the
declaration. A lint at the declaration is possible later.

### 4.2 Tokens

The remaining hole is a function that returns a resource while consuming
nothing linear. `v = new(cap);` with `v` used twice would infer `*` for `v`,
which is legal when `cap` is copyable, and `v` could then be freed twice. So
**every function that creates a resource consumes a linear token**:

- `World` is the token for effects. `main` receives one and returns one.
  Sequencing comes from the data dependency; there is no monad.
- `Heap` is the token for memory. `main` obtains one from `World` with
  `open_heap` and gives it back with `close_heap`. Allocation and freeing
  consume and return a `Heap`, so a data-structure library depends on `Heap`
  and not on effects.

Binding `vec.new(heap, cap)` at `*` now needs `*` uses of `heap`, which nothing
provides.

Nothing drops an owned value, so nothing leaks. An allocation returns a
`Block`, the right to free it, and only `free_cell` and `free_array` consume
one. A `main` that returns has freed every block it allocated, and
`close_heap` has nothing to count. The two ways around that are visible in
the source: an `unbounded` loop that never leaves, and `abort`.

### 4.3 Copyable data

Machine integers and addresses are plain data. Their binders are marked `*`
everywhere: parameters and fields. A `Vec` therefore declares
`* base: Ptr(T), * len: u64, * cap: u64`, and taking a `Vec` apart yields
copyable `base`, `len`, `cap` alongside the owned `perm`.

Specification data (`Nat`, `List` in the prelude) also uses `*` on its data
parameters. Those functions are only ever called in erased positions, where
marks do not matter, and `*` documents that the data is used freely.

`Copy(T)` is an `axiom` type with no constructors, instantiated only by the
library (`copy_u64`, `copy_ptr`). It is not a type class; the checker never
searches for it. It gates the two operations that turn an owned `T` into a
copyable one: `read` from memory, and `to_many` in place. The second is for
generic code. `Option` holds `1 value: T`, so at `T = u64` what comes out of
a `some` may be used once, and `many(index) = to_many(found, copy_u64);`
makes it `*`. There are no multiplicity variables.

### 4.4 Returning a token with a result

Threading tokens means most functions return more than one value. They return
a tuple (section 2.13), and the mark of each field says what the caller may do
with it:

| Returned | Tuple type |
|---|---|
| a token and an owned result that may fail | `tuple (1 heap: Heap, 1 vector: Option(Vec(T, nil)))` |
| an address, the right to free it and its permission | `tuple out (* ptr: Ptr(T), 1 block: Block(T, out.ptr, 1), 1 perm: CellPerm(T, out.ptr, uninit, whole))` |
| a copyable result and a fact about it | `tuple out (* y: u64, eq: Eq(Nat, nat(out.y), succ(nat(x))))` |
| an owned result and a fact about it | `tuple out (1 got: T, same: Eq(T, out.got, stored))` |
| an erased witness and what depends on it | `tuple out (region: Region, 1 heap: Heap, 1 pools: Pools(out.region))` |

### 4.5 Lambdas and resources

How a function receives a lambda follows from what it does with it:

| The receiver | Signature |
|---|---|
| always calls it, once: a thread body, open/run/close, a continuation | `1 f`. The lambda captures freely. |
| may call it, or calls it many times: `unwrap_or_else`, `fold`, a comparator | `* f`. Owned state is an argument that goes in and comes back. |
| chooses between paths that consume the same resources | Not a library function. A `match` at the use site. |

The second row, for a fallback that needs the `Heap` to build its value:

```
unwrap_or_else = function (
    T: Type,
    S: Type,
    1 option: Option(T),
    1 state: S,
    * make: function (1 state: S) -> tuple (1 state: S, 1 value: T),
) -> tuple (1 state: S, 1 value: T) {
    match option {
        some(value) => (state, value),
        none => make(state),
    };
};

(heap, numbers) = unwrap_or_else(cached, heap, function (heap) { load(heap, path); });
```

The lambda owns nothing: `path` is captured at `*`, and the `Heap` passes
through it and comes back on both paths. When the fallback needs no resource, `state` is `unit` and costs
nothing.

The third row is where this language parts from Rust. A fallback that consumes
a `buffer` the other path does not use is, in Rust,
`cached.unwrap_or_else(move || convert(buffer))`, and on the `Some` path the
closure is dropped and a destructor frees `buffer`: a conditional call that is
written nowhere. Here an owned lambda holding `buffer` would be left unused on
that path, which is an error, and no signature can fix it, because a function
taking "what to do if called" and "what to do if not" over the same state is
`match` spelled as a function. So the program writes the `match`, and both
paths say where `buffer` goes:

```
(heap, numbers) = match cached {
    some(value) => (release(heap, buffer), value),
    none => (heap, convert(buffer)),
};
```

One convention for libraries: a function that takes `1 f` and can fail before
calling it returns `f` in the failure branch of its result. The caller still
owes the call.

### 4.6 Reading without owning

Reading is consume-and-return: `get` takes the `Vec` and gives it back. That
costs nothing (section 5), and it lets one part of the program hold the data
at a time. Two readers at once, and data that nobody owns, need more, and a
permission is all there is to share: there are no references.

Every memory permission has a last index, a `Fraction`: `whole`,
`half(of)` or `frozen`. `halve` cuts a permission into two halves and `rejoin`
makes it whole again. Both are axioms and produce nothing. `read` accepts
any fraction. `write`, `take_cell` and the two `free` want `whole`. So while
a half is somewhere else, nobody can write, which is what `&T` promises in
Rust, with no lifetime: the half is an owned value and has to come back for
the block to be freed. `frozen` is a fraction `rejoin` never makes whole.
Static data is born with a `*` frozen permission, so every part of the
program reads it and none writes it. These are the fractional permissions of
Boyland, as in VeriFast and Viper.

At a call the fraction is an implicit argument, so it costs nothing to write.
In a type that names a permission it costs the word `whole`. A view of a
container, a record with a half inside, is library work and changes no rule.
Borrowing through a function that takes the borrowed thing and a lambda was
considered and does not work here: the body of a lambda is never in tail
position (section 2.14), so inside it the enclosing loop could neither
continue nor leave.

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
  OOPSLA 2023. `PointsTo`, which is `CellPerm` here: zero-cost linear ghost
  permissions.
- Xi, ATS. Views `T@L`, `array_v` as iterated separating conjunction.
- Protzenko et al., *Verified Low-Level Programming Embedded in F\**,
  ICFP 2017. Specifications erased at extraction.
- Boyland, *Checking Interference with Fractional Permissions*, SAS 2003.
  Read-only parts of a permission that add up to the whole again.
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
