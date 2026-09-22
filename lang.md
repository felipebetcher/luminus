# Luminus

A small dependently typed language with linear resources and zero-cost proofs.
This file is the reference. The `examples/` folder holds the standard library
and a `Vec` written in the language (`.lus` files); the reference points to them
instead of repeating their code.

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
  `nat`, `u64_bound`.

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
code does not run.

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
Arithmetic is left associative. `/` takes only the literal `2` for now
(section 8).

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
  types that unify. `Eq`, `Acc`, `Unit`, `Empty`, `Cells` in `rc.lus` and
  `Chain` in `chain.lus` have no size. `Dec` has one: `yes` and `no` have the
  same result type, so it takes a tag to tell them apart;
- a function type has a size;
- a hypothesis `NoSize(T)` in scope counts. So does a hypothesis
  `function (x: A, ..) -> NoSize(S)`, for every type its parameters make
  from `S`: `flat: function (shares: Nat) -> NoSize(R(shares))` in
  `pool.lus` covers `R(succ(zero))`. Which `shares` it is comes from
  matching `R(shares)` against the type, first order, with the parameters
  of the hypothesis as the only unknowns: a name of the program is never
  solved by it. This is how a generic axiom such as `new` states what it
  needs of its content.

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

After erasing every `0` binder and every erased definition:

- inductives get a fixed layout: the runtime fields in the order they are
  declared, laid out as a C struct, which is what a field path in memory
  relies on (section 2.10). Each field sits at the next offset that its
  alignment divides, and the size is rounded up to the largest alignment,
  as the C compiler of the target does. A single-constructor type has no tag; `Dec` is one
  tag; a tuple is its runtime fields in order; `0` fields and fields of no
  size (section 3.3) have no representation. A `Ptr(T)` is one word whatever
  `T` is, so a record may hold the address of its own type;
- every `Type` binder is monomorphized. Polymorphic recursion is rejected (a
  definition may not call itself at a structurally larger type), which is what
  makes monomorphization terminate;
- the type of every `1` or `*` binder has a layout once the `Type` arguments
  are known, and it is an error when it does not. Two shapes have none: a
  type that is stuck on an erased value, like `Slot(n)` where `Slot` matches
  on a `n: Nat` to choose between two types, and a `Type` that a constructor
  or tuple field binds, like `any(T: Type, 1 value: T)`. This is also what
  lets `cast` compile to its argument: `Family(from)` and `Family(to)` have
  the same layout, because a layout cannot depend on an erased value;
- `match` is a jump on the tag;
- a call in tail position to the enclosing definition, or to a definition of
  the same cycle of forward declarations, is a jump. The stack only grows
  without bound through recursion, and these are all the recursive calls
  there are, so state machines written as mutually recursive functions run in
  constant stack. The backend picks one calling convention for the cycle
  (`tailcc` in LLVM). In a `function` a recursive call anywhere else is an
  ordinary call and uses the stack. In a `loop` it is an error;
- a `loop` is compiled in place: the state variables are registers, the top
  of the body is a label, and a call to the name moves the new values into
  the registers and jumps. There is no call and no closure. `fuel` is gone;
- a field path is a register or a move. Taking a record apart and putting it
  back produce nothing. A path on a `Ptr` is an addition of a constant;
- an owned parameter that the function returns is updated in place: in
  registers when it has at most two words, through its address when it has
  more. Ownership makes that valid, since nobody else can see the value
  between the call and the return. It is what keeps consume-and-return free
  for a record of any size. Cogent threads linear values the same way, copied
  them, and measured about twice the CPU load of C for it;
- a call to a total definition whose result has no size, and whose body
  reaches no `extern`, produces no code. Neither does building or taking
  apart a value of no size;
- a lambda becomes a closed top-level function plus a struct of the runtime
  variables it captures, passed by value as the first argument. `0` captures
  vanish. Nothing is allocated. A lambda with no runtime captures is just the
  address of its function;
- a parameter of function type makes the receiving function generic in the
  type of that struct, and it is monomorphized like any `Type` binder. The
  rule against polymorphic recursion covers it: inside a recursion cycle, a
  function-typed argument of a recursive call is a parameter passed on as
  it is, a named function, or a lambda that captures no function value.
  Anything else would need a new struct type at every turn. In a
  runtime field or a result, a function type is a code address, so only a
  named function or a lambda with no runtime captures may go there. Anything
  else, a parameter of function type included, is an error and not a lost
  capture. A program that needs captures known only at runtime allocates
  them by hand, as in C;
- a call through a function value is an indirect call. The optimizer makes it
  direct when it sees the target, as in C. The language does not promise it;
- `*` values are copied bit by bit; owned values are moved. No reference
  counting, no garbage collector: if a function does not return an owned
  value, it passed it to someone who destroyed it;
- an `axiom` produces nothing, and the source says so (section 2.2). An
  `extern` referenced at runtime is one of two things:
  - an **instruction**, when the backend has it in its table. It is lowered in
    place, after monomorphization, so it may use the size of `T`: the
    operators' externs in `machine.lus`, and `at`, `read`, `write`,
    `take_cell`, `eq_ptr`. `null`, `cast_ptr` and `to_many` are moves. The
    allocators are in the table too: `alloc_array` is a call to `malloc` with
    the size in bytes filled in, `free_array` is `free`, `move_array` is
    `memmove`;
  - an external **symbol** with the C calling convention, when it is not:
    `puts`, `exit`, anything a program declares. It receives its runtime
    arguments and nothing about the erased ones, so it cannot depend on the
    size of a `T`. What crosses is laid out as above: a tuple is a C struct
    of its runtime fields, a variant is a tag word followed by the largest
    constructor.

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

All of it is `extern` and `axiom` declarations plus definitions. Details are
in `examples/`.

| File | Contents |
|---|---|
| `prelude.lus` | `Unit`, `Empty`, `Not`, `Eq`, `cast`, `cong`, `Option`, `Result`, `Dec`, `Copy`, `Many`, `NoSize`, `Nat`, `Le`, `Lt`, `Acc`, `wf_nat`, `Lex`, `wf_lex`, `List`, lemmas with proofs. Always in scope |
| `machine.lus` | `u64` with its `Nat` shadow, `nat_inj`, `lt_u64`, `eq_u64`, `succ_u64`, `sub_u64`, `half_u64`, `add_u64`. Always in scope |
| `memory.lus` | `Ptr(T)`, `null`, `Heap`, `CellState`, `Fraction`, `Block`, `CellPerm`, cells, arrays, `halve`, `rejoin` |
| `effects.lus` | `World`, `Str`, `puts`, `open_heap`, `close_heap`, `exit`, `abort` |
| `vec.lus` | `Vec` with `new`, `size`, `get`, `push` (which grows the block), `free`, and its lemmas |
| `chain.lus` | a linked stack: a permission with two constructors and no size, nodes read field by field |
| `pool.lus` | counted sharing: the `Pools` token, `Share`, `new`, `open`, `issue`, `close`, `dissolve` |
| `rc.lus` | `Rc` with `new`, `get`, `clone`, `release`. No lemmas: every fact is arithmetic |
| `hello.lus` | a `main` |
| `rc_main.lus` | a `main` that shares a `Vec` through two `Rc` handles |

The `comparison/` folder holds one program, binary search, in C, Rust and
Luminus. The C and Rust files are copied unchanged from Rosetta Code.

The pattern for machine operations is always the same: a proof of "no
overflow" as an erased argument, and a tuple result carrying the equality
with the mathematical operation. Where the proof is not available, a checked
variant returns `Option`.

The pattern for memory is the one of Verus: the address is a copyable runtime
value that knows what it points to, the permission is an owned value of no
size, and the permission's type says what the memory holds and how much of
the permission this is. Slicing and joining arrays compile to
nothing; only `alloc_array`, `free_array`, `move_array` and `at` produce code.
Allocation returns an `Option`, because `malloc` can fail, and a `Block`
next to the permission, because freeing takes the whole block and a
permission can be cut into parts.

## 7. Decisions

Recorded so the reasoning survives.

| Decision | Reason |
|---|---|
| A binder with no mark is erased, and `0` is never written | 264 of the 445 marks in the library were `0`. Without them the marks of a signature are exactly what exists at runtime, which is the first thing a reader of low-level code wants to see. One spelling, and a forgotten mark fails safe: the first runtime use is an error. |
| QTT with multiplicity only on binders | The older design classified types by multiplicity too; that duplicated what binders already say. |
| No `Prop` universe; proofs are `0` values | One concept fewer. What is lost is definitional irrelevance, and it shows where a proof is an argument inside an index: `nth(items, index, in_bounds)` in the result of `get`. Two reads of one index then speak of two proofs. A lemma per such function closes it, `nth_same` in the prelude, and it is proved once. |
| `Type` always erased; monomorphization | No runtime type descriptors. |
| Marks written on signatures only | A signature is what a caller reads, and most have no body. Bindings and erased definitions are inferred by counting; the token rule makes that safe. |
| Two words for what is assumed: `extern` exists at runtime, `axiom` does not | One word was tried. It left two facts outside the source: that `Heap` has no size and `u64` has, and that `split` is no instruction and `flush(world)` is a call. The checker needs the first for `NoSize`, so it cannot sit in a backend table, and neither can be read off a type. Both words are the trust boundary, and a search for them finds all of it. A `type` with a private constructor and no fields would need no word, and would hide an axiom about memory as ordinary code. |
| Lemmas are proved, not assumed | An unproved lemma is an axiom in disguise. |
| Copyable scalars via `*` binders | The QTT-native way. `Copy(T)` stays a marker for `read`. |
| Allocation consumes a `Heap` token, separate from `World` | Closes the "resource from nothing" hole; keeps memory libraries independent of effects. |
| No keyword for non-termination on definitions; the loop says `unbounded` | Totality is still the default and dropping it is still visible, at the loop that drops it. Whether a definition may not end follows from that and is inferred. Writing it on every caller up to `main` added nothing. A `function` recurses structurally or not at all. |
| `pub` per name and per constructor, private by default | Resources only leave through exported consumers. |
| One `type` construct, constructor result type optional | Record, variant and empty are the same thing with one, many or no constructors. |
| Implicit iff erased and mentioned later; type formers explicit | What the checker can find, you do not write; what identifies a type, you always write. |
| Constructors omit type parameters | Otherwise every `nil` needs its type. |
| `;` ends every statement, `,` separates lists | One rule, trivially parsed. |
| Nested patterns as surface sugar | Core stays one level. |
| Literals typed by expectation; `nat(literal)` reduces | Removes the `zero_u64`/`nat_zero` axioms and their casts. |
| `succ_u64` requires `succ(nat(x)) < 2^64` | The earlier `nat(x) < 2^64` was always true and did not prevent overflow. |
| Pattern bindings, with and without `else` | Most nesting came from taking apart types with one constructor. Both forms are defined by `match`, so the core does not grow. |
| The checker decides linear arithmetic; nothing else is automated | Bounds and overflow are most of what machine code proves, and the fragment is decidable: a proof or a counterexample, never a timeout. It lives in the erased layer, so it hides nothing that runs. |
| The arithmetic procedure emits a certificate, and a small checker verifies it | A unary derivation about `2^64` cannot be written down, and that was the reason to trust the whole procedure. A certificate needs no such derivation: it is sums, divisions and case splits over big integers. The complete search is thousands of lines and the certificate checker is a page, so the trusted part shrinks by that much. Rocq's `lia` is built the same way. |
| `Nat` kept in binary by the checker | Needed by decided arithmetic, and it turns `pow2_64` from an extern into a literal. |
| A decided proof is written `_`; the keyword `arith` is gone | `_` already meant "the checker finds it", and operators already asked for these proofs without a word. One spelling also covers a later procedure for `List`. In a runtime position a hole is still unification only, so no value that runs is ever guessed. |
| Tuple types replace the pair types of the library | `Pair`, `Sigma`, `Exists`, `Refined` and `Pack` were one idea, fields with marks where a later one may depend on an earlier one, written five times with predicates encoded as lambdas. Signatures are what a person reads, and they were the ugliest part. |
| A tuple field is named through the tuple's self name, never bare | Rebinding makes results reuse parameter names, so a bare name would let a field hide a parameter silently. Same mechanism as `function self` and `type Self`. |
| `tuple` is a keyword, not a form of `type` | A `type` whose body lists fields was tried on paper and read as a nominal declaration; tuples are structural. Constructor fields keep bare names. |
| Lambdas stay in runtime code, with capture | Most of what a body uses here is erased context. A named function restates every hypothesis in its signature; a lambda captures them for free. |
| Capture follows multiplicity: `*` lambdas capture `*` and `0`, `1` lambdas capture anything | The binder already says what Rust needs `Fn` and `FnOnce` for. `FnMut` is state in and out, because mutation is rebinding. |
| `1` on a lambda means exactly once | No implicit destructors: an unused owned lambda would strand its captures. In exchange `1 body` proves the body ran. "Maybe call" takes `* f` plus explicit state, and a choice between consuming paths is a `match`. |
| A function value is a code address plus captures by value; static dispatch is not guaranteed | The C trade: what you read is what runs, and the optimizer removes the indirection when it sees the target. A keyword for compile-time parameters and placement rules in the style of Futhark were both considered and rejected as more language than the gain was worth. |
| Operators for machine integers only, fixed table | Each is one instruction and none can be a user call, which was the reason operators were left out. `+` compiles only with a proof that it fits. |
| `loop` is a function called where it is written; the back edge is a call | A loop must give, at the back edge, the new value of every state variable and the new proof of every fact about them. There is no SMT solver to find those proofs again, so they are passed by hand, and an argument list is where they go. It is also what the backend builds: a block with parameters. ATS has both forms and recommends this one. |
| No mutable variables | The type of a resource is its state and changes at almost every operation: `perm` has four types in `push`. An assignment that may change the type is a rebind. Mutation that is real is in memory, through `write`. |
| The name of a `loop` is callable in tail position only, and that is checked | Constant stack is what makes it a loop, so the reader must not have to check it. There are no implicit destructors, so nothing runs after the call and every syntactic tail call is a real one. A `function` may still recurse on the stack. |
| Loop state carries no marks, and types only where they are the invariant | Section 1.2 already says marks are written where there is no body. The type of the first value is right whenever it mentions no other state variable. A wrong guess is a type error at the first call, never unsound. A variable that is only passed on has no use to count, since that use counts at its own mark. It is `1` exactly when erasing it would strand its first value, which only a loop with no exit can do. |
| Every loop says how it ends, and `decreases _` tries a fixed list of measures | A loop with no clause is an error, so termination is never dropped by forgetting. Writing the width of a range on every loop is noise, so the checker may be asked. The list is finite and each check is decided: a hole like any other, filled or "cannot infer". |
| `decreases` is sugar over `Acc` in the prelude, and the proof is a hole | The core keeps one kind of recursion, and the trusted base does not grow: termination is a library, like memory. The word is the one Dafny, Verus and F\* use, which is what the target writer has seen. A symbol was considered: the grammar grows by the same production, and `<-` already means bind or assign elsewhere. |
| No `for` and no iterator protocol in the language | `for x in v` calls a user's `next` that nobody wrote down, and finding that `next` is instance search. An iterator over a `Vec` is a resource, so every exit has to say where it goes, and then it is loop state. The bounds check that iterators remove in Rust is already gone here. A protocol can be a library convention used inside a `loop`. |
| Freeing takes a `Block` token next to the permission | `split` cuts a permission into parts, and each part has the type of a small block. With the permission alone, `free_array` accepted one half and the other half still wrote into the freed memory. The token comes from the allocation, says how many cells it has, has no size, and cannot be cut. ATS does the same with `mfree_gc_v`. |
| Allocation returns an `Option` | `malloc` can fail, so an extern that always returns a permission has a false type, and every guarantee rests on the externs being true. A primitive that reports failure also costs nothing over one that stops: stopping is `abort` in the `none` branch, and the reverse cannot be written. |
| No extern returns `Empty`; `abort` is a definition with an `unbounded` loop | In an erased position every count is 0, so a proof could call such an extern on the shadow of a `World`. A definition that may not end is never erased, so its `Empty` only exists where it runs. A `match` with no branches agrees with any usage, which is what lets the owned values in scope stay where they are. |
| What may not end is never erased, as an expression too, and a mention counts like a call | Both gaps gave a closed proof of `Empty`: an `unbounded` loop in a binding with no runtime use was inferred `0` and never ran, and `apply(spin)` mentions `spin` without calling it. |
| `close` in `pool.lus` needs a share outside | A pool closed with none can never be opened again. With a content family that ignores its index that was a function that drops any owned value, and with it went "no leak", "the body ran" for `1 f`, and "a handle cannot be forgotten". |
| The backend's table only says which externs are instructions | "One instruction" for `+` and "an extern becomes an external symbol" could not both hold. An instruction is something the backend knows how to emit, so that knowledge is its own. What produces nothing is an `axiom` and is in the source. An extern outside the table is a C symbol. |
| Every runtime binder has a layout that erased values cannot change | Without it "inductives get a fixed layout" and "`cast` compiles to its argument" do not follow: a type computed by `match` on an erased `Nat` has two sizes. |
| Pattern unification, plus argument by argument on stuck calls for erased unknowns only | `vec.lus` needs `append(left, right)` solved against a known `append`, and two checkers would disagree on it. The extra step can pick one solution among several, which is harmless where nothing runs and is never done where something does. |
| `nat_inj` is assumed, and `Not(Eq(u64, a, b))` is read as numbers | It is true of the machine and cannot be proved, since `u64` and `nat` are extern. Without it the `no` branch of `==` tells the arithmetic nothing. |
| `Self` inside another former: polarity is computed for a `type`, and a declared former is positive in its `Type` parameters only | Coq and Agda compute it for nested inductives, and Agda lets a postulate declare it (`POLARITY`). Here the declaration already is "what the checker assumes", so it needs no annotation, and for `CellPerm` and `Ptr` it is true. Any other argument is rejected: `Share(region, R)` with `Self` inside `R` would let a pool hold its own last share and strand its content. |
| `NoSize` is a judgment the checker decides, not a keyword on the type | ATS has `dataview` and Verus has `tracked`. Here it is a proposition filled by a hole, like `Copy` and like arithmetic: written where it is demanded, so the error is there, and no new construct. The rule that constructors must not unify is what tells `Dec`, which needs its tag, from a permission with two shapes, which does not. |
| `Ptr(T)` is typed, and a record in memory is its fields in memory | `p->next` has to be one load. Without it a field is read by reading the record, which costs instructions and needs `Copy` of the whole. As a library it takes one hand-written axiom per record saying where each field is, and a wrong offset there is a memory bug in the trusted base. VST (`field_at`) and RefinedC build it in for the same reason. The cost: the checker knows `Ptr` and `CellPerm` by name, and field order is a commitment, as in C. |
| Fractions on memory permissions now, and no borrowing construct | Two readers, static data and threads all need a read-only part of a permission. Adding the index later changes every memory signature and every client; now it costs the word `whole` in a type. Fractional permissions are settled theory (Boyland; VeriFast, Viper). A lambda that receives the borrowed value does not work here, because its body is never in tail position. |
| Equalities are decided by congruence closure and emit a term | The chains of `trans`, `sym` and `cong` were the longest proofs in `vec.lus`, and language models do worst where every step is an explicit proof term: on the same tasks, 27% in Lean, 44% in Verus and 82% in Dafny (Bursuc et al., 2025). Verus has a solver and sits in the middle, so automation is not the whole story, but the routine steps are where it helps. Congruence closure is decidable and complete for ground equations, and its output is checked by the core. A normalizer with built-in `List` rules was considered: the rule set is a choice that can be wrong, and the closure needs none. |
| A mismatch between equal types is closed by the checker | It only acts where there was an error, only with decided procedures, and only on erased arguments, so nothing that runs is affected and failure is the old error plus the equation. It removes the casts whose target type is already written. |
| `import module (names);`, qualified by default, never everything | No quotes and no extension: a module is a file. A form that imports everything makes adding a `pub` name a breaking change and hides where names come from. `.` serves for modules and fields, and a binding may not take a module's name, which is the one way Go gets that wrong. The prelude is always in scope because the checker already knows its names. |
| Constructors are looked up in the type that is expected or matched | Type parameters already came from there. It removes qualified constructor names, lets two types share a name, and stops an unrelated constructor in scope from capturing a pattern variable. |
| An unreachable branch is an error, and that covers a misspelled constructor | With fields a misspelling is already an error. Without, it is a catch-all, and either a later branch is unreachable or it covers exactly the intended case with no refinement. A lexical class for constructors was the alternative: types and constructors share a namespace here, so it ends in `MkVec`. Rust denies `bindings_with_variant_name` by default for the same class of bug. |
| `decreases` on a `function`, and `Acc` over any order | The same sugar as on a loop. `Acc(T, less, x)` with `Lex` and `wf_lex` gives lexicographic measures as a library, which is how Coq and Lean do it. |
| A tail call inside a recursion cycle is a jump | The stack only grows without bound through recursion, and the cycles are known from self names and forward declarations. No keyword and no new error. |
| An owned parameter that is returned is updated in place | Consume-and-return is the only way to read, so it has to be free for a record of any size. Ownership gives the exclusivity that `inout` needs in Swift and Hylo. |
| Record update is gone | `v.field = e;` followed by `v` says the same, with no special rule for a listed owned field. No example used it. |
| No loop call that names only what changed | A second spelling of a call. Repetition costs a language model little and ambiguity costs it a lot. |
| No unnamed tuple fields, no `()` for `Unit`, no `in` clause on `match` | Two spellings of one type; one more production for one line of prelude; indices are unified, and a helper function covers the stuck case. |
| Integers: one type per width, no implicit conversion, `Int` in the prelude, wrapping by name, `*` for the product | C's promotions are a known source of bugs, and Zig, Rust, Austral and Verus have none. Wrapping is rare, so it is `add_wrap_u64` and not an operator. `*` cannot be confused with the mark: a mark starts a binder and an expression never starts with `*`. `/` and `%` by a literal stay decided; a product of two variables does not, and takes a proof or `mul_u64_checked`, as in Verus, which turns nonlinear arithmetic off by default. The library part is not written yet (section 8). |
| Library names: `Ptr`, `CellPerm`, `ArrayPerm`, `CellState`, `as_cell`, `as_array` | They were `Loc`, `PointsTo`, `Arr`, `Mem`, `cell`, `uncell`. A name says what the thing is, in the words of C, Rust, Lean or Verus where they have one. An address with no permission is a raw pointer, and `null` already said so. `Arr` read as the array itself, and it is a permission of no size. `PointsTo` is the name of a relation, and with `T` first it did not read as one. Every variable of these types was already called `perm`. `cell` is what a program calls a variable. The names of Lean, Coq, Agda and Rust stay as they are: `Eq`, `refl`, `Acc`, `Dec`, `Option`, `Vec`. |
| No prefix on exported names; the module qualifies | `rc_new` and `pool_new` had a prefix because there was no import, and `vec.lus` had none, so `push` of two libraries collided. Now it is `rc.new`, `pool.open`, `vec.push`, as in Go and Zig. A file lists the names it wants bare, which is how `vec.lus` uses the memory operations. |
| Errors are part of the reference | The writer is a language model, and what it reads back decides whether it can fix its code (section 10). |
| Field paths, with usage counted per path | Taking a record apart and building it again to touch one field was most of the text in `vec.lus`. A record is its fields, so ownership splits by field. It is defined by the irrefutable binding and the constructor, and it closed a gap: record update did not say where a replaced owned field went. |
| The trusted parts of the checker are listed in section 0 | "`extern` and `axiom` are the only trust boundary" was true of a program and silent about the checker. Binary `Nat`, the record-in-a-cell rule, the certificate checker and the instruction table are all believed, and a reader should not have to find that out. |
| Universe levels: one constraint graph, no cycle through `<`, no level polymorphism | It is the oldest algorithm that works (typical ambiguity in Coq) and fits in a page. Level polymorphism buys the use of one definition at two levels that depend on each other, which no library here does, and costs level variables in every signature of the core. Levels are erased, so a later change cannot reach a running program. |
| The extra unification step is taken last, first equation in source order, left to right, never undone | The earlier text said two checkers would disagree. Backtracking would find more solutions and make the result depend on the search. A fixed order gives one solution or one error, and the error names the equation. |
| Index unification has five rules, and an open equation is an error | "A branch that cannot unify is omitted" and "a branch that can never be taken is an error" both need an exact answer. An incomplete procedure that guesses is unsound one way and rejects good code the other. The rules are Agda's without its extensions, and what they cannot decide goes to a helper function or a lemma, where the program says it. |
| "A piece" is defined by patterns, paths, transparent bindings and applied function fields | It is what stops erased code from proving `Empty`, so it cannot be a sketch. The definition is the syntactic one of Coq's guard without its special cases. What it rejects takes `decreases`, which is the general tool. The core checks the recursion and keeps it, because the backend needs the function as written. |
| Erased inference: three kinds of error mean "erased", and a cycle is a fixpoint | "Fails only because of erased-mode operations" needed the list. A runtime use of a `0` name belongs in it: without it a lemma with unmarked parameters that returns one of them is an error and not an erased definition. |
| Where a constructor and a definition share a name, the expected type decides | `half` is both in the library. Patterns already worked this way, and an expression that follows another rule would be the surprise. The definition stays reachable through its module. |
| Congruence only at positions that nothing depends on | `cong` cannot be stated for a position that a later type mentions without an equality between values of two types, and that brings a second equality, its lemmas and uniqueness of identity proofs into the core. Lean pays that price. Here the dependent positions are the indices of `nth` and its kin, and a lemma for each was already the rule (`nth_same`). |
| A `decided` term is equal to any other with the same goal | The procedure can find different certificates for one goal, and a term that depended on which would make two reads of one index differ by luck. These goals are facts about numbers with nothing to tell their proofs apart, so nothing is lost. It is not a `Prop` universe: a proof written by hand is still compared as a term. |
| The cost of `sub` is stated, and there is no limit on it | A limit on case splits would be a third outcome next to the proof and the counterexample, and 3.1 promises two. Lazy splits and setting aside unrelated hypotheses keep every library goal small. A goal that is slow has many truncated subtractions in it, and the repair is visible: fewer hypotheses in scope, or a lemma. |
| An inserted cast goes one position at a time, and stops where a family is not a type | Finding which occurrences to abstract is higher-order and has no best answer. One position at a time has one answer. Every cast that the library lets the checker insert has this shape. |
| The core has projection, and paths are projections | The first text made a path a hidden pattern binding, so that the core had nothing new. But a path inside a type, as in `Lt(nat(vector.len), nat(vector.cap))`, has no block to put a binding in, and a binding changes what the checker knows about `v` while a read of one field should not. Projection without an eta rule is the small addition: it computes on a constructor and is stuck on a variable. |
| A path on a permission needs the stored value taken apart, and the core has no eta rule for records | The other way was to make every record equal to its constructor applied to its fields, in the conversion check. That is a rule in the trusted core for the sake of one line, and the line (`node(item, next) = stored;`) is erased and says what the program relies on. |
| Layout is the C struct of the target, padding included | "Laid out as a C struct" already meant it. Said in full because `ptr.field` is an offset and an `extern` symbol reads the same bytes. |
| A recursive call may not build a lambda over a function value | The struct of a lambda is a type that monomorphization copies the callee for. A lambda that captures the function parameter it sits under has a larger type at each turn, which is polymorphic recursion in another form. Rust meets the same limit and reports it as a recursion depth. |
| A top-level name is in scope after it is written, imports come first, one `import` for each module | The library was already written this way. One order to read a file in, and a name that is used before its line is a spelling mistake far more often than a plan. Mutual recursion has the forward declaration. |
| A body belongs to the nearest `function` | `function (x: A) -> function (y: B) -> C { ... }` has two readings and a parser has to pick one without looking at types. The inner one is what a reader expects of a closing brace, and parentheses say the other. |
| Tokens: `//` comments, decimal numbers, six string escapes, fifteen reserved words | The grammar used all of them and defined none. One spelling for each thing: no block comment, no digit separator, no second base. Other bases come with the integer layer if bytes need them. |
| One error for each definition, stable codes, JSON by line | A model repairs a root cause better than its echoes, and most errors after the first in a dependently typed definition are echoes. Retries help little after the first few (DafnyBench), so the first message has to be complete. A code that never changes lets a model, and a test, name an error without matching prose. |
| A name or a path is taken apart at its own mark; any other scrutinee is bound first | One rule for `match e`, `pattern = e;` and a path: the mark of a temporary is inferred like the mark of any binding, so nothing new is learned for it. It also makes a catch-all name the value and not compute it twice. |
| A binding whose value may not end is at least `1` | The value runs, so what it returns exists. Dropping it without a word would be the one silent leak in the language. `match absurd { };` is one line. |
| Three codes for "this only works erased" | A model has to tell "I forgot a mark" (LUS4001 at `0`) from "this lemma cannot run" (LUS4002) and from "this value is not there to look at" (LUS4003). The repairs differ: add a mark, move the call into a type or a proof argument, or pass a runtime test. |
| Codes that start with 9 are limits of the compiler | A model that reads LUS2001 repairs its program. One that reads "too deep" or "not built yet" must not: nothing in the program is wrong, and a repair would make it worse. A family of its own says so in the first digit. |
| An argument by name may stand anywhere in the list, and the order of arguments by name does not matter | The writer is a model; a rule "the argument that gives the type must come first" is one more thing to guess, and a wrong guess is an error that has nothing to do with the program. Agda and Lean postpone an argument whose type is not known yet for the same reason. The cost is nil: the term keeps the order of the parameters. |
| An equation that waits to the end is "cannot infer", not a mismatch | It waits because an unknown is open, and nothing showed its two sides different. "Type mismatch" between two types with unknowns in them sends the writer to repair a type that may be right. "Cannot infer", at the hole or the call that made the unknown, with the waiting equations, says what to write: the argument by name. |
| A runtime unknown is solved only by what holds where it stands | In the branch where `b` is `a`, `?m = succ(a)` and `?m = succ(b)` are the same equation, and outside it they are two programs. An erased unknown may take either: it is checked and never runs. A runtime one that takes either makes what runs depend on how an equation was spelled. So it waits, and "cannot infer" asks the writer for the value. |
| Inside a constructor only the parameters of the type are names | A field of a constructor is kept under the parameters, which every value of the type shares. An index differs from value to value, so its name in the header could only mean a hidden field of each constructor that uses it. Hidden fields are what this language does not have: the constructor writes `k: Nat` and the reader sees it. |
| A constructor has one branch, and a nested pattern covers its type alone | Branches that overlap on a constructor (`succ(zero)`, `succ(succ(k))`) need a pattern matrix, whose output no longer looks like what was written. One branch for each constructor keeps the core `match` the source `match`, and the writer of the inner case analysis sees it as a `match`. |
| The index of `split` and `join` is erased and implicit | An axiom that produces no code takes no runtime value (section 2.2), and `split_at` is only read by the types. It is mentioned in a later parameter, so it is implicit (2.3): the proof `split_ok` names it when it is a lemma, and a call whose proof is a hole writes `split_at: vector.len`. |
| A hole of a function type to a proposition is decided under its parameters | `pool.new` asks for `flat: function (shares: Nat) -> NoSize(R(shares))`, a fact about every `shares`. Writing a lambda around `_` says nothing the type does not say already, and the parameters are hypotheses like the variables in scope, which the decision already reads. |
| A function with a `1` or `*` parameter is never inferred erased | Inference exists so that a lemma, whose parameters carry no mark, needs no keyword. A marked parameter says the opposite: uses are counted, so the function runs. Reporting the three erased kinds there puts the error at the mistake. Left to inference, the mistake would erase the function, then each caller in turn, and surface far away or never, since `main` itself takes `1 world`. |
| A runtime `match` with no branch on an erased value is allowed when no constructor fits | The value cannot be, so there is nothing to look at and nothing to run: the match is the refutation, as `nth` refutes `Lt(n, zero)`. Which constructors fit is what section 2.6 already decides for every branch, so the rule reads that table and adds no new one. |
| A hypothesis about a family of types counts for each of its instances, found by first-order matching | `pool.new` cannot name the one type its content has, only every `R(shares)` at once (section 3.3). Matching with the parameters of the hypothesis as the only unknowns is decided and never solves a name of the program; unification would, and "does this hypothesis cover this type" must not. |
| In the size check of an axiom every binder of a list counts, whatever its order | A call gives every argument of a list at once, so `content` before `flat` is the same fact as `flat` before `content` (section 2.2). Ordering by hand would make the writer reorder a signature for the checker's sake. |

## 8. Open

No rule is open. What follows is decided (section 7) and not written yet.

- `pop` for `Vec`, and a way to empty a `Vec` of copyable elements. Until
  then only an empty `Vec` can be freed.
- The congruence closure of 3.2 reads a call of a definition as it is
  written, so two calls that are convertible only after unfolding
  (`twice(a)` against `add(a, a)`) are two leaves it does not identify, and
  3.1 sees them as two atoms as well. Whether the closure should unfold a
  definition once, and at what cost, is open.
- The integer layer: the other widths, `Int`, the wrapping operations,
  `mul`, `div` and `mod` on `Nat` with their externs, and the rows of the
  operator table for `*`, `%` and `/` by any literal. The decided fragment
  grows with them by `div` and `mod` by a literal.
- A source of `frozen` data. The bytes of a `Str` need a byte type, which is
  the item above. Only static data is born frozen: a heap block that was
  frozen could never be freed, since `free_array` wants `whole`, and its
  `Block` would have nowhere to go.
- A `type` inside a function that mentions a variable of the function. The
  type would have to take that variable as one more parameter. Until then
  the compiler says LUS9001, and a local `type` that mentions nothing
  outside itself works.
- Views of the containers over half a permission, so that two parts of a
  program read one `Vec`.
- A lint for `*` on a field whose type is a resource. The checker cannot
  tell a resource from data, since both are declared types, so this is a
  tool and not a rule. The error already shows where the value is built.

## 9. References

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
  synthesis*, arXiv 2509.22908, 2025. The numbers in section 7.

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

## 10. Errors

The writer is a language model, and what it reads back decides whether it
can repair its code. So what each error carries is part of the reference.

Every error has a code that never changes and is never used again. The first
digit is the phase: 0 syntax, 1 names and modules, 2 types, 3 holes, 4 usage,
5 recursion, 6 layout. A code that starts with 9 says nothing about the
program: it is a limit of the compiler. The table lists every code. It grows with the compiler,
and the compiler has a test that reads it.

| Code | Error | What it shows |
|---|---|---|
| LUS0001 | syntax error | The token that was found and the tokens that could come there. |
| LUS0002 | a character that starts no token | The character. |
| LUS0003 | a string is not closed | The opening quote. A string ends on the line it starts on. |
| LUS0004 | an unknown escape in a string | The escape. |
| LUS0005 | a statement that is not allowed here | What the statement is, and whether this is the top level or a block. |
| LUS0006 | an import after a definition | The first statement that is not an import. |
| LUS0007 | nesting is too deep | The place where the depth passes 256. |
| LUS1001 | a binding takes the name of a module | The `import`. |
| LUS1002 | a module is not found | The module, and each path that was tried, in the order of the roots. |
| LUS1003 | imports form a cycle | The modules along the cycle. |
| LUS1004 | unknown name | The name, where it was looked for, and up to three names that are close to it. |
| LUS1005 | a name is not pub | The name, its module, and where it is defined. |
| LUS1006 | a forward declaration has no definition | The name. |
| LUS1007 | a name is defined twice | The name and the first definition or import. |
| LUS1008 | a module is used as a value | The `import` that makes the name a module. |
| LUS1009 | a definition and its forward declaration disagree on pub | The declaration. |
| LUS2001 | type mismatch | Both types in normal form and the first argument where they differ. When section 3.4 was tried, the equation it could not prove, with what LUS3001 and LUS3002 show. |
| LUS2002 | cannot infer | The expected type of the hole, the unknown that stayed open, and each equation that still waits on it. |
| LUS2003 | unreachable branch | The earlier branch that covers it. When that branch is a bare name, the message says that the name is a variable here because the type has no such constructor. When no branch covers it and the indices rule the constructor out, the two indices that cannot be equal. |
| LUS2004 | ambiguous constructor | The types in scope that have it. |
| LUS2005 | cannot decide whether a constructor fits | The constructor and the equation between indices that no rule of 2.6 fits. The message says to move the `match` into a helper function that takes the index as a parameter. |
| LUS2006 | universe levels form a cycle | The definitions along the cycle, each with the use that put it there. |
| LUS2007 | a path on a permission whose stored value is not taken apart | The state as it is, and the binding to write. |
| LUS2008 | wrong number of arguments | The explicit parameters, by name, and how many arguments came. The same for the parameters of a lambda and the fields of a tuple value. |
| LUS2009 | no implicit parameter of that name | The name, and the implicit parameters of what is called. |
| LUS2010 | a value that is not a function is called | Its type. |
| LUS2011 | a value has no such field | The type, and its fields when it has any, the closest first. |
| LUS2012 | a block does not end with an expression | The binding it ends with, or the block when it is empty. A block's value is its last statement. |
| LUS2013 | a match on a value whose type has no constructors to look at | The type, and whether it is declared with `extern` or `axiom`, or what it is when it is not a declared type: a function type, `Type`. |
| LUS2014 | a constructor has no branch | The constructors that fit and have none. |
| LUS2015 | a u64 literal does not fit | The literal. |
| LUS2016 | an operator cannot be used here | The reason: a type or an erased argument has no statement to put the operator in front of, or `/` has something other than the literal `2` on its right. |
| LUS3001 | an arithmetic hole fails | The goal in normal form, the hypotheses that were read, by name, and the counterexample: a number for each atom. |
| LUS3002 | an equality hole fails | The two normal forms, the first place where they differ, and the hypotheses that were read. When the place is an argument that something depends on (section 3.2), the message says so. |
| LUS3003 | `NoSize` fails | The field that has a size, or the two constructors whose results unify or may unify. |
| LUS3004 | cannot infer the measure | Each candidate that was tried and the counterexample that ruled it out. |
| LUS4001 | usage of `name` does not match its binder | The path (`vector.perm`), the mark, the count that was found, and the branch or exit where it differs, with its line. |
| LUS4002 | an erased definition or an axiom is used at runtime | The definition, and the first thing in it that only works erased. For an axiom, the parameter or result that has a size. |
| LUS4003 | a runtime match on an erased value | The value, its type, and what the type gives to look at: its constructors, or the field that is not `0`. |
| LUS5001 | recursion is not structural | The call. The message says to add `decreases` or to write a `loop`. |
| LUS5002 | the loop name is not in tail position | The call, and what runs after it. |
| LUS5003 | something that may not end is in an erased position | The `unbounded` loop it comes from. |
| LUS5004 | a type mentions itself where it is not strictly positive | The field, the occurrence, and the function type or the former that puts it there. |
| LUS6001 | an axiom handles a value with a size | The parameter or result, and why its type has a size. |
| LUS6002 | a runtime binder has no layout | The erased value the type is stuck on. |
| LUS6003 | a recursive call needs a new lambda type at every turn | The call and the function value that the lambda captures. |
| LUS9001 | this compiler cannot check this yet | What is not built. The row goes away when the compiler is complete. |
| LUS9002 | a term is too deep for the checker | The definition. The checker stops at a depth of 10,000 and never overflows its stack. |
| LUS9003 | an error inside the compiler | The definition, and what the compiler found wrong in its own data. It is a defect of the compiler. |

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
when there is any error.

**Structured form.** `lus check --format json` writes one JSON object for
each error, one on each line, with the same content as the text. Here it is
for the loop of 2.14 with `mid` written where `mid + 1` is, on one line in
the real output:

```
{"code": "LUS3001",
 "error": "an arithmetic hole fails",
 "file": "comparison/binary_search.lus",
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
the `import`, the `unbounded` loop.
