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
- **Extern**: everything that touches the machine (memory, effects, machine
  integers) enters as `extern name: T;`, a name with a type and no body. The
  type is what the checker assumes about it; the implementation lives in C or
  in the backend. The checker does not know what a pointer is. It knows that
  `PointsTo` is a value that must be used exactly once and that `write`
  requires a `PointsTo` in state `uninit`. This is the design of Verus (linear
  ghost permissions) and ATS (views): memory is a library, not theory.

The set of `extern` declarations is the trust boundary of a program. Everything
else is checked.

## 1. Core theory

### 1.1 Multiplicities

Every binder in a type carries a multiplicity. A binder is a function
parameter or a constructor field.

| Mark | Name | Meaning |
|---|---|---|
| `0` | erased | Exists only for the checker. Never present at runtime. |
| `1` | owned | Used exactly once at runtime. |
| `*` | copyable | Used any number of times, including zero. |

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
type, of a tuple type, of a constructor and of an `extern`. A signature is
what a caller reads, and most of them have no body to count uses in.
Everywhere else a body exists and the checker infers the smallest mark that
works:

- **Bindings** (`x = e;`, at top level or in a block) carry no mark. Zero
  runtime uses of `x` gives `0`, exactly one in every branch gives `1`,
  anything else gives `*`. This is safe because every resource is created by
  consuming a token (section 4.2): an unused resource binding leaves that
  token unconsumed, and that is reported.
- **Loop state** (section 2.14) carries no mark either. It is counted like a
  binding, and an argument of a call to the loop counts at the mark of the
  state variable that receives it. The checker starts with every state
  variable erased and only raises marks, until each one covers the uses on
  every path. Then it checks that a variable at `1` is used exactly once on
  every path; when an owned value is not, the error names the path, not the
  mark. One case has no use to count: a variable that is only ever passed on.
  It is `1` when leaving it erased would leave its first value unconsumed
  outside the loop, and erased when not. This only comes up in a loop with
  no exit, because when a loop leaves, an owned value has to go somewhere,
  and that is a use.
- **Erased definitions** are inferred. The checker tries a definition's body in
  runtime mode. If it fails only because of erased-mode operations (matching an
  erased value, calling an erased definition), it checks the body in erased
  mode and marks the definition erased. An erased definition can only be
  referenced from erased positions; a runtime use is reported at the use.
  Everything that passes in runtime mode also passes in erased mode, so the
  result is deterministic.
- **Lambdas** and **pattern variables** inherit marks from the expected type
  and from the constructor.

Whether a definition may not end is inferred too (section 2.8). What is
written is the word `unbounded` on the loop that causes it.

### 1.3 Rules

1. **Types only see the erased fragment.** Every occurrence inside a type
   counts 0. An owned value may appear in a type without being consumed; that
   occurrence is its "erased shadow". It is what lets
   `PointsTo(T, loc, init(value))` mention the `value` that was moved into the
   cell.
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
5. **Matching on erased data.** In an erased position any `match` is allowed.
   In a runtime position a `match` on an erased value is allowed only when its
   type has at most one constructor and all of that constructor's fields are
   `0` (a subsingleton). Such a match has one branch, binds nothing at
   runtime, and compiles to the branch body. `Eq` is the main example; it is
   how `cast` works.

### 1.4 Universes

`Type` has levels, inferred by the checker and never written. A `Type` that
mentions `Type` lives one level up. This is the only universe machinery and it
never shows in source.

## 2. Syntax

### 2.1 Grammar

```
program ::= stmt*

stmt    ::= [pub] name = expr ;                           definition
          | [pub] name : expr = expr ;                    definition with declared type
          | [pub] name : expr ;                           forward declaration
          | [pub] extern name : expr ;                    extern
          | pattern = expr ;                              irrefutable binding (inside blocks only)
          | pattern = expr else { branch, ... } ;         binding with exits (inside blocks only)
          | expr ;                                        (inside blocks only)

expr    ::= Type
          | type [Self] ( binder, ... ) { ctor ; ... }    inductive type
          | type [Self] { ctor ; ... }                    inductive type, no parameters
          | function [self] ( binder, ... ) -> expr       function type
          | function [self] ( binder, ... ) -> expr { stmt* }   function
          | function ( pattern, ... ) { stmt* }           lambda, types from context
          | tuple [self] ( binder, ... )                  tuple type (section 2.13)
          | ( expr , expr, ... )                          tuple value
          | expr ( arg, ... )                             application
          | expr . name                                   field path (section 2.10)
          | Ctor { name : expr, ... , .. expr }           record update
          | match expr [as name return expr] { branch, ... }
          | { stmt* }                                     block
          | loop name ( state, ... ) [-> expr] ends { stmt* }   loop (section 2.14)
          | expr op expr                                  machine operator (section 2.12)
          | ( expr )                                      grouping
          | name | Ctor | literal
          | _                                             hole (sections 2.3 and 3.1)

op      ::= + | - | / | < | ==

binder  ::= ( 0 | 1 | * ) name : expr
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

### 2.2 Definitions

`name = expr;` binds a name. It is not recursive: recursion goes through the
self name of a `type` or `function` expression (section 2.4, 2.5). For mutual
recursion, write a forward declaration `g: T;` and define `g` later in the same
file. A forward declaration with no definition in the file is an error:
otherwise it would be an `extern` without the word.

`extern name: T;` declares a name implemented outside the language. If it is
used at runtime, the backend must provide it. If it is used only in erased
positions, nothing is needed: it is an assumption. Postulated types (`u64`,
`Loc`, `Heap`) are `extern` and get their layout from the backend, possibly
zero. An `extern` type is not an inductive type with no constructors: the
checker knows nothing of its values, and a `match` on one is an error.

The types of the externs have to be true together, because the checker
believes them. One shape is always false: an extern whose result is `Empty`.
Taking a `World` does not save it. In an erased position every count is 0, so
a proof may call it on the erased shadow of a token and hold an `Empty`.
A function that never returns is written as a definition with an `unbounded`
loop (`abort` in `effects.lus`), which the checker never erases
(section 2.8).

Top-level names are unrestricted: any definition may mention them any number
of times.

### 2.3 Application and implicit parameters

A call gives its explicit arguments in declaration order. A parameter is
**implicit** when it is marked `0` and its name occurs in the type of a later
parameter or in the result type. Implicit parameters are omitted at the call
and in patterns; the checker infers them by unification with the other
arguments and the expected type. When inference fails, the argument is passed
by name, after the positional ones:

```
length(items)                        // T inferred from items
nth(items, index, in_bounds)         // in_bounds is not mentioned later: positional
get(vector, index, copy, in_bounds: proof)   // in_bounds appears in the result: named
new(heap, 16, T: u64)                // nothing to infer T from
cast(perm, eq, Family: function (cells) { Arr(T, base, cells); })
```

Type formers, meaning `type` expressions and functions whose result is `Type`,
have no implicit parameters: `List(u64)`, `Eq(Nat, a, b)`, `Lt(a, b)`.

Constructors follow the same rule. Their `type`'s parameters are never
written; they come from the expected type: `nil`, never `nil(u64)`. A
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
runs. A runtime unknown never takes that step.

`_` in place of an expression is a hole: the checker finds the value. It
tries unification first. In a runtime position that is all it tries, because
there the value matters and it has to be the only one that fits. In an erased
position any proof will do, so a hole that unification leaves open is decided
as arithmetic when its type allows (section 3.1). A hole that neither fills
is the error "cannot infer", and the program writes the term.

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

Eq = type Eq(0 T: Type, 0 left: T, 0 right: T) {
    refl: Eq(T, left, left);
};

Le = type Le(0 m: Nat, 0 n: Nat) {
    le_refl: Le(m, m);
    le_step(0 k: Nat, 0 rest: Le(m, k)): Le(m, succ(k));
};
```

The checker classifies each parameter as a *parameter* (the same variable in
every constructor's result) or an *index* (varies). Constructor fields may
introduce erased variables for indices, like `k` above.

A type with one constructor is a record; a type with several is a variant; a
type with none (`Empty`) has no values. There is no other construct.

`Self` may appear in a field only in a strictly positive position: as the
type of the field, or as the result of a function type, never as a parameter
of one. `Acc` in the prelude is the one library type with a field of the
second kind. The check is made after type formers are unfolded, so
`Not(Self)` is caught. `Self` inside an argument of another type former
(`List(Self)`, `PointsTo(Self, ...)`) is rejected for now: an `extern` former
has no body to read a polarity from (section 8).

A field's multiplicity is its mark. Taking a value apart with multiplicity `m`
brings each field into scope with `m x mult(field)`. So a `*` field of an owned
value is copyable, and every field of a `*` value is copyable. A `0` field
only appears in types.

Constructor names live in the module namespace. Two types in one module may
not share a constructor name (a qualified form is open, section 8).

### 2.5 Functions

`function self(binders) -> T { body }` is a function with a declared type.
`self` is optional and is the only way to recurse. `function (patterns) { body }`
is a lambda whose parameter types and marks come from the expected type. A
lambda parameter is a name or an irrefutable pattern (section 2.7):
`function ((heap, log), item) { ... }`.
`function (binders) -> T` with no body is a function type.

Named definitions are the same expression bound to a name:

```
add = function add(* a: Nat, * b: Nat) -> Nat {
    match a {
        zero => b,
        succ(a1) => succ(add(a1, b)),
    };
};

Lt = function (0 m: Nat, 0 n: Nat) -> Type {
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

Taking a value apart consumes it. Field multiplicities follow 2.4. Usage
counts are computed per branch and every branch must agree. A `match` with no
branches agrees with any usage. Control never gets past it, so an owned
value still in scope is not lost there: either the scrutinee never returns
(`match abort(world, 1) { }`) or the hypotheses are contradictory and this
code does not run.

Patterns list the explicit fields of a constructor in order; implicit fields
are omitted and may be bound by name (`le_step(rest, k: k)`). Patterns may
nest (`some((value, proof))`): the core sees one level and the
surface expands nesting into chained matches. `_` ignores a field, which is
allowed only when that field is `0` or `*`.

The result type (the "motive") is inferred from the expected type. When the
expected type depends on the scrutinee in a way unification cannot recover,
write `match e as x return T { ... }` where `T` may mention `x`.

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
  name on the left is a constructor when one is in scope, as in any pattern.
- **Binding with exits.** `pattern = e else { branch, ... }; rest` is
  `match e { pattern => { rest }, branch, ... }`. The branches after `else`
  cover the other constructors, and each one is a value of the enclosing
  block: `yes(has_room) = len < cap else { no(_) => grow(heap, vector) };`.

A binding pattern may have a path where it has a name, and that position
rebinds the field (section 2.10):
`(found, same, content.value_perm) = read(loc, content.value_perm, copy);`.

The convention is: a record whose fields are used one at a time is reached by
path, a record that ends here is taken apart with a binding, a real decision
between constructors that both continue is a `match`, and a decision where
one side leaves early is a binding with exits. A one-branch
`match` stays legal, because the binding is defined by it.

### 2.8 Termination

Code ends unless it says otherwise, and only a `loop` can say otherwise. The
core accepts one kind of recursion: structural recursion on an inductive
argument, translated to the recursor. The argument of the recursive call is
a piece of the argument received. Applying a field of function type gives a
piece too: with `acc(below) = fuel;`, the value `below(less)` is a piece of
`fuel`.

Recursion on a measure is built from that, in the prelude and not in the
core. `Acc(n)` says that every chain `n > m1 > m2 > ...` is finite. It has one
constructor, whose field gives an `Acc(m)` for every `m` below `n`, and
`wf_nat` proves `Acc(n)` for every `Nat`. A function that takes
`0 fuel: Acc(m)` and calls itself with `below(less)` recurses structurally on
`fuel`. `Acc` has one constructor and only `0` fields, so rule 5 of 1.3 lets
runtime code take it apart, and nothing of it is left at runtime. The
`decreases` clause of a `loop` (section 2.14) is sugar for exactly this.

Such a function is total, so total code may call it, but the checker cannot
unfold it past the point where it takes an unknown `fuel` apart. Its type is
its specification.

A `function` that calls itself, directly or through a forward declaration,
must do so structurally. Every occurrence of the self name, or of a forward
declared name inside its own cycle, has to be such a call: the name is not a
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
reached.

There was a keyword for this on definitions. The guarantee is only ever
dropped at a loop, and the word on the loop is visible where it happens.
Repeating it on every caller up to `main` said nothing more.

### 2.9 Modules and visibility

A file is a module. `pub` exports a name. On a type, `pub` on the definition
exports the type only (opaque outside: no construction, no `match`); `pub` on
a constructor exports that constructor. An exhaustive `match` needs every
constructor visible, so in practice a module exports all or none.

Private constructors by default is the rule that makes a resource leave a
module only through an exported function that consumes it. Import syntax is
open (section 8); the examples state their dependencies in a comment.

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
(filled, spare) = split(perm, vector.len, len_eq);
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

Nothing here is new to the core. The first path through `v` is the
irrefutable binding `ctor(f1, ..., fn) = v;` with fresh names, a path is one
of those names, and `v` as a whole is `ctor(f1, ..., fn)`. A lambda that
mentions `v.len` captures that field and not `v`. At runtime a path is a
register or a move.

`ctor { field: e, ..., ..v }` builds a new value from `v` with the listed
fields replaced. `..v` is a use of every field that is not listed. A listed
owned field is not touched by it, so it must have been moved out before;
otherwise the old value would be lost. The whole constructor application is
checked at once.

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
extern take_cell: function (0 T: Type, * loc: Loc, 0 stored: T, 1 perm: PointsTo(T, loc, init(stored)))
    -> tuple out (1 got: T, 0 same: Eq(T, out.got, stored), 1 perm: PointsTo(T, loc, uninit));

extern succ_u64: function (* x: u64, 0 no_overflow: Lt(succ(nat(x)), pow2_64))
    -> tuple out (* y: u64, 0 eq: Eq(Nat, nat(out.y), succ(nat(x))));

(found, same, perm) = take_cell(loc, perm);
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
  reading a `*` or `0` field, `result.loc`, as in 2.10.
- **Not a resource.** Anyone can build a tuple. A resource stays a `type`
  with a private constructor (section 4.1); a tuple only carries resources.
- **Layout.** The runtime fields in order. `0` fields are gone, so
  `tuple out (* y: u64, 0 eq: ...)` is one register.

Constructor fields keep the older convention: a later field names an earlier
one bare, `vec(* base: Loc, ..., 1 perm: Arr(T, base, ...))`. A `type`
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
    (item, _, vector) = get(vector, index, copy_u64, in_bounds: _);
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
function name(m1 x1: T1, ..., mn xn: Tn, 0 fuel: Acc(m)) -> R {
    acc(below) = fuel;
    body
}
```

applied to `(e1, ..., en, wf_nat())`, where every call `name(a1, ..., an)` in
`body` is `name(a1, ..., an, below(_))`. `Acc` and `wf_nat` are in the prelude
(section 2.8). An `unbounded` loop is the same without `fuel`, and it is the
one recursion the core takes on trust not to be structural.

## 3. Proofs

A proposition is an inductive type. A proof is a value of it, in an erased
position. Proofs come from five places:

- library lemmas: total definitions, checked like any other code. The prelude
  proves every lemma it states;
- a runtime decision: a function returning `Dec(P)`, whose `yes` branch brings
  an erased proof of `P` into scope and whose `no` branch brings an erased
  refutation. At runtime `Dec` is one tag;
- indices of an indexed type: `match` on the value refines the context;
- an `extern` whose type is a proposition: an assumption about the machine,
  such as `u64_bound`. These are the only unproved statements in a program;
- a hole `_`, for linear arithmetic (section 3.1).

Carrying a proof next to a value is a tuple with a `0` field:
`tuple out (* got: T, 0 same: Eq(T, out.got, stored))`. It erases to just the
value.

Transport is `cast`: `match eq { refl => value }` on an erased `Eq`, allowed by
rule 5 of 1.3, compiling to `value`.

### 3.1 Decided arithmetic

A hole `_` in an erased position (section 2.3) whose expected type is
`Eq(Nat, a, b)`, `Le(a, b)`, `Lt(a, b)` or `Not` of one of these is decided
by the checker instead of being read as a proof:
`mid_ok: Lt(nat(mid), length(items)) = _;`.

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

Atoms are opaque, so a counterexample may give `length(items)` and
`length(cons(item, items))` numbers that no list has. The goal is then true
and outside the fragment: the missing fact is a lemma, and once it is in
scope as a hypothesis the hole closes.

The procedure does not build a term for the core to check: closed `Nat`
values are binary and a unary derivation about `2^64` cannot be written down.
It is part of the trusted checker. It produces no code, like every other
proof.

There is still no SMT solver. Equalities about `List` are proved by lemmas.

## 4. Resources

### 4.1 Private constructors

`PointsTo`, `Arr`, `Block`, `Heap`, `World` and `Vec` are resources. Nothing in their
types says "linear". They are resources because no constructor is reachable:
either the type is `extern` with no constructors, or its constructor is not
exported. Every value of such a type therefore comes out of a function, and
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

Binding `new(heap, cap)` at `*` now needs `*` uses of `heap`, which nothing
provides.

Nothing drops an owned value, so nothing leaks. An allocation returns a
`Block`, the right to free it, and only `free_cell` and `free_arr` consume
one. A `main` that returns has freed every block it allocated, and
`close_heap` has nothing to count. The two ways around that are visible in
the source: an `unbounded` loop that never leaves, and `abort`.

### 4.3 Copyable data

Machine integers and addresses are plain data. Their binders are marked `*`
everywhere: parameters and fields. A `Vec` therefore declares
`* base: Loc, * len: u64, * cap: u64`, and taking a `Vec` apart yields
copyable `base`, `len`, `cap` alongside the owned `perm`.

Specification data (`Nat`, `List` in the prelude) also uses `*` on its data
parameters. Those functions are only ever called in erased positions, where
marks do not matter, and `*` documents that the data is used freely.

`Copy(T)` is an erased extern type with no constructors, instantiated only by
the library (`copy_u64`). It is not a type class; the checker never searches
for it. It exists to gate `read` from memory, which is the one operation that
turns a stored `T` into a copyable one.

### 4.4 Returning a token with a result

Threading tokens means most functions return more than one value. They return
a tuple (section 2.13), and the mark of each field says what the caller may do
with it:

| Returned | Tuple type |
|---|---|
| a token and an owned result that may fail | `tuple (1 heap: Heap, 1 vector: Option(Vec(T, nil)))` |
| an address, the right to free it and its permission | `tuple out (* loc: Loc, 1 block: Block(T, out.loc, 1), 1 perm: PointsTo(T, out.loc, uninit))` |
| a copyable result and a fact about it | `tuple out (* y: u64, 0 eq: Eq(Nat, nat(out.y), succ(nat(x))))` |
| an owned result and a fact about it | `tuple out (1 got: T, 0 same: Eq(T, out.got, stored))` |
| an erased witness and what depends on it | `tuple out (0 region: Region, 1 heap: Heap, 1 pools: Pools(out.region))` |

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
    0 T: Type,
    0 S: Type,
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

## 5. Compilation

After erasing every `0` binder and every erased definition:

- inductives get a fixed layout; a single-constructor type has no tag; `Dec`
  is one tag; a tuple is its runtime fields in order; `0` fields and
  permissions have no representation;
- every `Type` binder is monomorphized. Polymorphic recursion is rejected (a
  definition may not call itself at a structurally larger type), which is what
  makes monomorphization terminate;
- the type of every `1` or `*` binder has a layout once the `Type` arguments
  are known, and it is an error when it does not. Two shapes have none: a
  type that is stuck on an erased value, like `Slot(n)` where `Slot` matches
  on a `0 n: Nat` to choose between two types, and a `Type` that a constructor
  or tuple field binds, like `any(0 T: Type, 1 value: T)`. This is also what
  lets `cast` compile to its argument: `Family(from)` and `Family(to)` have
  the same layout, because a layout cannot depend on an erased value;
- `match` is a jump on the tag;
- a call to the enclosing definition in tail position (section 2.14) is a
  jump. It is the only loop. In a `function` a self call anywhere else is an
  ordinary call and uses the stack. In a `loop` it is an error;
- a `loop` is compiled in place: the state variables are registers, the top
  of the body is a label, and a call to the name moves the new values into
  the registers and jumps. There is no call and no closure. `fuel` is gone;
- a field path is a register or a move. Taking a record apart and putting it
  back produce nothing;
- a lambda becomes a closed top-level function plus a struct of the runtime
  variables it captures, passed by value as the first argument. `0` captures
  vanish. Nothing is allocated. A lambda with no runtime captures is just the
  address of its function;
- a parameter of function type makes the receiving function generic in the
  type of that struct, and it is monomorphized like any `Type` binder. In a
  runtime field or a result, a function type is a code address, so only a
  named function or a lambda with no runtime captures may go there. Anything
  else, a parameter of function type included, is an error and not a lost
  capture (section 8);
- a call through a function value is an indirect call. The optimizer makes it
  direct when it sees the target, as in C. The language does not promise it;
- `*` values are copied bit by bit; owned values are moved. No reference
  counting, no garbage collector: if a function does not return an owned
  value, it passed it to someone who destroyed it;
- an `extern` referenced only in erased positions produces nothing. One
  referenced at runtime is one of three things, and the backend has a fixed
  table that says which:
  - an **instruction**: lowered in place, after monomorphization, so it may
    use the size of `T`. The operators' externs in `machine.lus`, and `at`,
    `read`, `write`, `take_cell`;
  - **nothing**: every runtime argument and result is a permission or a
    token, and the extern only changes what the checker knows. `split`,
    `join`, `cell`, `uncell`, `clear_cell`, and the pool operations. The
    result type cannot tell these from the first kind, since `write` returns
    only a permission and is a store, so the table has to;
  - a **call**: `alloc_arr` is `malloc` with the size in bytes filled in,
    `free_arr` is `free`, `move_arr` is `memmove`, `puts` and `exit` are
    themselves.

  An extern that is not in the table is an external symbol with the C calling
  convention. It receives its runtime arguments and nothing about the erased
  ones, so it cannot depend on the size of a `T`.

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

All of it is `extern` declarations plus definitions. Details are in
`examples/`.

| File | Contents |
|---|---|
| `prelude.lus` | `Unit`, `Empty`, `Not`, `Eq`, `cast`, `cong`, `Option`, `Result`, `Dec`, `Copy`, `Nat`, `Le`, `Lt`, `Acc`, `wf_nat`, `List`, lemmas with proofs |
| `machine.lus` | `u64` with its `Nat` shadow, `nat_inj`, `lt_u64`, `eq_u64`, `succ_u64`, `sub_u64`, `half_u64`, `add_u64` |
| `memory.lus` | `Loc`, `Heap`, `Mem`, `Block`, `PointsTo`, cells, arrays |
| `effects.lus` | `World`, `Str`, `puts`, `open_heap`, `close_heap`, `exit`, `abort` |
| `vec.lus` | `Vec` with `new`, `size`, `get`, `push`, `free`, and its lemmas |
| `pool.lus` | counted sharing: the `Pools` token, `Share`, `open`, `issue`, `close`, `dissolve` |
| `rc.lus` | `Rc` with `rc_new`, `rc_get`, `rc_clone`, `rc_release`, and its lemmas |
| `hello.lus` | a `main` |
| `rc_main.lus` | a `main` that shares a `Vec` through two `Rc` handles |

The `comparison/` folder holds one program, binary search, in C, Rust and
Luminus. The C and Rust files are copied unchanged from Rosetta Code.

The pattern for machine operations is always the same: a proof of "no
overflow" as an erased argument, and a tuple result carrying the equality
with the mathematical operation. Where the proof is not available, a checked
variant returns `Option`.

The pattern for memory is the one of Verus: the address is a copyable runtime
value, the permission is an owned value of no size, and the permission's
type says what the memory holds. Slicing and joining arrays compile to
nothing; only `alloc_arr`, `free_arr`, `move_arr` and `at` produce code.
Allocation returns an `Option`, because `malloc` can fail, and a `Block`
next to the permission, because freeing takes the whole block and a
permission can be cut into parts.

## 7. Decisions

Recorded so the reasoning survives.

| Decision | Reason |
|---|---|
| QTT with multiplicity only on binders | The older design classified types by multiplicity too; that duplicated what binders already say. |
| No `Prop` universe; proofs are `0` values | One concept fewer. What is lost is definitional irrelevance, and it shows where a proof is an argument inside an index: `nth(items, index, in_bounds)` in the result of `get`. Two reads of one index then speak of two proofs. A lemma per such function closes it, `nth_same` in the prelude, and it is proved once. |
| `Type` always erased; monomorphization | No runtime type descriptors. |
| Marks written on signatures only | A signature is what a caller reads, and most have no body. Bindings and erased definitions are inferred by counting; the token rule makes that safe. |
| `extern` is the only postulate | An axiom and an extern with a wrong type are the same risk; one word for the trust boundary. |
| Lemmas are proved, not assumed | An unproved lemma is an axiom in disguise. |
| Copyable scalars via `*` binders | The QTT-native way. `Copy(T)` stays a marker for `read`. |
| Allocation consumes a `Heap` token, separate from `World` | Closes the "resource from nothing" hole; keeps memory libraries independent of effects. |
| No keyword for non-termination on definitions; the loop says `unbounded` | Totality is still the default and dropping it is still visible, at the loop that drops it. Whether a definition may not end follows from that and is inferred. Writing it on every caller up to `main` added nothing. A `function` recurses structurally or not at all. |
| `pub` per name and per constructor, private by default | Resources only leave through exported consumers. |
| One `type` construct, constructor result type optional | Record, variant and empty are the same thing with one, many or no constructors. |
| Implicit iff `0` and mentioned later; type formers explicit | What the checker can find, you do not write; what identifies a type, you always write. |
| Constructors omit type parameters | Otherwise every `nil` needs its type. |
| `;` ends every statement, `,` separates lists | One rule, trivially parsed. |
| Nested patterns as surface sugar | Core stays one level. |
| Literals typed by expectation; `nat(literal)` reduces | Removes the `zero_u64`/`nat_zero` axioms and their casts. |
| `succ_u64` requires `succ(nat(x)) < 2^64` | The earlier `nat(x) < 2^64` was always true and did not prevent overflow. |
| Pattern bindings, with and without `else` | Most nesting came from taking apart types with one constructor. Both forms are defined by `match`, so the core does not grow. |
| The checker decides linear arithmetic; nothing else is automated | Bounds and overflow are most of what machine code proves, and the fragment is decidable: a proof or a counterexample, never a timeout. It lives in the erased layer, so it hides nothing that runs. |
| The arithmetic procedure is trusted, not checked by the core | A unary derivation about `2^64` cannot be written down. |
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
| Freeing takes a `Block` token next to the permission | `split` cuts a permission into parts, and each part has the type of a small block. With the permission alone, `free_arr` accepted one half and the other half still wrote into the freed memory. The token comes from the allocation, says how many cells it has, has no size, and cannot be cut. ATS does the same with `mfree_gc_v`. |
| Allocation returns an `Option` | `malloc` can fail, so an extern that always returns a permission has a false type, and every guarantee rests on the externs being true. A primitive that reports failure also costs nothing over one that stops: stopping is `abort` in the `none` branch, and the reverse cannot be written. |
| No extern returns `Empty`; `abort` is a definition with an `unbounded` loop | In an erased position every count is 0, so a proof could call such an extern on the shadow of a `World`. A definition that may not end is never erased, so its `Empty` only exists where it runs. A `match` with no branches agrees with any usage, which is what lets the owned values in scope stay where they are. |
| What may not end is never erased, as an expression too, and a mention counts like a call | Both gaps gave a closed proof of `Empty`: an `unbounded` loop in a binding with no runtime use was inferred `0` and never ran, and `apply(spin)` mentions `spin` without calling it. |
| `close` in `pool.lus` needs a share outside | A pool closed with none can never be opened again. With a content family that ignores its index that was a function that drops any owned value, and with it went "no leak", "the body ran" for `1 f`, and "a handle cannot be forgotten". |
| The backend's table says which externs are instructions, which are nothing, and which are calls | "One instruction" for `+` and "an extern becomes an external symbol" could not both hold. The kind cannot be read off the type: `write` and `clear_cell` both return one permission, and one is a store. An extern outside the table is a C symbol. |
| Every runtime binder has a layout that erased values cannot change | Without it "inductives get a fixed layout" and "`cast` compiles to its argument" do not follow: a type computed by `match` on an erased `Nat` has two sizes. |
| Pattern unification, plus argument by argument on stuck calls for erased unknowns only | `vec.lus` needs `append(left, right)` solved against a known `append`, and two checkers would disagree on it. The extra step can pick one solution among several, which is harmless where nothing runs and is never done where something does. |
| `nat_inj` is assumed, and `Not(Eq(u64, a, b))` is read as numbers | It is true of the machine and cannot be proved, since `u64` and `nat` are extern. Without it the `no` branch of `==` tells the arithmetic nothing. |
| `Self` is rejected inside an argument of another type former | An `extern` former has no body to read a polarity from. With `Share(region, ...)` it would also let a pool hold its own last share, which strands its content. The cost is that rose trees wait (section 8). |
| Field paths, with usage counted per path | Taking a record apart and building it again to touch one field was most of the text in `vec.lus`. A record is its fields, so ownership splits by field. It is defined by the irrefutable binding and the constructor, and it closes a gap: record update did not say where a replaced owned field went. |

## 8. Open

- `push` as typed cannot be total: when `nat(len)` is `2^64 - 1` there is no
  room for one more element, and growing allocates, which can fail. It needs
  a result that can fail and hands `item` back, a `Result` like the one of
  `rc_new`. `grow_push` is declared and not written for this reason, so
  `vec.lus` does not check yet (section 2.2); `pop` and a `free_all` for
  copyable elements are not written either.
- Import syntax between modules.
- Qualified constructor names (`Option.none`) when two types share one.
- `decreases` on a `function`. Today only a `loop` has it; a function takes
  `0 fuel: Acc(m)` by hand. Lexicographic measures are in the same place.
- A loop call that names only what changed, `search(upper: mid, upper_ok: _, ..)`,
  with the rest taken from the variables of the same name. Wait for
  `grow_push`, `pop` and `free_all` to show how much state a call repeats.
- A guaranteed jump for a tail call to another function. Lexers and
  interpreters are state machines, and today only the enclosing definition
  is promised.
- Owned types of zero size. A record whose fields are all `0` or of zero size
  already has an empty layout (section 5), like `Cells` in `rc.lus`. What is
  missing is the judgment that says so. With it such a `type` could have
  several constructors, be matched only where one constructor unifies
  (rule 5 of 1.3 extended from `0` values to owned ones), and a total
  function whose result has zero size, and which reaches no extern that is an
  instruction or a call, would produce no code. Without it there is no
  user-defined permission with a choice in it, so no linked list and no
  tree. ATS has `dataview` and `prfun` for this, Verus has `tracked` and
  `proof fn`.
  The same judgment is what `pool_new` should ask of its content: the pool
  operations compile to nothing, which is wrong for a content with a size,
  and nothing rejects `pool_new(pools, 42, ...)` today.
- `Self` inside an argument of another type former. A nested type such as a
  rose tree needs the polarity of `List`, which can be read from its body. A
  linked structure needs `PointsTo(Self, ...)`, and an `extern` former has no
  body, so its polarity would have to be declared.
- A way for a program to say that its own extern is an instruction or
  nothing. Today that is the backend's table (section 5) and covers the
  library only.
- A misspelled constructor in a pattern is a variable, because constructors
  and variables are told apart by scope (section 2.7). For an owned field the
  usage count catches it. For a `*` or `0` field it is a silent catch-all.
  A lexical class for constructors would fix it and rename every one of them.
- Copying inside generic code. `some(1 value: T)` at `T = u64` gives a `u64`
  that may be used once. `read` is the only operation that turns an owned `T`
  into a copyable one, and it needs a cell. A `Copy(T)`-gated extern that
  does it in place would cost nothing at runtime.
- Field paths through a permission: `perm.next` as the permission over one
  field of a record in memory, and `loc.next` as its address. Today reading
  one field means `read` or `take_cell` of the whole record, which is the one
  place where the design costs instructions. It needs the item above, a
  typed `Loc(T)` so that `loc.next` knows the record, and one fact the
  checker does not have today: a record occupies the cells of its fields.
- Whether record update stays. `v.field = e;` followed by `v` says the same.
- Full motive syntax for `match` when indices must be bound explicitly.
- A lint for `*` on a field whose type is a resource.
- A decision procedure for `List` equalities.
- `/` by something other than the literal `2`, and `*`. Both need `div` and
  `mul` as `Nat` functions, and the arithmetic only stays decidable when one
  side is a literal. `*` also has to be told apart from the multiplicity mark.
- Integer widths other than `u64`, and which operators they share.
- Tuple fields without a name when nothing mentions them,
  `tuple (1 Heap, 1 Vec(T, nil))`: less noise, two spellings of one type.
- Whether `()` replaces `Unit`.
- Storing a capturing lambda in a field, or returning one from a runtime
  function. Both need a way to name the type of its captures. Today a
  function type outside a parameter position is a code address, which fits
  named functions and lambdas without runtime captures, and anything else
  there is an error (section 5). When the captures are
  only known at runtime the program allocates them by hand.
- Borrowing: expressible as rank-2 polymorphism over an erased region. It is
  a library; until then reading is consume-and-return.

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

Systems the externs come from:

- Lattuada et al., *Verus: Verifying Rust Programs using Linear Ghost Types*,
  OOPSLA 2023. `PointsTo`, zero-cost linear ghost permissions.
- Xi, ATS. Views `T@L`, `array_v` as iterated separating conjunction.
- Protzenko et al., *Verified Low-Level Programming Embedded in F\**,
  ICFP 2017. Specifications erased at extraction.
- Austral. Consumption rules and token sequencing without GC.
- Clean. `World` as uniqueness token.
