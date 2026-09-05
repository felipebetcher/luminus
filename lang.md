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

### 1.2 Where marks are written and where they are inferred

Marks are written exactly where there is no body to count uses in: function
types, constructor fields, `extern` declarations. Everywhere a body exists the
checker infers the smallest mark that works:

- **Bindings** (`x = e;`, at top level or in a block) carry no mark. Zero
  runtime uses of `x` gives `0`, exactly one in every branch gives `1`,
  anything else gives `*`. This is safe because every resource is created by
  consuming a token (section 4.2): an unused resource binding leaves that
  token unconsumed, and that is reported.
- **Erased definitions** are inferred. The checker tries a definition's body in
  runtime mode. If it fails only because of erased-mode operations (matching an
  erased value, calling an erased definition), it checks the body in erased
  mode and marks the definition erased. An erased definition can only be
  referenced from erased positions; a runtime use is reported at the use.
  Everything that passes in runtime mode also passes in erased mode, so the
  result is deterministic.
- **Lambdas** and **pattern variables** inherit marks from the expected type
  and from the constructor.

`partial` is not inferred (section 2.8).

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

stmt    ::= [pub] [partial] name = expr ;                 definition
          | [pub] [partial] name : expr = expr ;          definition with declared type
          | [pub] name : expr ;                           forward declaration
          | [pub] extern name : expr ;                    extern
          | expr ;                                        (inside blocks only)

expr    ::= Type
          | type [Self] ( binder, ... ) { ctor ; ... }    inductive type
          | type [Self] { ctor ; ... }                    inductive type, no parameters
          | function [self] ( binder, ... ) -> expr       function type
          | function [self] ( binder, ... ) -> expr { stmt* }   function
          | function ( name, ... ) { stmt* }              lambda, types from context
          | expr ( arg, ... )                             application
          | expr . name                                   field read
          | Ctor { name : expr, ... , .. expr }           record update
          | match expr [as name return expr] { branch, ... }
          | { stmt* }                                     block
          | name | Ctor | _ | literal

binder  ::= ( 0 | 1 | * ) name : expr
ctor    ::= Ctor [ ( binder, ... ) ] [ : expr ]
arg     ::= expr | name : expr
branch  ::= pattern => expr
pattern ::= Ctor [ ( pattern, ... ) ] | name | _
```

Punctuation: `;` ends a statement, including a definition whose body ends in
`}`. `,` separates items of a list (parameters, arguments, constructors'
fields, match branches); a trailing `,` is allowed. The value of a block is its
last statement.

Things that do not exist: `&`, `?`, `return`, `if`, loops, operators,
implicit destructors, implicit copies, unwinding, type classes with instance
search.

### 2.2 Definitions

`name = expr;` binds a name. It is not recursive: recursion goes through the
self name of a `type` or `function` expression (section 2.4, 2.5). For mutual
recursion, write a forward declaration `g: T;` and define `g` later in the same
file.

`extern name: T;` declares a name implemented outside the language. If it is
used at runtime, the backend must provide it. If it is used only in erased
positions, nothing is needed: it is an assumption. Postulated types (`u64`,
`Loc`, `Heap`) are `extern` and get their layout from the backend, possibly
zero.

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

`_` in an argument asks for inference of that position.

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

A field's multiplicity is its mark. Taking a value apart with multiplicity `m`
brings each field into scope with `m x mult(field)`. So a `*` field of an owned
value is copyable, and every field of a `*` value is copyable. A `0` field
only appears in types.

Constructor names live in the module namespace. Two types in one module may
not share a constructor name (a qualified form is open, section 8).

### 2.5 Functions

`function self(binders) -> T { body }` is a function with a declared type.
`self` is optional and is the only way to recurse. `function (names) { body }`
is a lambda whose parameter types and marks come from the expected type.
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

A lambda that captures an owned variable counts as one use of it; passing that
lambda where a `*` is expected scales the count and fails.

### 2.6 `match`

`match` is the dependent eliminator. In each branch the indices of the
scrutinee's type are unified with the constructor's result type, and the
equalities that produces are applied to the whole context (Agda style, with
the K rule). A branch whose constructor cannot unify is omitted, and a `match`
with no branches is allowed when no constructor fits (`match absurd { }`).

Taking a value apart consumes it. Field multiplicities follow 2.4. Usage
counts are computed per branch and every branch must agree.

Patterns list the explicit fields of a constructor in order; implicit fields
are omitted and may be bound by name (`le_step(rest, k: k)`). Patterns may
nest (`pair(exists(value, proof), perm)`): the core sees one level and the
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

### 2.8 Termination and `partial`

A definition that appears in types or that the checker unfolds must be total:
structural recursion on an inductive argument (translated to the recursor), or
well-founded recursion on a measure with a proof of decrease (syntax still
open, section 8).

`partial` is written explicitly. A `partial` definition runs but is opaque:
never unfolded, not allowed in types, not callable from a total definition,
never erased. It is not inferred, unlike erasure, because totality is a
guarantee every runtime function has by default; inferring `partial` when the
termination check fails would drop that guarantee silently.

### 2.9 Modules and visibility

A file is a module. `pub` exports a name. On a type, `pub` on the definition
exports the type only (opaque outside: no construction, no `match`); `pub` on
a constructor exports that constructor. An exhaustive `match` needs every
constructor visible, so in practice a module exports all or none.

Private constructors by default is the rule that makes a resource leave a
module only through an exported function that consumes it. Import syntax is
open (section 8); the examples state their dependencies in a comment.

### 2.10 Records: field read and update

For a type with one constructor, `v.field` reads a field marked `*` or `0`
without consuming `v`. It is sugar for taking `v` apart and rebuilding it
unchanged. An owned field cannot be read this way; take the value apart with
`match`.

`ctor { field: e, ..., ..v }` builds a new value from `v` with the listed
fields replaced and consumes `v`. The whole constructor application is checked
at once, which is what allows replacing fields that other fields depend on.

### 2.11 Literals

Decimal literals are typed by the expected type: `Nat` (sugar for a `succ`
chain) or `u64`. String literals have type `Str`. A literal has no free
variables, so it is usable at `*`.

The checker knows one fact about `nat` from `machine.lus`: on a `u64` literal
it reduces to the same literal as a `Nat`, so `nat(1)` and `succ(zero)` are
definitionally equal.

## 3. Proofs

A proposition is an inductive type. A proof is a value of it, in an erased
position. Proofs come from four places:

- library lemmas: total definitions, checked like any other code. The prelude
  proves every lemma it states;
- a runtime decision: a function returning `Dec(P)`, whose `yes` branch brings
  an erased proof of `P` into scope and whose `no` branch brings an erased
  refutation. At runtime `Dec` is one tag;
- indices of an indexed type: `match` on the value refines the context;
- an `extern` whose type is a proposition: an assumption about the machine,
  such as `u64_bound`. These are the only unproved statements in a program.

Carrying a proof next to a value uses `Exists` (copyable value) or `Refined`
(owned value); both erase to just the value. See `examples/prelude.lus`.

Transport is `cast`: `match eq { refl => value }` on an erased `Eq`, allowed by
rule 5 of 1.3, compiling to `value`.

There is no SMT solver and no built-in decision procedure. Equalities such as
`len + 1 = 1 + len` are proved by lemmas. A decision procedure for `Nat` and
`List` equalities would be a checker extension that removes lemmas from the
source, not code from the binary.

## 4. Resources

### 4.1 Private constructors

`PointsTo`, `Arr`, `Heap`, `World` and `Vec` are resources. Nothing in their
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

### 4.4 Pairs come in four flavors

A pair type fixes the multiplicity of its fields, so the prelude has:

| Type | first | second | Used for |
|---|---|---|---|
| `Pair(A, B)` | owned | owned | returning a token with a result |
| `Sigma(T, Rest)` | `*` | owned, depends on first | an address plus its permission |
| `Exists(T, Pred)` | `*` | `0`, depends on first | a copyable result plus a fact about it |
| `Refined(T, Pred)` | owned | `0`, depends on first | an owned result plus a fact about it |

`Exists` and `Refined` erase to just the value.

## 5. Compilation

After erasing every `0` binder and every erased definition:

- inductives get a fixed layout; a single-constructor type has no tag; `Dec`
  is one tag; `Exists`, `Refined` and permissions have no representation;
- every `Type` binder is monomorphized. Polymorphic recursion is rejected (a
  definition may not call itself at a structurally larger type), which is what
  makes monomorphization terminate;
- `match` is a jump on the tag;
- a tail call to the enclosing definition is a jump. It is the only loop;
- `*` values are copied bit by bit; owned values are moved. No reference
  counting, no garbage collector: if a function does not return an owned
  value, it passed it to someone who destroyed it;
- an `extern` referenced at runtime becomes an external symbol; one referenced
  only in erased positions produces nothing.

Erasure is sound because a function over an erased argument is constant in it
(the non-interference theorem of Theocharis and Brady). That is what makes
proofs free.

## 6. System library

All of it is `extern` declarations plus definitions. Details are in
`examples/`.

| File | Contents |
|---|---|
| `prelude.lus` | `Unit`, `Empty`, `Not`, `Eq`, `cast`, `cong`, the four pairs, `Option`, `Dec`, `Copy`, `Nat`, `Le`, `Lt`, `List`, lemmas with proofs |
| `machine.lus` | `u64` with its `Nat` shadow, `lt_u64`, `succ_u64`, `add_u64` |
| `memory.lus` | `Loc`, `Heap`, `Mem`, `PointsTo`, cells, arrays |
| `effects.lus` | `World`, `Str`, `puts`, `open_heap`, `close_heap` |
| `vec.lus` | `Vec` with `new`, `get`, `push`, `free`, and its lemmas |
| `hello.lus` | a `main` |

The pattern for machine operations is always the same: a proof of "no
overflow" as an erased argument, and an `Exists` result carrying the equality
with the mathematical operation. Where the proof is not available, a checked
variant returns `Option`.

The pattern for memory is the one of Verus: the address is a copyable runtime
value, the permission is an owned erased-size value, and the permission's
type says what the memory holds. Slicing and joining arrays compile to
nothing; only `alloc_arr`, `free_arr`, `move_arr` and `at` produce code.

## 7. Decisions

Recorded so the reasoning survives.

| Decision | Reason |
|---|---|
| QTT with multiplicity only on binders | The older design classified types by multiplicity too; that duplicated what binders already say. |
| No `Prop` universe; proofs are `0` values | One concept fewer. Definitional irrelevance was only needed for proofs used as indices, which the library avoids. |
| `Type` always erased; monomorphization | No runtime type descriptors. |
| Marks written only where there is no body | Bindings and erased definitions are inferred by counting; the token rule makes that safe. |
| `extern` is the only postulate | An axiom and an extern with a wrong type are the same risk; one word for the trust boundary. |
| Lemmas are proved, not assumed | An unproved lemma is an axiom in disguise. |
| Copyable scalars via `*` binders | The QTT-native way. `Copy(T)` stays a marker for `read`. |
| Allocation consumes a `Heap` token, separate from `World` | Closes the "resource from nothing" hole; keeps memory libraries independent of effects. |
| `partial` explicit | Totality is a default guarantee; dropping it must be visible. |
| `pub` per name and per constructor, private by default | Resources only leave through exported consumers. |
| One `type` construct, constructor result type optional | Record, variant and empty are the same thing with one, many or no constructors. |
| Implicit iff `0` and mentioned later; type formers explicit | What the checker can find, you do not write; what identifies a type, you always write. |
| Constructors omit type parameters | Otherwise every `nil` needs its type. |
| `;` ends every statement, `,` separates lists | One rule, trivially parsed. |
| Nested patterns as surface sugar | Core stays one level. |
| Literals typed by expectation; `nat(literal)` reduces | Removes the `zero_u64`/`nat_zero` axioms and their casts. |
| `succ_u64` requires `succ(nat(x)) < 2^64` | The earlier `nat(x) < 2^64` was always true and did not prevent overflow. |

## 8. Open

- `push` as typed cannot be total: when `nat(len)` is `2^64 - 1` there is no
  room for one more element. It needs either a precondition
  `Lt(succ(length(items)), pow2_64)` or a result that can fail. `grow_push` is
  declared and not written for this reason; `pop` and a `free_all` for
  copyable elements are not written either.
- Import syntax between modules.
- Qualified constructor names (`Option.none`) when two types share one.
- Syntax for well-founded recursion measures.
- Full motive syntax for `match` when indices must be bound explicitly.
- Whether `close_heap` should demand that everything was freed (today a leak
  is allowed; it is not unsafe).
- A lint for `*` on a field whose type is a resource.
- A decision procedure for `Nat` and `List` equalities.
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

Systems the externs come from:

- Lattuada et al., *Verus: Verifying Rust Programs using Linear Ghost Types*,
  OOPSLA 2023. `PointsTo`, zero-cost linear ghost permissions.
- Xi, ATS. Views `T@L`, `array_v` as iterated separating conjunction.
- Protzenko et al., *Verified Low-Level Programming Embedded in F\**,
  ICFP 2017. Specifications erased at extraction.
- Austral. Consumption rules and token sequencing without GC.
- Clean. `World` as uniqueness token.
