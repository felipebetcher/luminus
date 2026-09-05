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
- **Postulates**: everything that touches the machine (memory, effects, machine
  integers) enters as a name with a type and no body, implemented in C or by
  the backend. The checker does not know what a pointer is. It knows that
  `PointsTo` is a value that must be used exactly once and that `write`
  requires a `PointsTo` in state `uninit`. This is the design of Verus (linear
  ghost permissions) and ATS (views): memory is a library, not theory.

Consequence: arrays, heaps, borrowing and machine integers can change without
touching the checker.

## 1. Core theory

### 1.1 Multiplicities

Every binder carries a multiplicity. The word "binder" means any place a name
gets introduced: a function parameter, a constructor field, a block binding.

| Mark | Name | Meaning |
|---|---|---|
| `0` | erased | Exists only for the checker. Never present at runtime. |
| none | owned | Used exactly once at runtime. The default. |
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
name must stay at 0. There is one error message for everything the older
"consumption rules" used to list (not consumed, consumed twice, branches
disagree, consumed in a loop): "usage of `name` does not match its binder".

### 1.2 Rules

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
3. **Types are erased.** Every binder of type `Type` is `0`, written or not.
   No type descriptors at runtime, no `match` on a `Type`. Generic code is
   compiled by monomorphization (section 5). A function may return a `Type`;
   it is then only usable in type positions.
4. **Proofs are ordinary erased values.** There is no separate universe of
   propositions. A proposition is an inductive type; a proof is a value of
   it, always bound with `0`. What makes a proof cost nothing is erasure, not
   a universe. The `Type`-with-`0` approach is the one Idris 2 uses.
5. **Matching on erased data.** In an erased position (a type, a `0`
   argument, an erased definition) any `match` is allowed. In a runtime
   position a `match` on an erased value is allowed only when its type has at
   most one constructor and all of that constructor's fields are `0` (a
   subsingleton). Such a match has one branch, binds nothing at runtime, and
   compiles to the branch body. `Eq` is the main example; it is how `cast`
   works.

### 1.3 Universes

`Type` has levels, inferred by the checker and never written. A `Type` that
mentions `Type` lives one level up. This is the only universe machinery and it
never shows in source.

## 2. Syntax

### 2.1 Grammar

```
program ::= def*

def     ::= [pub] [0 | partial] name : expr = expr ;         definition
          | [pub] [0] name : expr ;                           postulate
          | [pub] enum Name(binder, ...) : expr { ctor, ... } inductive type
ctor    ::= [pub] Ctor(binder, ...) : Name(expr, ...)
binder  ::= [0 | *] name : expr                               no mark = owned

expr    ::= Type
          | fn(binder, ...) -> expr                            function type
          | fn(name, ...) { expr }                             function value
          | expr(expr, ...)                                    application
          | match expr [as name return expr] { branch, ... }
          | { [0 | *] name = expr ; ... ; expr }               block
          | name | Ctor | _ | literal
branch  ::= pattern => expr
pattern ::= Ctor(pattern, ...) | name | _
```

Things that do not exist: field access (`v.f`), record update, `&`, named
or implicit arguments, `?`, `return`, `if`, loops, `struct`, operators,
implicit destructors, implicit copies, unwinding, type classes with instance
search.

### 2.2 Application

A call gives every argument, in declaration order. `_` asks the checker to
infer that argument by unification; failure is an error naming the parameter.
This is the only inference in the core.

One exception: **constructors do not take the enum's parameters.** They come
from the expected type. `nil` is written `nil`, never `nil(T)`. This is
decidable locally because a constructor always appears where a type is
expected (an argument, a field, an annotated block binding). When there is no
expected type, annotate: `xs : List(u64) = cons(1, nil);`.

Omitting `0` arguments at call sites is a surface convenience that may be
added later; the core receives complete applications, as the Idris 2
elaborator does.

### 2.3 Inductive types

One construct. A record is an `enum` with one constructor. Each constructor
declares its full return type; the checker classifies each enum parameter as
a *parameter* (the same variable in every constructor's return type) or an
*index* (varies). Constructor binders may introduce new erased variables for
indices:

```
enum Nat: Type { zero: Nat, succ(pred: Nat): Nat }
enum Eq(0 T: Type, 0 left: T, 0 right: T): Type { refl: Eq(T, left, left) }
enum Le(0 m: Nat, 0 n: Nat): Type {
  le_refl: Le(m, m),
  le_step(0 k: Nat, 0 rest: Le(m, k)): Le(m, succ(k))
}
```

A field's multiplicity is the binder's mark in the constructor. Taking a value
apart with multiplicity `m` brings each field into scope with
`m x mult(field)`. So a `*` field of an owned value is copyable, and every
field of a `*` value is copyable. A `0` field only appears in types.

An enum with no constructors (`Empty`) is allowed.

### 2.4 `match`

`match` is the dependent eliminator. In each branch the indices of the
scrutinee's type are unified with the constructor's return type, and the
equalities that produces are applied to the whole context (Agda style, with
the K rule). A branch whose constructor cannot unify is omitted, and a `match`
with no branches is allowed when no constructor fits (`match absurd { }`).

Taking a value apart consumes it. Field multiplicities follow 2.3. Usage
counts are computed per branch and every branch must agree.

Patterns may nest (`pair(exists(value, proof), perm)`). The core only sees one
level; the surface expands nesting into chained matches. `_` in a pattern
ignores a field, which is allowed only when that field is `0` or `*`.

The result type (the "motive") is inferred from the expected type. When the
expected type depends on the scrutinee in a way unification cannot recover,
write `match e as x return T { ... }` where `T` may mention `x`.

### 2.5 Blocks

`{ x = e; rest }` binds `x` for `rest`. The binding is transparent: the
checker may unfold it. It is not recursive. Repeating a name is a rebind,
which is how an owned value is "mutated": `world = puts(world, text);`.
Evaluation order is textual order. This is the only sequencing construct.

A block binding may carry a mark. `0 x = e;` checks `e` as erased.
`* x = e;` requires every free variable of `e` to be usable at `*`; this is
what makes `* offset = at(T, base, index);` legal when `base` and `index` are
copyable, and `* v = new(...)` illegal because `new` consumes a `Heap`.

A function value `fn(x, ...) { body }` takes the multiplicities of its
parameters from the expected function type. A local function that captures an
owned variable counts as one use of it; passing that function to a `*` binder
would scale the count and fail.

### 2.6 Definitions and postulates

- `name : T = e;` defines `name`. The name is in scope inside its own body;
  this is the only form of recursion. For mutual recursion, declare the
  signature first (`g : T;`) and define it later in the same file.
- `name : T;` with no definition later in the file is a **postulate**. A
  postulate marked `0` is an axiom: it is only ever used in erased positions
  and needs no implementation. A postulate not marked `0` is an `extern`
  implemented in C or by the backend. A postulated `Type` (`u64`, `Loc`,
  `Heap`) gets its layout from the backend.
- Top-level names are unrestricted: any definition may mention them any
  number of times.

### 2.7 Erased definitions

`0 name : T = e;` is a definition that lives entirely in the erased world.
Its body is checked as erased: every binder in it is treated as `0`, it may
`match` on erased data freely, and it may call other erased definitions. It
can only be referenced from erased positions. It must be total.

This is how specification functions are written (`contents`, `shape`,
`length`, `nth` in the examples). It is the `spec fn` of Verus and `GTot` of
F\*.

### 2.8 Termination and `partial`

A definition that appears in types or that the checker unfolds must be total:
structural recursion on an inductive argument (translated to the recursor), or
well-founded recursion on a measure with a proof of decrease (syntax still
open, section 8).

`partial` is written explicitly. A `partial` definition runs but is opaque:
never unfolded, not allowed in types, not callable from a total definition,
not combinable with `0`. Explicit rather than inferred because a definition
silently becoming opaque would break proofs that unfold it without any change
at the point of breakage.

### 2.9 Modules and visibility

A file is a module. `pub` exports a name. On an `enum`, `pub` on the type
exports the type only (opaque outside: no construction, no `match`); `pub` on
a constructor exports that constructor. An exhaustive `match` needs every
constructor visible, so in practice a module exports all or none.

Private constructors by default is the rule that makes a resource leave a
module only through an exported function that consumes it. Import syntax is
open (section 8); the examples state their dependencies in a comment.

### 2.10 Literals

Decimal literals are typed by the expected type: `Nat` (sugar for a `succ`
chain) or `u64`. String literals have type `Str`. A literal has no free
variables, so it is usable at `*`.

The checker knows one fact about `nat` from `machine.lus`: on a `u64` literal
it reduces to the same literal as a `Nat`, so `nat(1)` and `succ(zero)` are
definitionally equal.

## 3. Proofs

A proposition is an inductive type. A proof is a value of it, bound with `0`.
Proofs come from four places:

- library lemmas (total definitions, or axioms written `0 name : T;`);
- a runtime decision: a function returning `Dec(P)`, whose `yes` branch brings
  an erased proof of `P` into scope and whose `no` branch brings an erased
  refutation. At runtime `Dec` is one tag;
- indices of an indexed type: `match` on the value refines the context;
- `_`, when unification can fill it.

Carrying a proof next to a value uses `Exists` (copyable value) or `Refined`
(owned value); both erase to just the value. See `examples/prelude.lus`.

Transport is `cast`: `match eq { refl => value }` on an erased `Eq`, allowed by
rule 5 of 1.2, compiling to `value`.

There is no SMT solver and no built-in decision procedure. Equalities such as
`len + 1 = 1 + len` are proved by lemmas. A decision procedure for `Nat` and
`List` equalities would be a checker extension that removes lemmas from the
source, not code from the binary.

## 4. Resources

### 4.1 Private constructors

`PointsTo`, `Arr`, `Heap`, `World` and `Vec` are resources. Nothing in their
types says "linear". They are resources because no constructor is reachable:
either the type is postulated with no constructors, or its `enum` is not
exported. Every value of such a type therefore comes out of a function, and
lands in a binder that the function's type controls.

Marking a resource field `*` by mistake is not unsound: the constructor then
demands `*` uses of a value that only exists at `1`, so the struct can never
be built. The error shows at the construction site rather than the
declaration. A lint at the declaration is possible later.

### 4.2 Tokens

The remaining hole is a function that returns a resource while consuming
nothing linear. `* v = new(cap)` would be legal, since `cap` is copyable, and
`v` could then be freed twice. So **every function that creates a resource
consumes a linear token**:

- `World` is the token for effects. `main` receives one and returns one.
  Sequencing comes from the data dependency; there is no monad.
- `Heap` is the token for memory. `main` obtains one from `World` with
  `open_heap` and gives it back with `close_heap`. Allocation and freeing
  consume and return a `Heap`, so a data-structure library depends on `Heap`
  and not on effects.

A `* v = new(heap, cap)` now needs `* heap`, which nothing provides.

### 4.3 Copyable data

Machine integers and addresses are plain data. Their binders are marked `*`
everywhere: parameters, fields, block bindings. A `Vec` therefore declares
`* base: Loc, * len: u64, * cap: u64`, and taking a `Vec` apart yields
copyable `base`, `len`, `cap` alongside the owned `perm`.

`Copy(T)` is an erased marker with no constructors, instantiated only by the
library (`copy_u64`). It is not a type class; the checker never searches for
it. It exists to gate `read` from memory, which is the one operation that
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

- inductives get a fixed layout; a single-constructor enum has no tag; `Dec`
  is one tag; `Exists`, `Refined` and permissions have no representation;
- every `Type` binder is monomorphized. Polymorphic recursion is rejected (a
  definition may not call itself at a structurally larger type), which is what
  makes monomorphization terminate;
- `match` is a jump on the tag;
- a tail call to the enclosing definition is a jump. It is the only loop;
- `*` values are copied bit by bit; owned values are moved. No reference
  counting, no garbage collector: if a function does not return an owned
  value, it passed it to someone who destroyed it.

Erasure is sound because a function over an erased argument is constant in it
(the non-interference theorem of Theocharis and Brady). That is what makes
proofs free.

## 6. System library

All of it is postulates plus a few definitions. Details are in `examples/`.

| File | Contents |
|---|---|
| `prelude.lus` | `Unit`, `Empty`, `Not`, `Eq`, `cast`, the four pairs, `Option`, `Dec`, `Copy`, `Nat`, `List`, `Le`, `Lt`, lemmas |
| `machine.lus` | `u64` with its `Nat` shadow, `lt_u64`, `succ_u64`, `add_u64` |
| `memory.lus` | `Loc`, `Heap`, `Mem`, `PointsTo`, cells, arrays |
| `effects.lus` | `World`, `Str`, `puts`, `open_heap`, `close_heap` |
| `vec.lus` | `Vec` with `new`, `get`, `push`, `free` |
| `hello.lus` | a `main` |

The pattern for machine operations is always the same: a proof of "no
overflow" as an erased argument, and an `Exists` result carrying the equality
with the mathematical operation. Where the proof is not available, a checked
variant returns `Option` or a wrapping variant documents its behavior.

The pattern for memory is the one of Verus: the address is a copyable runtime
value, the permission is an owned erased-size value, and the permission's
type says what the memory holds. Slicing and joining arrays compile to
nothing; only `alloc_arr`, `free_arr`, `move_arr` and `at` produce code.

## 7. Decisions

Recorded so the reasoning survives.

| Decision | Reason |
|---|---|
| QTT with multiplicity only on binders | The older design classified types by multiplicity too; that duplicated what binders already say. |
| No `Prop` universe; proofs are `0` values | One concept fewer. Definitional irrelevance was only needed for proofs used as indices, which the library avoids. The `Acc` question disappears. |
| `Type` always erased; monomorphization | No runtime type descriptors. |
| Copyable scalars via `*` binders | The QTT-native way. `Copy(T)` stays a marker for `read`. |
| Allocation consumes a `Heap` token, separate from `World` | Closes the "resource from nothing" hole; keeps memory libraries independent of effects. |
| `partial` explicit | Silent opacity would break proofs without a visible cause. |
| `pub` per name and per constructor, private by default | Resources only leave through exported consumers. |
| Constructors omit enum parameters | Otherwise every `nil` needs its type. The only exception to complete application. |
| Nested patterns as surface sugar | Core stays one level. |
| Erased definitions `0 name : T = e;` | Specification functions must inspect erased data. |
| Marked block bindings `0 x = e;`, `* x = e;` | Local proofs and copyable intermediates need them. |
| Literals typed by expectation; `nat(literal)` reduces | Removes the `zero_u64`/`nat_zero` axioms and their casts. |
| `succ_u64` requires `succ(nat(x)) < 2^64` | The earlier `nat(x) < 2^64` was always true and did not prevent overflow. |

## 8. Open

- `grow_push` for `Vec` is still elided; `pop` and a `free_all` for copyable
  elements are not written.
- Import syntax between modules.
- Syntax for well-founded recursion measures.
- Full motive syntax for `match` when indices must be bound explicitly.
- Whether `close_heap` should demand that everything was freed (today a leak
  is allowed; it is not unsafe).
- A lint for `*` on a field whose type is a resource.
- A decision procedure for `Nat` and `List` equalities.
- Borrowing: expressible as rank-2 polymorphism over an erased region
  (`borrow : fn(x: T, body: fn(0 R: Type, ref: Ref(T, R)) -> B) -> Pair(B, T)`).
  It is a library; until then reading is consume-and-return.

## 9. References

Theory the core follows:

- Atkey, *The Syntax and Semantics of Quantitative Type Theory*, LICS 2018.
  Semiring on binders; types in the erased fragment.
- McBride, *I Got Plenty o' Nuttin'*, 2016. Origin of `{0, 1, w}`.
- Brady, *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021.
  QTT as the core of a real language; resources without linear types.
- Theocharis and Brady, *Type Theory With Erasure*, 2026. Erased universe,
  match on erased data only in erased positions, non-interference theorem.

Systems the postulates come from:

- Lattuada et al., *Verus: Verifying Rust Programs using Linear Ghost Types*,
  OOPSLA 2023. `PointsTo`, zero-cost linear ghost permissions.
- Xi, ATS. Views `T@L`, `array_v` as iterated separating conjunction.
- Protzenko et al., *Verified Low-Level Programming Embedded in F\**,
  ICFP 2017. Specifications erased at extraction.
- Austral. Consumption rules and token sequencing without GC.
- Clean. `World` as uniqueness token.
