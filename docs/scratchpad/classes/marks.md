# Marks on types

## The decision

A multiplicity is a property of a type, not of a binder. Every type has one
of the three: `0`, `1` or `*`. A variable has the multiplicity of its type.
A mark is written as a prefix of a type expression, and it is written only
where the type does not already say it.

Today (`lang.md` 1.1) the mark sits on every runtime binder and repeats
what the type says: a `u64` is `*` everywhere, a `Heap` is `1` everywhere.
The repetition is what forces `Copy(T)`, `Many` and `to_many`: a generic
`Option` cannot know what `T` is and marks `some(1 value: T)` to be safe.

The three multiplicities keep their meaning. `0` is what is not in the
program that runs. `1` is a value that is moved: consumed exactly once. `*`
is a value that is copied: used any number of times. Only the place where
they are written changes.

## Rules

### R1. Every type has a class

The class of a type is its multiplicity. It comes from one of:

- **A declaration.** A declared type or former writes its class in the
  place of `Type`: `extern u64: * Type`, `extern Heap: 1 Type`,
  `extern Ptr: function (T: 1 Type) -> 1 Type`, `extern Region: 0 Type`.
  Bare `Type` in a declaration is the error "declare the class": a
  declaration has no body to read it off.
- **A `type` with constructors.** Structural: `0` when no constructor has a
  field of class `1` or `*`, otherwise the largest class among those fields,
  where `1` is larger than `*`. A recursive type starts at `0` and is raised
  by its fields. A stuck application in a field, `less(a, b)` with `less` a
  parameter, counts as `1`, so a proposition over an abstract relation
  writes `0 type` (`Lex` in the prelude). A mark before `type` declares the
  class instead: `0 type List(T: Type) { ... }`, `1 type Fd { fd(raw: u64); }`,
  `* type Dec(P: 0 Type) { ... }`.
- **A `tuple`.** Structural, like a `type` with one constructor.
- **A `function` type.** `0` when its result is of class `0` or is `Type`,
  because such a value is a lemma or a family. Otherwise `*`: a function
  value is a code address, always. A lambda captures erased variables
  only, so it has no struct of captures and is an address like a named
  function; runtime context goes in as explicit state, a record and a
  function that takes the state and the input, as `fold` and
  `unwrap_or_else` already do (4.5). There is no `1 function`: with no
  runtime capture there is nothing a function value owns. A function type
  with no `->` (`blocks.md` B3) has no result of
  class `0`, so it is `*` and runs; so is one with a `mut` parameter
  whose result is a fact about it, `fill -> Eq(buf, [value; n])`
  (`lends.md` L6): it writes, so it runs, unless written `0 function`.
- **`Type` itself.** `0`. A type never exists at runtime. The first sentence
  of rule 3 of `lang.md` 1.3, "every binder of type `Type` is `0`", follows
  from this; the rest of the rule stays.
- **A definition that returns a type.** The class of what the body returns.
  When the application does not reduce, `1`.
- **A type variable.** `T: * Type` is `*`, `T: 1 Type` and `T: Type` are
  `1`, `T: 0 Type` is `0`. What is not known is treated as owned.

The class of an applied type is computed after substitution. `Option(T)`
has the class of `T`: `Option(u64)` is `*`, `Option(Heap)` is `1`,
`Option(Lt(a, b))` is `0`. A generic body is checked at the class of its
constraint, and each instance is what substitution gives. This is the rule
of Austral and Cogent, and the `impl<T: Copy> Copy for Option<T>` that Rust
derives.

### R2. A mark on a type must fit the type

A mark before a type expression states the class of that type at that
place. It is accepted when the type allows it:

- `0` fits every type.
- `1` fits a type of class `1` or `*`: a copyable value may be consumed once.
- `*` fits only a type of class `*`. `* Heap` is an error.
- Before `type`: `*` needs every runtime field of class `*`. `1` is always
  accepted. `0` is always accepted and makes every field ghost.
- Before `function`: `*` is what the type is already, so it is redundant,
  and `1` is an error: a function value captures nothing at runtime, so
  there is nothing to use once.
- On `Type`: a mark selects a set of types (R3) and restates nothing, so
  `* Type` and `1 Type` are never redundant.

A mark equal to the class the type already has is an error: `1 Heap`,
`* u64` (`lends.md` L8, which gives the table of what each prefix may
stand on).

`0 u64` at the head of a binder's type is the whole use of `0` on an
existing type: a variable that the checker reasons about and that has no
bits. Inside a larger type it is an error: `Option(0 Heap)` says nothing
that `0 Option(Heap)` does not, and one spelling is the rule.

### R3. `Type` with a mark selects types

`* Type` is the set of types of class `*`. `1 Type` is the set of types of
class `*` or `1`: a copyable value can be used exactly once, so every
copyable type is also a once-usable type. `0 Type` is the set of types of
class `0`. `Type` is every type.

A parameter `T: * Type` is checked at each instance: the argument's class
must be `*`. `read` at `T = Heap` fails at the call.

Every former that stores a `T` in memory takes `T: 1 Type`: `Ptr`, `Block`,
`CellPerm`, `ArrayPerm`, `alloc_cell`, `alloc_array`, `Vec`, `Rc`. A ghost
type has no bytes, so a cell of it, a pointer to it and a vector of it are
refused where they are written.

### R4. Counting

The tables of `lang.md` 1.1 do not change. What changes is where the limit
of a variable comes from: it is the class of the variable's type. A `0`
variable must stay at 0. A `1` variable must reach exactly 1. A `*`
variable satisfies any count.

Every occurrence inside a type or a proof counts 0, as today (rule 1 of
1.3). In such a position a mark on a variable's type is not looked at: there
every variable is ghost, so `0 u64` and `u64` are not told apart, and
`Eq(u64, item, x)` with `item: 0 u64` and `x: u64` is well typed. A hole
in that position infers `u64`. Building a value at a ghost type counts its
arguments 0: `some(heap)` at `0 Option(Heap)` does not consume `heap`.

A mark is looked at where a value has to exist: a runtime argument, a
runtime field, a layout. `lt_u64(item, x)` with `item: 0 u64` is an error
at `item`.

### R5. What runs and what is erased

A definition is erased or runs by the class of its result:

- Result of class `0` or `Type`: erased. Every binder is ghost, whatever its
  type. `nat_inj(a: u64, b: u64, same: Eq(...)) -> Eq(u64, a, b)` writes no
  mark on `a` and `b`.
- Result of class `1` or `*`: runs. The three errors of `lang.md` 1.2 ("only
  works erased") are reported where they stand.
- Result whose class is not known, a bare `T`: tried in runtime mode as 1.2
  does today, unless a mark on the `function` decides it: `nth` is
  written `0 function` and is erased whatever its instance (`labels.md`
  N2 needs the mark to read `nth` as an erased callee).
- A definition marked `0 function` is erased whatever its result; one
  marked `* function` runs. R5 decides when nothing is
  written.
- A definition that may not end runs, whatever the class of its result
  (2.8): `abort` returns `Empty` and is never erased.

A generic body is checked at the class of its constraint and an instance
is not counted again: a binder whose type is of class `0` at the instance
is erased there, and a runtime use of it in the generic body is nothing
(section 5). Which declarations produce code, and the size check on them:
`extern.md` E1 and E5.

### R6. What is removed

- `1` and `*` before a binder name. `binder ::= name : expr`.
- `Copy`, `copy_u64`, `copy_ptr`, `Many`, `to_many`, and the `copy: Copy(T)`
  parameter of `read`, `clear_cell`, `vec.get` and `rc.get`, with the 12
  calls that pass it.
- The inference of a mark for a binding, for loop state and for a `match`
  scrutinee (`lang.md` 1.2, 2.6, 2.14). The class comes from the type. An
  owned binding with no use is LUS4001 at the binding. A binding whose
  value may not end runs where it is written, whatever its class, and an
  owned value it returns is used like any other (2.8).
- The rule "a function with a `1` or `*` parameter is never inferred erased"
  (`lang.md` 1.2). R5 replaces it with the class of the result.
- Rule 2 of `lang.md` 1.3, "multiplicity lives on binders, not on types".

## Grammar

```
expr    ::= [mark] Type
          | [mark] type [Self] ( binder, ... ) { ctor ; ... }
          | [mark] type [Self] { ctor ; ... }
          | [mark] function [self] ( binder, ... ) -> expr
          | [mark] function [self] ( binder, ... ) -> expr [decreases expr] { stmt* }
          | [mark] tuple [self] ( binder, ... )
          | [mark] expr                                    a type with a class
          | ...                                            unchanged

mark    ::= 0 | 1 | *
binder  ::= name : expr
```

A mark is a mark only at the start of a type expression. `*` is not an
operator, so nothing is ambiguous. Prefix: one position for every form
(postfix is in the rejected list for `rationale.md` 1.3).

## Examples

Before:

```
pub extern u64: Type;
pub axiom copy_u64: Copy(u64);
pub extern lt_u64: function (* a: u64, * b: u64) -> Dec(Lt(nat(a), nat(b)));

pub axiom Heap: Type;
pub axiom Ptr: function (T: Type) -> Type;
pub axiom copy_ptr: function (T: Type) -> Copy(Ptr(T));

pub Option = type (T: Type) { pub none; pub some(1 value: T); };
pub Nat = type Nat { zero; succ(* pred: Nat); };

pub extern read: function (
    T: Type, * ptr: Ptr(T), stored: T, part: Fraction,
    1 perm: CellPerm(T, ptr, init(stored), part),
    copy: Copy(T),
) -> tuple out (* got: T, same: Eq(T, out.got, stored), 1 perm: CellPerm(T, ptr, init(stored), part));

(found, found_eq, vector) = vec.get(vector, mid, copy_u64, in_bounds: mid_ok);
many(index) = to_many(found, copy_u64);
```

After:

```
pub extern u64: * Type;
pub extern lt_u64: function (a: u64, b: u64) -> Dec(Lt(nat(a), nat(b)));

pub axiom Heap: 1 Type;
pub axiom Ptr: function (T: 1 Type) -> * Type;

pub Option = type (T: Type) { pub none; pub some(value: T); };
pub Nat = type Nat { zero; succ(pred: Nat); };
pub Dec = * type (P: 0 Type) { pub yes(proof: P); pub no(refutation: Not(P)); };
pub List = 0 type List(T: Type) { nil; cons(head: T, tail: List(T)); };

pub extern read: function (
    T: * Type, ptr: Ptr(T), stored: 0 T, part: Fraction,
    perm: CellPerm(T, ptr, init(stored), part),
) -> tuple out (got: T, same: Eq(T, out.got, stored), perm: CellPerm(T, ptr, init(stored), part));

pub extern take_cell: function (T: 1 Type, ptr: Ptr(T), stored: 0 T, perm: CellPerm(T, ptr, init(stored), whole))
    -> tuple out (got: T, same: Eq(T, out.got, stored), perm: CellPerm(T, ptr, uninit, whole));

(found, found_eq, vector) = vec.get(vector, mid, in_bounds: mid_ok);   // found is a u64: used freely
```

`read` and `take_cell` both return `got: T`. In `read` it is copyable
because `T: * Type`. In `take_cell` it is owned because `T: 1 Type`. The
signatures say the same as today without `copy`.

A resource made of copyable data, which the library does not have yet and
the rules must cover:

```
pub Fd = 1 type Fd { fd(raw: u64); };            // constructor private: only this module takes it apart

pub close = function (host: Host, handle: Fd) -> Host {
    fd(raw) = handle;                            // the Fd ends here; raw is a u64 and owes nothing
    close_raw(host, raw);
};
```

A permission with ghost fields of runtime types (`std/chain.lus`):

```
Chain = type Chain(head: Ptr(Node), items: List(u64)) {
    chain_end(at_end: Eq(Ptr(Node), head, null())): Chain(head, nil);
    chain_node(
        item: 0 u64,
        next: 0 Ptr(Node),
        tail: List(u64),
        block: Block(Node, head, 1),
        perm: CellPerm(Node, head, init(node(item, next)), whole),
        rest: Chain(next, tail),
    ): Chain(head, cons(item, tail));
};
```

## Where a mark is written in the library

This list names `memory.lus` as it is. With `cells.md`, `Ptr`,
`CellPerm`, `ArrayPerm`, `read`, `take_cell`, `clear_cell`, `as_cell`,
`as_array`, `halve` and `rejoin` go, and their marks with them; `Block`
goes into `Ptr(T, id)`; `Ptr` becomes `1 Type` and known to the checker,
`split` and `join` stay as `cells.md` C7 has them. The count below is
the one of this file's day.

About forty places, against 445 today:

- `* Type`: `u64`, `Ptr`, `Str`.
- `1 Type`: `Heap`, `Host`, `Block`, `CellPerm`, `ArrayPerm`, `Pools`,
  `Share`, `Opened`.
- `0 Type`: `Region`, and `NoSize: function (T: Type) -> 0 Type`, since a
  stuck application of a former is `1` unless the former says otherwise.
- `0 type`: `List`, `CellState`, `IsCons`, `Lex`. Their fields have
  runtime types or stuck applications, and the types are specification
  only.
- `* type`: `Dec`, `Unit`. A tag that runs.
- `0` on a binder's type: `stored` in `read`, `take_cell` and `clear_cell`;
  `ptr` in `clear_cell`, `as_cell` and `as_array`; `base` and `split_at` in
  `split` and `join`; `base` in `halve` and `rejoin`; `value` in `rc.get`,
  `rc.clone` and `rc.release`; `item` and `next` in `chain_node`; `count` in
  `Cells`.
- `0 function` on a definition: `nth`, whose result is a bare `T`.
- `T: * Type`: `read`, `clear_cell`, `vec.get`, `rc.get`.
- `T: 1 Type`: `Ptr`, `Block`, `CellPerm`, `ArrayPerm`, `alloc_cell`,
  `alloc_array`, `free_cell`, `free_array`, `write`, `take_cell`, `Vec`,
  `Rc`, `Cells`.

Everything else is omitted and comes from the type.

## Consuming an owned type

Nothing changes. A destructor is a function that receives the owned value
and does not return it, `vec.free`, `rc.release`, `close` above, and the
class `1` of the type is what makes the call mandatory, where the `1` on
each binder did before.

## Errors

- LUS4001 names the class instead of the mark: "usage of `vector` does not
  match its type, which is owned".
- A mark that does not fit (R2) is an error at the mark.
- A `T: * Type` instantiated with a type of another class is an error at
  the call.
- A `T: 1 Type` instantiated with a ghost type is an error at the type.
- LUS6001 stays, with the words of `extern.md` E5.
- Forgetting `0` on `stored` in an `extern` makes `stored` an explicit
  runtime parameter; every call fails with a missing argument. Not unsound,
  and the message names the parameter.

## What each document has to do

`lang.md`:

- 1.1: the three multiplicities as a property of types; the counting
  tables stay, and the first table's "Written" column changes, since `0`
  is now written; the paragraph "a binder with no mark is erased" goes.
  Say that `0` is not compile-time evaluation: a ghost value may depend on
  the input of the program.
- 1.2: marks are inferred nowhere; the class comes from the type. Keep the
  erased-definition inference only for a result of unknown class (R5).
- 1.3: rule 2 becomes R1 in one sentence; the first sentence of rule 3
  becomes a consequence (`Type` has class `0`) and the rest stays; rule 1
  stays and gains R4's sentence about marks in erased positions.
- 2.1: the grammar above; the sentence "the marks `1` and `*` are marks only
  at the start of a binder" becomes "a mark is a mark only at the start of
  a type".
- 2.3: two lambdas are the same "mark for mark" becomes "type for type",
  the mark being the type's.
- 2.4: "a field's multiplicity is its mark" becomes "is the class of its
  type"; the structural class of a `type`; the mark before `type`.
- 2.5, 2.13, 2.14, 2.6: remove mark inference; the capture table of 2.5
  becomes one sentence: a lambda captures erased variables only, and
  runtime context is explicit state; "Exactly once" goes with it; tuple
  equality compares types and their marks.
- 5: a lambda is a code address with no struct of captures; the bullets
  on the closure struct, on a parameter of function type being generic
  in it, LUS6003 and LUS6007 go.
- 2.8: "a binding of one is never inferred `0`" becomes R6's sentence.
- 3.3: no change of rule; note that class and size are separate: `Heap` is
  `1 Type` and has no size.
- 4.1: "marking a resource field `*` by mistake" becomes an error at the
  declaration (R2).
- 4.2: the inference argument for tokens ("`v = new(cap)` used twice would
  infer `*`") is obsolete; the token stays for the reason `host.md` gives.
- 4.3: rewrite; `Copy`, `Many`, `to_many` go.
- 4.4: the table without `1` and `*`.
- 4.5: the table of `1 f` and `* f` becomes one row: a state and a
  function that takes it.
- 4.6: the `*` frozen permission, with `lends.md`.
- 8: the errors above; LUS4003 names the class.

`rationale.md`, same sections:

- 1.1: replace "264 of 445 marks were `0`" with "the mark was the type's,
  repeated per binder; now about forty are written".
- 1.2: the three entries on inferred marks go.
- 1.3: replace "classifying types duplicated what binders said" with "the
  binder said two things; one was the type's and moved there; the other,
  existence at this position, is what `0` on a binder's type still says".
  Record what was rejected: multiplicity variables (`m type (T: m Type)`),
  one type per class as in ATS (`option` and `option_vt`), named universes
  as in Austral (`Free`, `Linear`), a ghost wrapper with explicit
  coercions (`Ghost<T>` in Verus, `erased` with `hide` and `reveal` in F*),
  postfix marks.
- 2.3, 2.5, 2.6, 2.14: the entries on scrutinee, lambda and loop-state
  marks go.
- 4.3: `Copy` was a class of types threaded by hand.
- 4.5: a function type is `*` because every function value is a code
  address; a lambda captures erased variables only, so what it needs at
  runtime is written where it is called, and the closure struct of
  section 5, which nothing in the text named, goes. Rejected: runtime
  captures with a struct passed by value (the hidden state), and `1
  function` for a lambda that owned one.

`std/` and `examples/`: every binder mark removed; the declarations and
`0` marks listed above; `copy` arguments removed; `T: * Type` and
`T: 1 Type` where listed. `compiler/`: the checker computes a class per
type and reads the limit of a variable from it; the parser reads a mark
before a type and not before a name.

## Open

- Nothing. LUS4001's row in section 8 lists what it shows; "the mark"
  there becomes "the class of its type".
