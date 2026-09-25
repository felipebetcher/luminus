# Labels: the class of the callee decides what a call writes

Depends on `marks.md` (R1, every type has a class), `tuples.md` (a tuple
type is a list of binders, `name = e` for an argument by name),
`calls.md` (a written default, `= e`), `lends.md` (`ref` and `mut` on the type) and
`match.md` (`.Ctor`). It replaces `= _` of `calls.md`, the count rule of
`tuples.md` T2 and T3, the direction of `=` in a pattern (`tuples.md` T3
wrote `pattern = name`; here it is `name = pattern`) and the "no
positions" rule of `modules.md` M3. Which spelling the other files'
examples use is in the README.

## Decision

- What a call writes is decided by the class of the callee, read off its
  type at the declaration (`marks.md` R1, with a type variable `T: Type`
  as `1`, unless the function is written `0 function`). Nothing is marked
  on a binder.
- A callee of class `1` or `*` is a runtime callee. Its binders of class
  `1` or `*` are named: written `name = e`, or the bare `name` when the
  value is the variable of that name, or `ref name` or `mut name`, and never left out. Its
  binders of class `0` are implicit: left out and found by the checker,
  or written `name = e`.
- A callee of class `0` is an erased callee. Its binders are positional,
  except that a binder whose name occurs in the type of a later binder or
  in the result, where unification can find it, is implicit. `_` in a
  positional slot asks the checker.
- A binder with `= e` is left out, and is `e`, or written `name = e'`.
- Order: the entries of the runtime binders first, in the order of the
  declaration; the entries of the erased binders that are written after
  them, in the order of the declaration. So a call that gives the same
  arguments has one spelling. A pattern on a runtime value follows the
  same order. A pattern on a module is in any order.
- In every list the label is on the left: `name = e` in a call, `name =
  pattern` in a pattern. For a named binder `name = name` written out is
  an error; an implicit binder has no pun and may be written `name = name`.
- One rule for a function, a lambda, a constructor, a tuple, a `type` and
  a loop. A module is its own case: every field named, in any order
  (`modules.md` M3). A binder has one name.
- A lend is on the argument at the call, `ref heap`, `mut vector`
  (`lends.md` L3).

## Why

A call by position compiles when two arguments of one type are swapped,
and keeps compiling when the signature reorders them. A name catches
both, and it makes a call with seven arguments read without its
signature, which is what an LLM writing the call needs. That holds for
what runs. A proof does not have the failure: `le_trans(bc, ab)` asks
for `Le(a, b)` and gets `Le(b, c)`, and a proof depends on its arguments
by construction, so the swap is a type error. Lean's mathlib is the
precedent at scale: indices in `{}`, found because the hypotheses
determine them, and the hypotheses explicit and positional, in thousands
of lemmas with two to four hypotheses each, and `(h := e)` by name almost
never written. What no syntax catches is a wrong specification,
`Le(cap, len)` for `Le(len, cap)`: `Le(a = cap, b = len)` is as wrong.

So the runtime is named and the erased is positional, and the question
was who says which. This round first said the author, with `name: T =
_` on an erased binder the call may leave out, and then with `_ name` on
a binder the call writes by position, after Swift. Both put a mark on
most binders of the library, and `_` already means "this position is
empty" in an expression and in a pattern; `_ &heap` was where it showed.
The class says the same thing with no mark: `marks.md` R1 gives every
type a class, a function is `0` when its result is `0` or `Type`, a
tuple and a `type` are `0` when every field is, and that is exactly the
line between a proof and a value. The reader of a call reads the class
off the callee's type, which the signature already shows.

What the class does not say is which erased argument of an erased callee
the call leaves out, and here the rule of 2.3 today comes back: the one
whose name occurs in the type of a later binder or in the result. This
round had removed it, for two reasons that stay true: the reader scans
the rest of the signature to apply it, and a proof of one shape is
positional in one function and implicit in another. Both are the price
of having no mark, and both are what Coq's `Set Implicit Arguments` and
Agda's `{}` were invented to avoid writing `_` in every call of every
spec function inside every type: `nth(_, items, index, in_bounds)`.

Type formers follow the same rule, so `Vec(items)` finds `T` from
`items`, as `Eq a b` finds `α` in Lean, and `Vec(items, A = mine)`
names the allocator when the default is not wanted. 2.3's "type formers
have no implicit parameters" and its "a type is read as written" go: a
type former is an erased function, and an exception for it would be the
one exception of the rule. `Vec(items, T = u64)` stays allowed, for an
author who wants the element type on the line.

What "occurs" means is the one refinement of 2.3's rule. Only an
occurrence that unification can find counts (N6): the name bare, or as an
argument of a constructor, of a `type` or of a declared former, through
any depth of those. An occurrence under a defined function does not:
`items` under `length(items)` in the type of `in_bounds` leaves `items`
positional in `nth`, which is what every call of `nth` writes today, and
what keeps a binder from being implicit and never inferable, which today
forces `length_append_one(items: items, item: item)` at every call. The
rule stays textual: what counts is read off the signature, not off what
the checker did.

**The order.** Swift fixes the order of the labelled arguments (SE-0060):
"the same API call looks similar in different users' code", and a
reordering of the declaration breaks every caller. Here the reason is
stronger, because the order of the runtime binders is the layout and the
order in which the arguments are passed. So the runtime entries are in
declaration order, in a value and in a pattern alike. The erased entries
have no layout, and they are the exception, written only when inference
fails or the author wants them shown, so they go after, in declaration
order among themselves: one spelling, the exception at the end, which is
what 2.3 says today ("the library writes them after the positional ones")
and what Ada requires ("positional associations shall precede named
associations"). A module has no layout, and its fields are only ever
taken apart, so a pattern on it is in any order: the one exception,
with its reason in the sentence.

**The label on the left.** `tuples.md` T3 wrote a field by name in a
pattern as `pattern = name`, the receiver on the left as in a binding.
That put the label on the right in a pattern and on the left in a call,
and `(found = got, found_eq = same) = vec.get(...)` read as three
bindings. Rust and JavaScript put the field on the left in both, `Point
{ x: a }` and `const { read: rd } = memory`, and so does this file: in
every list, the left of `=` is the name of the slot and the right is
what stands in it, a value or a pattern. `=` reads as "is" on both sides,
`cap` is `16`, `got` is `found`. `:` was tried and does not do: `:` is
followed by a type everywhere, and it is the token by which the parser
tells `(got: T, same: Eq(...))`, a type, from `(got = found, same)`, a
pattern (`tuples.md` T4). With the label on the left there is no mirror
between a field by name and a name for the whole, so the reason
`match.md` gave for rejecting `name = pattern` in place of `as` goes;
`as` stays for the whole, by the flow of PEP 635, value into pattern into
name.

**One name per binder.** Swift, Hylo, Gleam and Crystal let a binder
have a label and a different internal name; Zig, Kotlin and Carbon do
not, and Carbon says so in its proposal. The uses are a call that reads
as English, `insert(x, at: i)`, which Carbon's issue 509 rejected on
purpose, and renaming a parameter without breaking callers, which is the
silent change the names exist to break. The cost is two names in every
function type and every field.

**What was tried and dropped.** A survey of how languages tell the two
apart, with the sources in `README.md`: a per-binder `_` with the label
as the default (Swift, Hylo), a per-binder word with position as the
default (`named` in Zig's issue 479, Kotlin's KEEP-0439, Carbon's issue
505), a sigil on the labelled binder (OCaml `~x`, Raku `:$x`), a
separator in the list (Python `/` and `*`, Julia `;`), a bracket group
(Dart), a trailing colon (Ruby). The last three force the labelled
binders to the end, and a dependent signature cannot do that: `ab: Le(a,
b)` comes after the `a` it mentions. The marks were dropped for the
class. Also dropped: every argument named everywhere, because a label
distinguishes positions and `Succ(n = k)`, `Some(value = x)` and `Le(a =
x, b = y)` have none to distinguish, which is why Swift's guidelines say
to omit the label "when arguments can't be usefully distinguished" and
why Smalltalk's unary and binary messages carry no keyword; `Ctor { }`
against `Ctor( )` per declaration, as in Rust, with no mixing and `= _`
kept for the `()` lists; a threshold by count; a label forced where two
binders have the same type, which a reader cannot decide by eye under
dependent types; `@name`, after Lean's `@f`, which is an operator on the
call and not a mark; free order in a pattern on a runtime value, because
the layout is there too.

## Rules

### N1. Grammar

```
binder  ::= name : type [ = expr ]
arg     ::= expr | name = expr | name | ref name | mut name | name = ref path | name = mut path
field   ::= pattern | name = pattern
```

A bare `ref x` or `mut x` is the pun on `x`; a lend on a path is written
by name, `perm = ref content.perm`.

Nothing marks a binder. `= expr` is the written default of `calls.md`.

### N2. The callee and its class

A callee is what a list of entries is applied to: a function value, a
constructor, a `type` or a function whose result is `Type`, a tuple type
(for a tuple value or a tuple pattern), a `loop` (at its entry and at
every `self`). Its class is the class of its type by `marks.md` R1, read
at the declaration: a function type is `0` when its result is `0` or
`Type`, a tuple type and a `type` are `0` when every field is, and a
type variable `T: Type` counts as `1`. So `Option(T)` is a runtime
callee wherever it is used, `Some(value = x)` at `Option(u64)` and at
`Option(Lt(a, b))` alike, and `List` is `0 type`, so `.Cons(x, rest)`. A
callee of class `1` or `*` is a **runtime callee**; of class `0`, an
**erased callee**. A function whose result is a bare type variable, `nth
-> T`, would count as a runtime callee with no runtime binder, every
argument by name; such a function is written `0 function` (`marks.md` R1,
a mark before `function` declares it) and is an erased callee, and `nth`
is respelled so. A `loop` is a runtime callee where it stands in a
runtime position and an erased one where it stands in an erased one. A
module is neither: every field is named, in any order (N5).

### N3. A runtime callee

Its binders of class `1` or `*` are **named**, and its binders of class
`0` are **implicit**.

- A named binder is written `name = e`, or the bare `name` when the value
  is the variable of that name, or `ref name` or `mut name` when the argument is that lend
  (`lends.md` L3). `name = name` written out is the error "write
  `name`". It is never left out: "missing `name = ...`".
- An implicit binder is left out and found (N6), or written `name = e`. A
  bare name never fills it: a bare name is always a named binder's pun.
  So an implicit binder has no pun, and `k = k` is how it is given the
  variable of its own name: `.LeStep(rest, k = k)`, `tail = tail` in
  `chain.lus`.
- A binder with `= e` is left out and is `e`, or written `name = e'`
  (`calls.md` C1 to C3).
- The entries of the named binders come first, in the order of the
  declaration: "`base` comes before `len`". The entries of the implicit
  and defaulted binders that are written come after them, in the order of
  the declaration: "`T` is erased; write it after `cap`".
- `name = _` and `_` are errors: "leave it out", and `calls.md` C5.
- A constructor whose entries are all left out is written bare, `.Yes`,
  as `.None` is; `.Yes()` is the error "write `.Yes`". A function keeps
  its parentheses, `wf_nat()`: a call is a call, and a constructor comes
  from the expected type (`match.md` M5).

```
read = function (T: * Type, ptr: Ptr(T), stored: T, part: Fraction, perm: ref CellPerm(T, ptr, init(stored), part)) -> T;
new = function (T: 1 Type, A: const Allocator = allocator.malloc, state: mut A.State, cap: u64) -> Option(Vec(T, nil, A));

got = read(ptr, perm = ref content.perm);           // T, stored, part found
made = vec.new(mut heap, cap = 16, T = u64);         // nothing determines T; A is the default
.Vec(base, len = 0, cap, block, perm)                // len_ok, cap_ok found
.Some(value = x)
.Yes                                                 // Dec is `*`; proof is 0, found by 3.1
.Yes(proof = p)
```

### N4. An erased callee

Its binders are **positional**, except that a binder whose name occurs in
the type of a later binder or in the result type, where unification can
find it, is **implicit**: bare, or as an argument of a constructor, of a
`type` or of a declared former, through any depth of those, and never
under a defined function. Whether a name so occurs is read off the text
of the signature.

- A positional binder is written by its value, in the order of the
  declaration. `_` in its place asks the checker (`calls.md` C5).
- An implicit binder is left out and found (N6), or written `name = e`
  after the positional entries, in the order of the declaration, when
  inference fails or the author wants it shown.
- A binder with `= e` is left out and is `e`, or written `name = e'`,
  with the implicit ones.
- A `type` and a function whose result is `Type` are erased callees, and
  the rule is the same. The parameters of a constructor's own `type` are
  never written; they come from the expected type (2.3).

```
le_trans = function (a: Nat, b: Nat, c: Nat, ab: Le(a, b), bc: Le(b, c)) -> Le(a, c) { ... };
nth = 0 function (T: Type, items: List(T), index: Nat, in_bounds: Lt(index, length(items))) -> T { ... };
wf_nat = function (n: Nat) -> Acc(Nat, Lt, n) { ... };
pow2 = function (w: Nat) -> Nat { ... };

le_trans(le_succ_both(h), k)                         // a, b, c occur later: implicit
le_trans(le_succ_both(h), k, c = m)                  // when nothing determines c
nth(items, index, in_bounds)                         // T occurs bare in items; items and index occur only under length and Lt
nth(items, index, _)                                 // the checker decides in_bounds, this once
wf_nat()                                             // n occurs in the result: from the expected type
pow2(64)                                             // w occurs nowhere: positional
.LeStep(rest)                                        // Le is 0; k occurs in rest
.Succ(.Succ(.Zero))
.Cons(x, rest)                                       // List is `0 type`

Vec(items)                                           // T from items, A the default
Vec(items, A = mine)                                 // mine: a local allocator of the program
Vec(items, T = u64)
Eq(a, b)                                             // T from a
CellPerm(ptr, uninit, whole)
Option(u64), Ptr(T), List(T), Lt(a, b)               // nothing occurs later
```

### N5. A pattern

A pattern follows the class of the value it takes apart, by N2.

- On a runtime value: a named field takes `name = pattern`, or the bare
  `name`, which binds the variable of that name; it may be left out, and
  then it stays in the value by the paths of 2.10. An implicit field is
  left out, or takes `name = pattern`. The entries are in the order of
  the declaration, named first, implicit after. `name = _` is an error:
  leave it out. When the value is a call and not a name, a field left out
  stays in the unnamed binding of 2.6, and a `1` field there is LUS4001
  at the binding.
- On an erased value: a positional field takes a pattern, `_` discards
  it; an implicit field is left out, or takes `name = pattern` after the
  positional ones.
- On a module: every field is named, in any order.
- A pattern whose entries are all left out is written bare, `.Yes`, as in
  a value. An erased field left out keeps its fact in scope as `_` does
  (`holes.md`).

```
(got = found, same = found_eq) = vec.get(ref vector, index = mid);
(got, same, perm) = read_cell(...);                  // three puns
.Vec(base, block, perm) = vector;                    // len, cap, len_ok, cap_ok stay in `vector`
.Vec(perm, base) = vector;                           // error: `base` comes before `perm`
.Yes(proof = in_range) = index < count else { .No { ... } };
.Yes = lower < upper else { .No { ... } };           // proof left out
.LeStep(rest)                                        // k left out
.LeStep(rest, k = j)                                 // k bound as j
(Heap, Ptr, read = rd) = std.memory;                 // any order
```

### N6. What is left out

A slot the entries do not fill is found by unification with the other
arguments and the expected type, in the order and with the one step of
2.3, then, when its type is a goal form, by 3.1 to 3.3. What is still
open is the error "cannot infer `name`; write `name = ...`". A slot that
runs is never found (N3). Unification finds a value where the binder
stands as an argument of a constructor in the type of another argument
or in the expected type: `stored` in `CellPerm(T, ptr, init(stored),
part)`, `T` in `Vec(T, items)`. Under a function it does not: `split_at`
in `nat(split_at)` stays open whatever is passed, and it is an implicit
binder of a runtime callee (`split_at: 0 u64`), written `split_at = 1`
because N6 leaves it open.

### N7. What follows

- A function type carries no mark: two function types are the same as
  2.5 says today, binder for binder under renaming. A lambda's parameter
  list is positional, as 2.5 has it today, a list of `field`s with the
  types from the expected type, which stands beside the lambda; it is
  the one list this file leaves positional, and it names its binders as
  it likes. A call through a value writes the names of the type the
  value has where it is called: in `fold = function (f: function (acc:
  S, item: T) -> S, ...)`, the body writes `f(acc, item = x)`, and the
  caller passes `f = function (total, value) { ... }`.
- A `loop` in a runtime position is a runtime callee: its named states are
  written at every `self`, `self(lower = mid, upper)`, its `0` states are
  found, and `= e` at the entry is the start value (`calls.md` C4). A
  call to an outer loop's label is a call to that loop and writes the
  same.
- `_` as an argument exists only in a positional slot of an erased
  callee. The hole of 2.3 is unchanged there, and `calls.md` C5 forbids
  it where a value runs.
- A pun in the wrong slot is never silent: a bare name fills the named
  slot of its name, and a named slot is never left out, so the slot it
  was meant for is "missing `name = ...`".
- A message prints a type as it is written, implicit arguments left out:
  `Vec(items)`. When the two sides of a mismatch would print the same,
  the checker finds the first argument that differs and prints that one
  by name on both sides, and nothing else: "expected `Vec(items, T =
  u64)`, found `Vec(items, T = Str)`". Lean (`addPPExplicitToExposeDiff`),
  Rocq (`pr_explicit`) and GHC ("Showing invisible bits of types in error
  messages") do the same behind a global switch; here the by-name
  spelling is how an implicit is written, so the message shows what one
  would write, as section 8 asks, and no switch is needed.

### N8. Removed

- `= _` on a binder, `_ name` on a binder, and the count rule of
  `tuples.md` T2 and T3.
- `pattern = name` as a field by name in a pattern (`tuples.md` T3,
  `match.md` M1): it is `name = pattern`.
- "Type formers have no implicit parameters" and "a type is read as
  written" (2.3), and "the parameters of a type former take no default"
  (`calls.md` C1 as first written).
- "Only an implicit parameter is passed by name" (2.3): a named binder is
  always passed by name.
- The "zero positions" wording of `modules.md` M3, and the reason
  `match.md` gave for `as` against `name = pattern`.

## Before and after

The "before" lines are today's `lang.md`, with the spelling of
`tuples.md`, `lends.md` and `match.md`.

```
// prelude.lus: erased callees, unchanged
length(items)                                              // both
nth(items, index, in_bounds)                               // both
le_trans(le_succ_both(ab), bc)                             // both

// memory.lus: a runtime callee with two runtime binders
read(cell, ref perm)
read(cell, perm = ref perm)

// vec.lus: a runtime callee with many
(heap, made) = vec.new(heap, 16, T = u64);
made = vec.new(mut heap, cap = 16, T = u64);
(found, found_eq, vector) = vec.get(vector, mid, in_bounds = mid_ok);
(got = found, same = found_eq) = vec.get(ref vector, index = mid);

// a constructor with seven fields, vec.lus
.vec(base, 0, cap, block, perm)
.Vec(base, len = 0, cap, block, perm)
.vec(base, _, _, _, _, block, perm) = vector;
.Vec(base, block, perm) = vector;

// a constructor with one runtime field, prelude.lus
.some(x)
.Some(value = x)

// a tuple result, pool.lus
(opened, content, rest = others) = pool.open(pools, handle.share);
(opened, content, others = rest) = pool.open(pools, handle.share);

// a type, vec.lus and memory.lus
Vec(u64, items)                                            Vec(items)
Eq(Nat, nat(split_at), length(left))                       Eq(nat(split_at), length(left))
CellPerm(T, ptr, uninit, whole)                            CellPerm(ptr, uninit, whole)

// a module, modules.md
(rd = read, wr = write) = std.memory;
(read = rd, write = wr) = std.memory;
```

## What is in the library

Counted by a script over the type heads of the binders in `std/` and
`examples/`, so the numbers are close and not exact:

| what                                                        | how many |
|-------------------------------------------------------------|----------|
| erased callees (lemmas, spec functions, type formers, `0` constructors): calls unchanged | most calls in types and proofs |
| type applications that drop a parameter something later mentions (`Vec(T, ...)`, `Eq(T, ...)`, `CellPerm(T, ...)`, `ArrayPerm(T, ...)`) | about 130 |
| runtime callees with one or two runtime binders (`at`, `read`, `write`, `eq_ptr`): calls gain a label where the variable is not named as the binder | most of `memory.lus`, `machine.lus` |
| runtime callees with three or more (`new`, `push`, `split`, `release`): the same | `vec.lus`, `pool.lus`, `rc.lus` |
| constructors of runtime types (`Some`, `Cons` of `Chain`, `Vec`, `Rc`): `.Ctor(name = e)` | `prelude.lus`, `chain.lus`, `vec.lus`, `rc.lus` |
| patterns on runtime values: `name = pattern` where the names differ, and the order of the declaration | `chain.lus`, `rc.lus`, `vec.lus` |
| `= _` on a binder: goes                                     | every one |

## What each document does

- `lang.md` 2.1: `binder ::= name : type [ = expr ]`, `arg`,
  `field ::= pattern | name = pattern`.
- `lang.md` 2.3: rewritten around N2 to N4 and N6: the class of the
  callee, named and implicit binders of a runtime callee, positional and
  implicit binders of an erased callee with the "occurs later" rule kept
  and refined to what unification finds, the order, the pun, the errors.
  "Type formers have no implicit parameters" goes; "the parameters of a
  constructor's type come from the expected type" stays. "An argument by
  name may stand anywhere in the list" and the paragraph that the order
  of arguments by name does not decide whether a call checks go: the
  order rule replaces them.
- `lang.md` 2.4: constructor fields by N3 and N4; `.Some(value = x)`,
  `.LeStep(rest)`; a partial pattern.
- `lang.md` 2.5: lambdas and function types, N7.
- `lang.md` 2.6: patterns by N5.
- `lang.md` 2.9: a pattern on a module, in any order.
- `lang.md` 2.13: a tuple value and a tuple pattern by the class of the
  tuple type.
- `lang.md` 2.14: states, N7.
- `lang.md` 8: "missing `name = ...`", "`base` comes before `len`", "`T`
  is erased; write it after `cap`", "write `name`", "cannot infer `name`;
  write `name = ...`", "leave it out", "`new` takes its arguments by
  name: write `cap = 16`", "`le_trans` takes its arguments by position".
  LUS2009 becomes "`name` is not a binder of `f`".
- `rationale.md` 2.3: the Why above. The decision, the silent swap
  against the proof that does not have it, the class in place of a mark,
  the "occurs later" rule back with its two costs and its refinement,
  type formers in the rule, the order and Ada (the entry that gave the
  reason for free order goes), the label on the left, one name per
  binder, the survey, and the list of what was dropped.
- `std/prelude.lus`: `nth` is `0 function`, and so is any function whose
  result is a bare type variable.
- `rationale.md` 2.6 and 2.13: the pattern's `=` and its order.
- `rationale.md` 2.9: why a module is in any order.
- `std/`, `examples/`: the table above.
- Compiler: the parser reads `name = pattern` in a field; the elaborator
  takes the class of the callee from its type and walks the binders by N3
  or N4, keeps the "occurs later" analysis for erased callees and drops
  it for runtime ones, and checks the order; messages as above.

## Open

- Nothing. How a message prints a type was open and is N7; the
  `PascalCase` convention is the README's.
