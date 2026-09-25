# `match` without a motive, `as` on patterns, and constructors by dot

Depends on `tuples.md` (a field by name in a pattern is `name = pattern`,
by `labels.md`), `calls.md` (a written default), `holes.md` (a fact
matched by `_` stays a hypothesis), `blocks.md` (a block's last expression
has no `;`), `punctuation.md` (a block is never the head of a path or a
call) and `recursion.md` (`self`). Which spelling the examples use is in
the README.

## Decision

- `match expr { branch* }`, with `branch ::= pattern { stmt* }`. There is no
  `=>`, no `,` between branches, and no written motive: `as name return T`
  goes, and `return` leaves the reserved words.
- `match ref path { branch* }` and `pattern = ref path else { ... };` lend the
  scrutinee: its `1` fields bind as readers, and it stays whole; `match mut path` binds them as writers (`lends.md` L4).
- The result type of a `match` is the expected type, or an unknown made
  outside the `match` when there is none. In each branch the scrutinee is
  its constructor, whether it is a name or any expression, and the branch
  has an anonymous hypothesis `Eq(T, e, c(fields))`.
- An index equation that no rule of 2.6 decides is a hypothesis of the
  branch, not an error. The branch is required, and when it is impossible it
  closes with `absurd(_)`, where `_: Empty` is decided by 3.1.
- `pattern as name` names the whole value a pattern takes apart, in any
  pattern.
- A constructor is written `.name` and takes its type from where it stands:
  the expected type in an expression, the matched type in a pattern. Its full
  name is `Type.name`, written in an expression where nothing gives the
  type. A bare name is never a constructor.
- A catch-all that covers exactly one constructor is an error.

## Why

**The motive.** Today's `match e as x return T` is Coq's `as`/`return`
without `in`. Coq itself needed the convoy pattern and `Program` to live
with it: `Program` rewrites every `match x` to carry `x = pattern` into the
branches and says that without it "reasoning is very limited"
(https://rocq-prover.org/doc/master/refman/addendum/program.html). F* gives
every branch the equation between the scrutinee and the pattern and lets the
solver use it. Lean's `match h : e`, Agda's `with ... in eq`, Idris's
`with ... proof eq` and Equations' `inspect` are opt-in spellings of the
same fact. Here the fact is always there, and the motive is what the
expected type says. A written motive that differed from the expected type
was a cast that only `match` could make, and the library never wrote one.
Where there is no expected type, the motive is an unknown made outside
the `match`, as Lean 4 elaborates a `match` with a metavariable motive
and fails only when a branch depends on what it bound; Agda's
pattern-matching lambda and Idris's `case` need the type known because
both lift to a local function.

**The stuck index.** LUS2005 sends the program to a helper function that
takes the index as a parameter. That is exactly what Equations does for
`with`: a local clause that takes the whole context plus the abstracted
term. Goguen, McBride and McKinna (http://www.strictlypositive.org/goguen.pdf,
definitions 18 and 19) show that the branch type before unification
simplifies it, the one that carries the index equations as premises, is
always derivable. Keeping the stuck equation as a hypothesis is that
unsimplified form. Coverage still depends on unification alone, so a
stronger 3.1 never changes which branches a `match` needs.

**`as` on patterns.** OCaml, Gleam and Python write the name after the
pattern. PEP 635 gives the reason, "consistent data flow from left to
right" (https://peps.python.org/pep-0635/). Rust removed bindings after
`@` (`x @ Some(y)`) before 1.0 for soundness and restored them in 1.56
with the rule that a value is never moved into two bindings; here the
rule comes from 2.10, where a name is one use of every field. GHC documents that its `@`-patterns "are not linear";
the rule below makes them so. `as` at the head of a `match` was rejected: it
named the value unrefined, which `x = e; match x` already does, and a
reader of Coq takes it for the motive. `name = pattern` in place of `as`
was rejected too: inside a list `name = pattern` is the field `name`
taken apart by `pattern` (`labels.md` N5, the label on the left, as Rust's
`Foo { others: Cons(h, t) }`), so it cannot also name the whole. Erlang
and Elixir chain `Whole = {A, B} = f()` safely because `=` is their only
match operator. `@` would do; `as` keeps the flow of PEP 635, value into
pattern into name, and it stays.

**Constructors by dot.** A bare name that is a constructor when the type
has one and a variable otherwise is the rule Rust has to guard with the
deny-by-default lint E0170, and Lean 4.10 had to add a linter whose message
is "write '.nil' (with a dot) or 'List.nil'"
(https://lean-lang.org/doc/reference/latest/releases/v4.10.0/). The Rust
RFC for `_::Variant` was closed without a type-directed form
(https://github.com/rust-lang/rfcs/pull/1949); its thread turns on the
same clash between an existing variant and a new binding. Swift, Zig,
Lean and Dart resolve `.name` in the expected type; C# decided in 2026
that target-typed member access "will always use the leading `.`" and
rejected the bare form
(https://github.com/dotnet/csharplang/blob/main/meetings/2026/LDM-2026-04-08.md).
Their troubles came from looking through wrappers (Swift's `.none` on
`Foo?`), from extending the dot to static members (Zig's decl literals),
and from overloading. None of the three exists here. The full form
`Type.name` is the name; the dot elides the type where the place already
has it, as 2.3 already elides the type parameters (`nil`, never
`nil(u64)`).

**The unrefined occurrence.** A scrutinee that is an expression is
abstracted in the types in scope only where the abstracted type still
checks. Agda reports the other case as an ill-typed with-abstraction and
Lean as "motive is not type correct", and Lean aborts its generalization
silently; here the entry that stayed unrefined is named by LUS2001 when
it fires. A sixth unification rule for `add(t, k)` with a literal `k`,
Lean's offset rule, was considered and not taken: `add` recurses on its
first argument, so `add(t, 1)` is not `succ(t)` by computation, and a
rule of the unifier has to be an equivalence. The hypothesis route (M3)
gives `Eq(Nat, t, m)` from `Eq(Nat, add(t, 1), succ(m))` by 3.1, at the
cost of no substitution.

**Branch bodies as blocks.** Every other body in the language is
`{ stmt* }` after a head. With `pattern { stmt* }` there is one body form,
the token `=>` goes, and no separator is needed between branches
(`blocks.md`, `punctuation.md` P1).

**The catch-all of one constructor.** Four languages repaired the catch-all
that hides a constructor added later: OCaml's warning 4, C's
`-Wswitch-enum`, Swift's `@unknown default`, Rust's
`non_exhaustive_omitted_patterns`. With `as`, `_` or a name for one
constructor is that constructor's pattern without fields, a second
spelling, and `.c(_, _) as whole` says the same with the refinement. A
catch-all for two or more constructors stays: it is the only way not to
enumerate.

## Rules

### M1. Grammar

```
expr    ::= match ( expr | ref path | mut path ) { branch* }
branch  ::= pattern { stmt* }
pattern ::= . Ctor [ ( field, ... ) ]
          | ( field, field, ... ) | name | _ | pattern as name
          | path                                  rebinds a field; in a binding only
field   ::= pattern | name = pattern
stmt    ::= pattern = ( expr | ref path | mut path ) else { branch* } ;     binding with exits
expr    ::= ... | . Ctor | Type . Ctor            a constructor
```

The fields of a constructor pattern follow the class of the constructor
(`labels.md` N5). On a runtime constructor a field takes `name = pattern`
or the bare `name`, in the order of the declaration, and a field the
pattern does not list stays in the value: `.Vec(base, block, perm) =
vector;` binds three of seven. On an erased constructor the fields are
positional and the "occurs later" ones are left out: `.LeStep(rest)`.

A branch ends with `}` and the next begins with a pattern; a branch body
is never the head of a path or a call (`punctuation.md` P1), which is
what lets `.a { x } .b { y }` parse with no separator. A branch body is
a block of `blocks.md`: its value is its last expression, and a branch
that ends with `;` has none. An operator in a branch is hoisted as in any
block (P1), and 2.12 loses "or branch body". In a pattern the type is
always known, so `Type.Ctor` is an expression form only: `Option.none =
e;` would read as the rebind of a path.

### M2. The motive is the expected type

`match` has no written result type. The expected type is the motive, and a
binding with a type gives one where nothing else does:
`same: Eq(Nat, x, x) = match x { ... };`. With no expected type the
motive is an unknown made outside the `match`. A branch solves it when
the type of its value mentions nothing the branch bound or refined;
otherwise the unknown waits (2.3) and the error is "cannot infer", and
the binding declares its type. A `match` and a `loop` join the list of
2.3 of what is checked after the other arguments when its type is still
unknown, because both take their type from where they stand.

In each branch the scrutinee is its constructor. A name or a path is
refined in the whole context, as today. Any other expression `e` is bound
first to the unnamed binding the elaborator already makes (2.6), and the
occurrences of `e` in the expected type and in the types in scope are read
as that binding, then refined. An occurrence is refined only where the
abstracted type still checks; where it does not, it stays `e`, and the
hypothesis below covers it; LUS2001, when it fires, names the entry that
stayed unrefined. The case exists with dependent tuples, `p: (n: Nat, v:
Vec(T, n))` and `match p.n` with a goal that mentions `p.v`. Inside the
branch the binding is not unfolded: its value there is the constructor.

Every branch has an anonymous hypothesis `Eq(T, e, c(fields))`, read by
3.2 and by the casts of 3.4, and listed by origin in LUS3002 as `holes.md`
H2 lists a fact bound by `_`. A field matched by `_`, or left out
(`labels.md` N5), is given a name the program cannot write, so that
`c(fields)` and the refinement can mention it. The elaborator builds the
hypothesis as `Program` does: the motive takes `Eq(T, e, x)` as one more
premise, and the `match` is applied to `.refl`. The kernel needs nothing
new. A binding with a pattern gets the same hypothesis. The hypothesis
speaks of the value the scrutinee had: a rebind is a fresh binder (2.7),
and under `match mut path` a write to a field inside the branch does not
change what `Eq(T, x.f, c(fields))` says (`cells.md` C1).

### M3. A stuck index is a hypothesis

When an equation between indices reaches no rule of 2.6, the branch is
required, its fields are bound, and the equation is an anonymous hypothesis
of the branch: `Eq(Nat, add(a, b), succ(n))`. The scrutinee is not refined
in that branch, and there is no `Eq(T, e, c(fields))` for it: that fact
would be heterogeneous, `e` at `T(add(a, b))` against `c(fields)` at
`T(succ(n))`, which is what Coq uses JMeq for, and a homogeneous statement
would need a cast inside it. The index equation alone is what 3.1 reads.

An impossible branch closes with `absurd(_)`, where `absurd` is the
prelude's `function (T: Type, e: Empty) -> T { match e { } }`, Agda's
`⊥-elim` and Lean's `absurd`: `e` is class `0`, so the `_` is a hole in
an erased position that 3.1 decides, with no rule about the scrutinee
of a `match`. `Empty` joins the goal forms of 3.1: the goal has no
atoms, so every hypothesis is set aside and the certificate is a
refutation of the hypotheses alone, and the counterexample is a model
of them. `absurd` runs, as `match e { }` does today, and compiles to
nothing (rule 5 of 1.3); `match e { }` on a name in scope stays what it
is. A possible branch runs with its fields and the equation, and a cast
of 3.4 uses the equation where a type mentions the index.

Coverage is unchanged: a constructor whose indices refute is omitted, one
whose indices unify or stick has a branch, and an unreachable branch is an
error. LUS2005 goes.

### M4. `pattern as name`

`as` names the whole value the pattern to its left takes apart, refined:
`.cons(_, _) as whole { first(whole) }`. It applies to the pattern
immediately to its left within the same field: `(a, b as c)` names `b`.

- Using the name is one use of every field of the value (2.10). `_` on an
  owned field is allowed when the value is used through the name. An
  owned field used both through the name and by itself reaches 2, and
  the error names the field; a `*` or `0` field may be read both ways.
- Without `as`, a `match` consumes a `1` scrutinee, as today. To look
  without taking apart, the scrutinee is lent: `match ref v { .some(x) { ... } }`
  and `.some(x) = ref v else { ... };` bind every `1` field lent and the
  others as usual, `v` stays whole, and inside a branch `ref v` may be lent
  again (`lends.md` L3 and L4). `as` on a lent scrutinee names it lent.
- It works in a branch, in a binding with exits, and nested:
  `.some((ptr, _, _) as parts) { ... }`, `.cons(_, _) as whole = items else { .nil { ... } };`.
- `as` at the head of a `match` is a syntax error whose message says to put
  it on the branch.

### M5. Constructors by dot

`.name` is a constructor of the type the place expects, or matches. The
type is the former exactly, with no look-through: `.none` where
`Option(Vec(T, nil))` is expected is `Option.none`, and where
`(heap: Heap, made: Option(...))` is expected it is an error. The type's
parameters come from the expected type, as today; `.some(y)` against
`Option(?T)` resolves and solves `?T` from `y`.

`Type.name` is the full name. It is written where nothing gives the type: a
binding with no type, an argument whose parameter type is a bare `T`. It
needs `Type` in scope: `Vec = std.vec.Vec;` or `std.vec.Vec.vec(...)`.
Where `.name` would resolve, `Type.name` is allowed and says the same
thing, so that moving an expression into a binding with no type never
turns an error on or off; Zig, Swift and Lean allow both. The library
writes `.name` wherever it resolves. A constructor is not a function value:
where a function is wanted, the program writes the lambda `function
(fields) { .c(fields) }`, which captures nothing.

A bare name is never a constructor. In a pattern it is a variable; in an
expression it is a local, a definition or a module. Two errors say what to
write: `.nill` lists the constructors of the type, and `.some` with no type
around it says to write `Option.some` or to declare the type of the
binding.

The parser needs one rule, `punctuation.md` P1: a block is never the head
of a path or a call, so after a branch's `}` the next `.name` is a
pattern. Elsewhere an expression may start with `.`: `{ .none }` is a
block whose value is a constructor.

### M6. A catch-all of one constructor is an error

A `_` or a name as a whole branch of a `match`, or after `else`, that
covers exactly one constructor is an error: "`_` covers only `.none`;
write `.none`", or "`other` covers only `.cons`; write `.cons(_, _) as
other`". A catch-all for two or more constructors is allowed and refines
nothing, as today. A `_` on a field is never this error: `(item, _,
vector)` keeps the equation as a hypothesis (`holes.md`) where `.refl`
would refine, and the two are not one spelling.

### M7. Removed

- `as name return expr` on a `match`, and `return` from the reserved words.
- `=>`, and `,` between branches.
- In 2.6: "A bare name in a pattern is a constructor when the type being
  matched has a constructor of that name, and a variable otherwise", and
  the paragraph on `nill`.
- In 2.3: "a constructor needs no import and no qualified form". `.name`
  needs nothing in scope; `Type.name` needs the type.
- LUS2005, and the note of LUS2003 on a bare name that is a variable.
- "Indices are unified, and where unification is stuck the match moves into
  a helper function" in 2.6, and the same sentence in `rationale.md` 2.13.
- `return` leaves the reserved words (the count is the README's).

## Before and after

```
// prelude.lus
pub half = function half(* n: Nat) -> Nat {
    match n {
        zero => zero,
        succ(n1) => match n1 {
            zero => zero,
            succ(n2) => succ(half(n2)),
        },
    };
};

pub half = function (n: Nat) -> Nat {
    match n {
        .zero { .zero }
        .succ(n1) {
            match n1 {
                .zero { .zero }
                .succ(n2) { .succ(self(n2)) }
            }
        }
    }
};
```

```
// an impossible branch under a stuck index: the hypotheses refute it
match v {                          // v : Fin(add(a, b)), with Eq(Nat, add(a, b), zero) in scope
    .fz { absurd(_) }              // hypothesis Eq(Nat, add(a, b), succ(n)): 3.1 refutes
    .fs(k) { absurd(_) }
}
```

```
// binary_search.lus
match found == key {
    yes(same) => (some((mid, holds(trans(sym(found_eq), same)))), vector),
    no(_) => match key < found {
        yes(_) => search(vector, lower, mid, _),
        no(_) => search(vector, mid + 1, upper, upper_ok),
    },
};

match found == key {
    .yes(same) { (.some((mid, holds(trans(sym(found_eq), same)))), vector) }
    .no(_) {
        match key < found {
            .yes(_) { self(vector, lower, mid) }
            .no(_) { self(vector, mid + 1, upper, upper_ok) }
        }
    }
}
```

```
// rc.lus, a binding with exits
some((value_ptr, value_block, value_perm)) = value_cell else {
    none => {
        heap = free_cell(heap, count_ptr, count_block, count_perm);
        (pools, heap, error((value, refl)));
    },
};

.some((value_ptr, value_block, value_perm)) = value_cell else {
    .none {
        heap = free_cell(heap, count_ptr, count_block, count_perm);
        (pools, heap, .error((value, .refl)))
    }
};
```

```
// a stuck index, today a helper function, now a branch with a hypothesis
match v {                          // v : Fin(add(a, b)), expected P(v)
    .fz { ... }                    // hypothesis Eq(Nat, add(a, b), succ(n))
    .fs(k) { ... }
};

// `as` on a pattern
match items {
    .cons(_, _) as whole { first(whole) }
    .nil { .nil }
}

// the constructor and the expected type
x: Option(u64) = .some(3);
(pools, handle, .none)
y = Option.some(3);                 // no type around it: the full name
```

## What is in the library

| what changes                               | where                      | how many |
|--------------------------------------------|----------------------------|----------|
| `pattern => expr,` becomes `pattern { ... }` | every `match`              | 66       |
| `else { branch, }` the same                | bindings with exits        | 18       |
| `.` in front of a constructor in a pattern | every pattern              | all      |
| `.` in front of a constructor in a value   | `std/`, `examples/`        | about 30 |
| `as ... return` on a `match`               | none                       | 0        |
| a bare catch-all                           | none                       | 0        |
| a helper function for a stuck index        | none found                 | 0        |

## What each document does

- `lang.md` 2.1: the grammar lines of M1; `.` in the token list; the
  reserved words; "Things that do not exist" keeps `return`.
- `lang.md` 2.3: constructors are `.name`, with `Type.name` as the full
  name; the paragraph on `nil` never `nil(u64)` extends to the type name.
- `lang.md` 2.6: rewrite. Branch bodies are blocks; the motive is the
  expected type; M2's refinement and hypothesis; M3; `as`; `match ref path`, `match mut path`;
  M6; the removed sentences of M7.
- `lang.md` 2.7: `else { branch* }`; `.refl = proof;`; `= ref path` for a
  binding that lends.
- `lang.md` 2.12: hoisting names the statement only.
- `lang.md` 2.3: a `match` and a `loop` are checked after the other
  arguments when their type is unknown (M2).
- `lang.md` 3.1: `Empty` as a goal form, whose certificate refutes the
  hypotheses alone; the hypotheses bullet adds the index equation and the
  `Eq` of a branch.
- `lang.md` 3.2: the `Eq(T, e, c(fields))` of a branch among the
  hypotheses.
- `lang.md` 8: LUS2005 goes. LUS2003's note goes. LUS2014 prints the
  branch to write, fields named, as Zig prints "unhandled enumeration value"
  and Rust prints a witness. New: an unknown constructor of a type (with
  the type's constructors), a constructor with nothing to give its type, a
  type written where `.name` resolves, a catch-all of one constructor, `as`
  at the head of a `match`, a name and a field of it both used.
- `rationale.md` 2.6: replace "Nested patterns as surface sugar" and the
  entry on the misspelled constructor; add the motive, the hypothesis, the
  stuck index, `as`, the dot, the block body; what was rejected: `->` on a
  `match`, `match s = e`, `@`, `<-`, `as` at the head, or-patterns, guards,
  the helper function, a sixth unification rule.
- `rationale.md` 2.3: the dot and the full name; rejected: the bare name
  resolved by the type, and `.name` reaching anything but a constructor.
- `rationale.md` 2.13: "no `in` clause on `match`" stays; the helper
  function goes from its reason.
- `std/`, `examples/`: the table above.
- Compiler: the parser reads `.name`, `pattern {` and `as`; the elaborator
  abstracts the scrutinee with the typing check of M2 and adds the `Eq`
  premise; the kernel accepts a branch whose index equation is open, as an
  erased binder of that equation, where today it stops at the first open
  equation; 3.1 takes `Empty`; `absurd` in `prelude.lus`.

## Open

- Whether `.name` should look through a function type to its result, so
  that a constructor passed where `function (x: T) -> Option(T)` is
  expected resolves without the type. Lean does. Not taken: `Type.name`
  covers it, and look-through is where Swift's troubles began.
- Whether the checker's step "an occurrence is refined only where the
  abstracted type still checks" is decided per occurrence or per entry of
  the context. Per entry is simpler to report.
- The cost of one `Eq` hypothesis per branch on 3.2 in deeply nested
  proofs. 3.1 sets aside hypotheses that share no atom with the goal; 3.2
  has no such filter yet.
