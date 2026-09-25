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
name: `Eq(add(a, b), .Succ(n))`. The branch is required, its fields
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
consumed. Each field it binds has the class of its type (section 2.4). A
name or a path is taken apart as it is. Any other scrutinee is first a
binding with no name. A catch-all branch does not take the value apart:
its name is the scrutinee itself, and a use of it is a use of the
scrutinee. Usage counts are computed per branch and every branch must
agree. A `match` with no branches agrees with any usage. Control never
gets past it, so an owned value still in scope is not lost there: either
the scrutinee never returns (`match abort(ref host, status = 1) { }`) or
the hypotheses are contradictory and this code does not run. A branch that
ends in such a `match` is a path like any other up to that point: what it
reads adds to what its path read before it. Only what it leaves unused is
excused, and only there. A `match` whose every branch ends that way never
returns itself, and excuses what all of them leave unused.

**Lending the scrutinee.** `match ref path` lends the scrutinee to be read:
its `1` fields bind as readers, its other fields as values, nothing moves,
and it stays whole (sections 2.10 and 4.6). Inside a branch `ref path` may
be lent again. `match mut path` lends it to be written: the branch moves its runtime
fields out one by one, and the cell is `.Uninit` until the branch writes it
back with `path = .Ctor(...)` (section 2.10). Without `ref` or `mut`, a `match` consumes a `1` scrutinee.

```
match ref slot {
    .Some(value) { ... }   // value: ref Vec(items); slot stays whole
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
is read by every later hole. A field whose type is no goal form is dropped.

Patterns may nest (`.Some(value = (got, same = found_eq))`): the core sees
one level and the surface expands nesting into chained matches. A
constructor still has one branch. The nested pattern becomes a `match` of
its own inside that branch, so it covers its type alone: `.Succ(.Succ(k))`
beside `.Zero` leaves `.Succ(.Zero)` with no branch, and the program writes
the inner `match`. `_` ignores a field, which is allowed only when the
class of that field is `0` or `*`, or when the value is used through `as`.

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
`.Some(value = (p, _) as parts)`. Using the name is one use of every field
of the value (section 2.10). So `_` on an owned field is allowed when the
value is used through the name; an owned field used both through the name
and by itself is used twice, and the error names the field; a `*` or `0`
field may be read both ways. `as` on a lent scrutinee names it lent. `as`
at the head of a `match` is a syntax error that says to put it on the
branch.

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
transparent: the checker may unfold it. It is not recursive. When `x` is
already a cell in scope, `x = e;` writes it (section 2.10):
`count = count + 1;`. A local of scalar or record type is rebound, and a
rebind inside a `match` branch or a `loop` body does not reach the enclosing
block; a write to a cell that memory can change, a pointee or an array,
reaches memory, and after a `match` or a `loop` statement its content is the
one every branch that falls through leaves, when they convert, and unknown
otherwise (section 2.10). Evaluation order is textual order. This is the only
sequencing construct: `puts(ref host, text = "a"); puts(ref host, text =
"b");` prints `a` first.

A binding may declare its type, `name: T = e;`. A `0` at the head of `T`
makes the binding erased: `rest: 0 List(u64) = tail;`.

A statement `e;` discards the value of `e`. A `1` value that nothing else
uses is a usage error; a `*` or `0` value is dropped. A statement whose
value is erased and whose type has a goal form of 3.1 leaves that fact in
scope with no name: `lemma(items);` is the instance of the lemma in scope,
as `_ = lemma(items);` would be.

A binding or a statement that computes a closed value of runtime class
writes `const` (section 2.15): `seed = const crc_step(crc = 255);`. A value
form needs none: `limit = 4096;`.

A lend bound in a block dies after the last statement of the block that
mentions it at runtime, unless it was stored or returned (section 4.6). A
lend that a statement mentions is alive in every branch of that statement:

```
r = ref buf.val;
a = r[0];
buf[0] = 5;                // r is not mentioned after the line above: buf is not lent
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

A binding pattern may have a path where it has a name, and that position
writes the path (section 2.10):
`(got = best.item, same = best_eq) = vec.get(ref vector, index = mid);`.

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
core. `Acc(n)` says that every chain `n > m1 > m2 > ...` is finite. It has one
constructor, whose field gives an `Acc(m)` for every `m` below `n`, and
`wf_nat` proves `Acc(n)` for every `Nat`. A function that takes
`fuel: Acc(m)` and calls itself with `fuel.below(less)` recurses
structurally on `fuel`. `Acc` has one constructor and only `0` fields, so
rule 5 of 1.3 lets runtime code take it apart, and nothing of it is left at
runtime. The fuel is written, as a parameter or a state, or the checker
infers it (section 2.14).

`Acc(less, x)` is over any type and any order `less`, and `wf_nat` is the
case of `Nat` with `Lt`. Two measures, the first counting more, are a fuel over
pairs: `fuel = wf_lex(wf_nat, wf_nat, (a, b))`. A call owes `Lex`, which is
"`a` goes down, or `a` stays and `b` goes down", and a hole decides it as
that. `wf_lex` in the prelude proves that pairs are accessible when both
parts are. More measures nest, a pair in the place of one.

A written fuel on a `function` is a parameter with a default, so a call
from outside leaves it out and gets `wf_nat()` (section 2.3). A self call
writes it: a fresh fuel would not be a piece of the old one.

```
walk = function (node: Ptr(Node), rest: List(u64), fuel: Acc(Lt, length(rest)) = wf_nat()) -> u64 {
    ... self(node = next, fuel = fuel.below(shorter(tail))) ...
};

walk(node = head, rest = items);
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
not". A field path through a private constructor is allowed: `vector.len`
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

### 2.11 Literals

Decimal literals are typed by the expected type: `Nat` or `u64`. A `u64`
literal of `2^64` or more is an error. A string literal has type `ref Str`:
a frozen reader of its bytes, which end in a zero byte, of class `*` and
static data (section 4.6). A literal is a value form (section 2.15), so it
never needs `const`.

**Lists and arrays.** `[a, b, c]` is a literal of `List(T)` or of `[T; 3]`,
by the expected type, and `[]` is the empty one. `[e; n]` is `n` copies of
`e`, which is `replicate(n, e)`. `e` has to be of class `*`, or `.Uninit`:
`n` copies of a `1` would be `n` copies of one resource. With no expected
type the error is "cannot infer the type of `[1, 2]`". `[a, ..rest]` is not
a pattern: the error says to write `.Cons(a, rest)`.

**`.Uninit`** is the content of an empty cell (section 2.10): a constructor
of `Cell(T)`, found by the expected type. It is written in facts and in
`[.Uninit; n]`, never as a runtime value, so `x = .Uninit;` is an error:

```
fresh: Eq(p.val, [.Uninit; nat(count)])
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

The six externs of `machine.lus` that the operators stand for reduce on
literals to the value their equation names: `add_u64(a = 4000, b = 96)` is
the sum `4096` with `.Refl`, `lt_u64(a = 3, b = 4)` is `.Yes`, and so for
`sub_u64`, `half_u64`, `succ_u64` and `eq_u64`. `add_u64_checked` is

```
pub extern add_u64_checked: function (a: u64, b: u64)
    -> Result((sum: u64, same: Eq(nat(sum), add(nat(a), nat(b)))), Not(Lt(add(nat(a), nat(b)), pow2_64)));
```

and on literals it reduces to `.Ok` of the sum when the sum fits and to
`.Error` when it does not. The `.Error` carries the refutation, so the
checker has no rule of its own for it. Every other `extern` function has no
equation and never reduces (section 2.15).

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

A tuple type is a list of binders in parentheses, two at least. It is how a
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
  `(state: S, A: const Allocator(id) = memory.malloc)`.
- **Equality is structural**: the same types in the same order, up to
  renaming of fields. Field names still serve for paths, `result.got`, with
  the rules of 2.10.
- **Not a resource.** Anyone can build a tuple. A resource stays a `type`
  with a private constructor (section 4.1); a tuple only carries resources.
- **Layout.** The runtime fields in order. `0` fields are gone, so
  `(y: u64, eq: ...)` is one register.

A parenthesized list that stands as an expression or as a pattern is read by
its tokens alone, and nothing depends on the expected type:

| Entries | What it is |
|---|---|
| every entry `name : expr [= expr]` | a tuple type; `= expr` is a default |
| bare entries, `name = expr`, `name = pattern` | a tuple value, or a pattern |
| an entry with `:` beside one without | a syntax error |
| one entry `name = expr` or `name = pattern` | a tuple value, or a pattern, of one written entry |
| one bare entry | an error: a list of one bare entry is not a value, write `{ x }` |
| one entry with `:` | an error: there is no tuple of one |

A tuple value or a tuple pattern may write one entry when the entry is
`name = e` or `name = pattern`, the other fields being left out:
`(got = got) = vec.get(ref vector, index);`. `()` does not exist. A tuple
type where a value is expected is an error
that says "a tuple value writes a runtime field as `name = value`".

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
    every `self`, which leaves it out. `upper_ok` above is one: an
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
- **Tail position.** `self`, or a label, may be called in tail position
  only, and anywhere else it is an error. It is not a value: it cannot be
  passed or stored. The tail positions of a block are its last expression,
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
  variables of the enclosing scope, a `ref` among them. What does not
  change is captured (`items`, `key`). What is owned is state.
- **Scope.** A rebind of a local of scalar or record type inside the body
  does not reach the enclosing block, as in a `match` branch, and what the
  loop changed comes out in its value, as `found` does in the nested
  example below; a write to a cell that memory can change reaches memory,
  and an array filled by a loop carries its content as a `0` state
  (section 2.10).
- **Cells and lends.** A state with a size is a cell (section 2.10), and
  `self` moves its content. An array being filled is a state whose
  invariant says how far it is filled. A lend made outside the loop and
  used inside dies after the loop. A lend made inside the body dies inside
  the body, on every turn, unless the body stores it in a state; then the
  state's type mentions the cell, and the cell is lent as long as the loop
  runs and the state lives after. A lend of a cell of the body stored in a
  state is refused at the `self` that carries it. An owner with a lend
  alive is not a state that `self` moves. A `Ptr(T, stack)` is never a
  state (section 4.2).

```
loop (
    i: u64 = 0,
    buf,
    done: List(u64) = .Nil,
    filled: Eq(buf.val, append(done, [.Uninit; sub(n, nat(i))])),
) {
    ...
    buf[i] = value;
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
   this is a hole like any other.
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

serve = function (host: ref Host) {
    loop () unbounded {
        .Some(value = command) = poll(ref host) else { .None { self() } };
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
