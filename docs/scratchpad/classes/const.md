# Constants: `const` says the checker computes it

Depends on `marks.md` (the class of a value is the class of its type),
`labels.md` (how a call writes its arguments), `blocks.md` (`{ e }`),
`extern.md` (`0 function`, declared values) and `calls.md` (a written
default). The examples use the spelling of `labels.md`, `PascalCase`
constructors, and `punctuation.md`. What this file leaves for later,
records and inductives from data, list sugar, the checker's memory, a
typed `print`, is listed in the README under "Under discussion".

## Decision

- `expr ::= const expr`. `const e` is evaluated by the checker to a closed
  value form, or it is an error that names what is stuck (K2).
- A closed computation without `const` is an error, in a body and at the
  top level (K4, K7).
- `name: const T` is a key: the call gives a closed term, and the
  definition is compiled once per value of it (K6). `T: Type` is a key
  without the word.
- The externs of `machine.lus` reduce on literals (K8). `0` does not
  change. `const` is a reserved word.

## Why

**What happens today.** `limit: u64 = 4096;` at the top level checks, and
the backend makes a function with no arguments out of it, called at every
mention: `v2 = call a_dlimit()` in the RIR. `limit: u64 = 4000 + 96;`
checks too, and the `add` runs inside that function. `greeting: Str =
"hello"` is a call that returns an address. The optimizer folds all of it
and the language promises none of it, and section 5 has no sentence for
a definition that is not a function. `pow2_64: Nat` is the one constant of
the library, and it is fine only because `Nat` is erased.

**Two axes, not one.** `0`, `1` and `*` answer how many times a value is
used at runtime. Constant, key and "computed at compile time" answer when
the value is known: by the checker, or only by the machine. These are not
the same axis. A `0` value may depend on the input of the program, `items`
of a `Vec` or `stored` of a cell, so `0` cannot mean "known". A `u64` may
be a constant or not, so the type alone cannot say it. The language already
had the second axis without a name: every `T: Type` is known at each
instance, because monomorphization needs it, and the ghosts are the
opposite case. `const` names the axis. Crossed with the class: a constant
is `*` known, a ghost is `0` unknown, a resource is `1` unknown, and a
key is erased at the call and known in the body, where it has the class
of its type.

**Explicit, not inferred.** Zig infers "comptime-known" from the
initializer and lets `comptime` force it. Inferring here would hide the
one thing the goal of the language wants visible: `seed = crc_step(crc =
255)` would be the checker's, `seed = crc_step(crc = input)` the
machine's, and the edit from one to the other would change what runs
with no error. With `const` written, the same edit is an error at the
binding, "stuck at `input`". And the class of every runtime variable is
already in the signature it comes from, so "mentions a runtime variable"
is readable on the line.

**A closed computation without `const` is an error, not a run.** Two
options were left once inference was out: run it as written, or refuse
it. Running it puts `4000 + 96` in the binary as an `add` nobody asked
for, and it cannot be the rule at the top level, where nothing runs, so
top level and block would differ. Refusing it gives one rule for both
places, and forces the choice where there is one: `const`, an input, or
the literal. A value form is never refused, because there is nothing to
compute in it, so a literal in a body costs nothing.

**On the expression, not a statement word.** `const` before an expression
covers a binding (`x = const e`), an argument (`f(const e)`), a block
(`const { ... }`) and, at the head of a binder's type, a key, with one
grammar rule. A statement form `const x = e` would be a second spelling
of the first case. Zig's `comptime` sits in the same two places; Rust
writes `const X` and `const N: usize` with one word.

**A key is the same predicate, read from the other side.** `const e` says
what I produce is closed; `n: const u64` says what I receive is closed.
The consequence, not a second meaning, is that the body may treat `n` as
known, match on it and use it as an immediate, and the only way to honor
that is to compile the body once per value, which is what `T: Type`
already does. Rust's const generics and Zig's `comptime` parameters are
this. A key read off the signature by a rule, "a `0` binder that a type of
the signature is stuck on", was tried and dropped: it is implicit, and
the word costs nothing.

**What the checker can evaluate has to be a property of signatures.** A
closed call is a constant only if the callee's body reduces. Two things
stop a body: an `extern` the checker has no rule for, and a definition
that may not end. The externs of `machine.lus` have equations, and the
checker reduces them on literals, as it reduces `nat(literal)` today; Go
and Ada compute constant arithmetic exactly at compile time and refuse
overflow, and here overflow is a decided obligation, as it already is.
An `extern` with no equation never reduces, closed or not, so a closed
call of it is not the cliff above: it runs, whatever it is applied to,
and `const` of it is stuck (K2, K4). The first version of this file made
such an extern over plain data an error at its declaration, "give it a
`Host`"; that put a false capability on a pure C function, which
`extern.md` E3 argues against, for nothing. A definition that may not
end is opaque already (2.8), and a mention of it already breaks callers
that use it in a type; a closed call of it is the same case.

**What was tried and dropped.** `0` as the mark of a constant: `0` has
ghosts. `nat(e)` as the mark: integers only, and a function may return
anything. Folding every closed term with no word: the cliff above. `!` on
a call for "runs": every runtime call and every operator would carry it,
or it would mean nothing. `'` on a name for "depends on a parameter",
on every use or only at the declaration: on every use it is a mark per
mention; at the declaration it marks the common case, since nearly every
binder of the library depends on a parameter. `:=` for a runtime binding:
marks the birth only, and cannot mark a parameter. `#` as a fourth class:
it is the second axis disguised as the first, and `# Nat` made no sense
as a class. A key inferred from the body: a body change breaks callers
with the same signature. A key inferred from the signature: implicit.
Constants at the top level only: closed values do not depend on scope, so
it works, but it forbids a constant next to its one use.

**Precedents.** Rust `const` is "inlined wherever it is used" and has no
address; `static` is the other thing, a symbol with one address, which is
what the checker's memory will be when it comes. Zig: a comptime-known
`const`, `comptime` on an expression and on a parameter, and no code
before `main`. C 6.6 and C23 `constexpr`: a constant expression is
evaluated during translation and an initializer of static storage has to
be one. Go: untyped constants of arbitrary precision, overflow is a
compile error. Ada: static expressions "evaluated at compile time,
exactly". Lean: a definition is a definition, and the kernel reduces it.

## Rules

### K1. Grammar

```
expr   ::= ... | const expr
type   ::= ... | const type            at the head of a binder's type only
```

`const` binds tighter than an operator and looser than an application:
`const f(x) + y` is `{ const f(x) } + y`, and `const { f(x) + y }` covers
both. `const` at the head of a binder's type is the only place it stands
in a type; anywhere else in a type it is an error, as `0 u64` is only at
the head (`marks.md` R2). The order of the prefixes, and `ref const e`,
the frozen reader: `lends.md` L8.

### K2. Value forms, and what is closed

A **value form** is a literal, a string, a constructor or tuple applied to
value forms with its erased fields dropped, a lambda (it captures erased
variables only, `marks.md` R1), the name of a function, a type (`Type`, a `type`, a
function type, a tuple type), an `extern` value, or a path or a constant
offset on one: `UART0[1]` is an address constant the linker resolves, as
in C 6.6. A term is **closed** when it mentions no runtime variable: a
parameter, a loop state or a name bound by a pattern, of class `1` or
`*`. An erased binder is not one, so `pool.allocator(region)` with
`region` a parameter is closed, and normalizes to a record of lambdas
with `0` captures, which section 5 makes code addresses. Top-level names are not
variables. A binding is transparent (2.7), so a name bound to a closed
term is closed, and a pattern on a closed value form binds closed names.
A key (K6) is not a runtime variable.

`const e` normalizes `e`. When the normal form is a value form, that is
the value of `const e`. Otherwise it is an error, and the message names
the head that stopped it: "stuck at `input`, a parameter", "stuck at
`puts`, an extern with no equation", "stuck at `spin`, which may not
end".

### K3. In runtime code

A `const` value stands where a value of its type is expected, and the code
receives the value form:

- class `*`: an immediate at each mention; a record of `*` fields is its
  fields as immediates; a function is its code address. A `const` of more
  than a few words, a table, is copied at each mention; to read it in
  place the program binds the frozen reader, `table = ref const
  crc_table();`, static data (`lends.md` L8). A string literal is such a
  reader already, `ref Str` (`extern.md` E3);
- class `1`: a fresh value at each mention, consumed once as any `1`. It
  is always a constructor with no token inside, because a token has no
  value form;
- class `0`: nothing at runtime, as today, but the value is closed, so a
  type stuck on it has a layout and a `match` on it in runtime code is
  decided (K6).

### K4. A closed computation

A maximal subterm of runtime code, of class `1` or `*` in a runtime
position, that is closed and is not a value form is a **closed
computation**. Without `const` it is an error at that subterm:
"`crc_step(crc = 255)` depends on nothing: write `const crc_step(crc =
255)` for the checker to compute it, or give it an input". The same at
the top level. A value form is never an error, so `x = 4096`, `origin =
.Point(x = 0, y = 0)` and `f = function (n) { .Succ(n) }` write no
`const`. A call that reaches an `extern` with no equation, or a definition
that may not end, is not a closed computation: nothing could compute it,
so it runs as written, and there is no cliff to fall off.

"Maximal" means the `const` goes on the largest closed term:
`crc_step(crc = 255) + crc_step(crc = 1)` takes one `const` on the sum.
A runtime variable between two closed computations separates them, and
the fix is a binding: `k = const { crc_step(crc = 255) + crc_step(crc =
1) }; total = next + k;`. Several constants from one `const` are a tuple
and a pattern: `(mask, seed) = const (mask = low_bits(bits = 12), seed =
crc_step(crc = 255));`.

### K5. Lints

`const` inside `const`, `const` on a value form, and `const` on a term of
class `0` (a type, a proof, a `Nat`) add nothing and are errors, as a mark
equal to the class is (`lends.md` L8): one spelling. A term of class `0`
is the checker's by class; it never writes `const`. The one place `const`
says something about a `0` type is a key, and the one place it stands on
a value form is `ref const e`, where it makes the reader frozen.

### K6. Keys

A binder `name: const T` is a **key**. At a call it is written as an erased
binder is (`labels.md` N3): left out and found by unification, or `name =
e`. The term found or written has to be closed; one that mentions a
runtime variable of the caller is an error at the call, "`n` is a key:
give it a constant"; for an instance, "`ord` is a key: give it an
instance, `ord = ord.u64`", with the instances of that type in scope
listed. At the call a key is erased: nothing is passed, the instance is
chosen. The definition is compiled once per value of its keys, together
with its `Type` binders, and inside the body the key has the class of its
type and is a closed value: it stands as an immediate, a `match` on a key
of an inductive type is decided per instance and compiles to the branch
taken, a key of `u64` is compared, `n == 0`, and the `Dec` is closed
(K8), and a type stuck on it has a layout. `T: Type` and a binder of a
family of types are keys without the word, as section 5 already treats
them. A key of class `*`, `n: const u64`, is Rust's `const N: usize`; a
key of class `0`, `fields: const Tele`, is a value the layout of a
runtime binder may depend on; an instance of a trait, `ord: const
Ord(T)`, is a key whose fields are code addresses, so every call through
one is direct (`traits.md`). A default (`calls.md` C1) on a key is closed
by C1 and is allowed.

A definition has one body per distinct value of its keys reached from
`main`, as per `Type` argument, and that is code size: a key that takes
many values is an input, not a key. A self call, or a call inside the
cycle of forward declarations, passes every key unchanged, as it passes
`T` (LUS6004); a computation over a key's value is a `const`, not a
recursion.

### K7. The top level

There is no runtime variable at the top level, so every definition there
is the checker's. A definition of a value of runtime class is a value form
or writes `const`; a closed computation without `const` is the error of
K4, and a stuck `const` is the error of K2, both on the line. A
definition of class `1` at the top level is an error, as a declared one
is (`extern.md` E4): a top-level name is unrestricted (2.2), so each
mention would be a fresh resource from nothing (4.2); the module writes a
function, `stdin()`, one value with one owner. A mention of a top-level
definition that is not a function is its value form: an immediate, never
a call (section 5).

### K8. What the checker evaluates

- An extern of `machine.lus` applied to literals reduces to the value its
  equation names: `add_u64(4000, 96, p)` is `(4096, Refl)`, `lt_u64(3,
  4)` is `.Yes(p)`, and so for `sub_u64`, `half_u64`, `succ_u64`,
  `eq_u64`. `add_u64_checked(a, b)` reduces to `.Some((sum, Refl))` when
  the sum fits and to `.None(no_room)` when not, with `no_room:
  Not(Lt(add(nat(a), nat(b)), pow2_64))` in its type, so the `.None`
  branch carries its reason and the checker has no rule of its own for
  it. These join the names of 2.11 that the checker treats specially. The
  equality of the kernel changes with it: `nat(add_u64(1, 2, p).sum)` and
  `3` are equal by computation, not by the hypothesis `eq`.
- Any other `extern function` has no equation and never reduces: a
  `const` that reaches it is stuck at it, and a closed call of it in
  runtime code runs (K4). Whether a call reduces is read off signatures
  and never off a body.
- A definition that may not end never reduces (2.8). A `const` that
  reaches one is stuck at it, and a closed call of it runs.
- Everything else reduces as the checker reduces erased code today, now
  including bodies of runtime functions: `loop`, `match` on a `Dec`,
  tuples, field paths. Nothing here allocates: `alloc`, `read` and
  `write` take a permission or a `Ptr`, which no closed term has, so a
  `const` that reaches them is stuck at `alloc`, until the checker's
  memory is decided.

### K9. What stays

- `0` and R4 of `marks.md`: in a type or a proof every variable counts 0,
  and `const` is not looked at there either.
- The erased-definition inference of R5: a runtime mention of a `const`
  value is not "a runtime use of a name bound at `0`", so a definition
  that mentions one is not inferred erased by it.
- 2.7: a binding is transparent, which is what makes a bound closed term
  closed.
- Nothing about `1` and `*` in code that is not closed. What runs, runs.

## Before and after

```
// the top level today: a function with no arguments, called at each mention
limit: u64 = 4096;                     // v2 = call a_dlimit()
limit: u64 = 4000 + 96;                // add nowrap 4000, 96 inside a_dlimit
// after
limit = 4096;                          // an immediate
limit = const { 4000 + 96 };           // the checker reduces add_u64: an immediate 4096
limit = 4000 + 96;                     // error: depends on nothing; write const, or 4096

// a computed constant, top level or block
seed = const crc_step(crc = 255);      // the checker runs crc_step

scan = function (input: u64, n: const u64) -> u64 {
    step = const crc_step(crc = 255);  // an immediate
    next = crc_step(crc = input);      // runs
    base = crc_step(crc = n);          // error: closed (n is a key); write const
    bad = const crc_step(crc = input); // error: stuck at input
    total = next + const crc_step(crc = 1);
    ...
};
scan(input = x, n = 8);                // scan compiled for n = 8
```

## What is in the library

| what changes                                              | where            | how many |
|-----------------------------------------------------------|------------------|----------|
| `add_u64_checked` carries its refutation in `.None`       | `machine.lus`    | 1        |
| a top-level constant of runtime class                     | none today       | 0        |
| a closed computation in a body                            | `null()` twice in `chain.lus`, gone with `cells.md` | 0 |
| `pow2_64: Nat`                                            | unchanged        |          |

Nothing in `std/` or `examples/` writes `const` yet. The rules bite when
the first computed constant or the first key is written.

## What each document does

- `lang.md` 1.1: the second axis beside the class: `0` is "not in the
  running program", `const` is "known by the checker"; the table of the
  four combinations.
- `lang.md` 2.1: `const expr` in the grammar of `expr` and at the head of a
  binder's type; `const` in the reserved words.
- `lang.md` 2.2: K7.
- `lang.md` 2.3: K6, inside the rewrite `labels.md` asks for.
- `lang.md` 2.7: K4 for bindings and statements.
- `lang.md` 2.11: the names the checker treats specially gain the externs
  of K8, and `add_u64_checked`.
- `lang.md` 5: a mention of a top-level definition that is not a function
  is its value form; a definition is monomorphized over its keys as over
  its `Type` binders; a `match` on a key compiles to the branch taken.
- `lang.md` 8: three errors, with codes in family 2 when folded: a closed
  computation without `const`; a stuck `const`, naming the head; a key
  given a term that is not closed. And one limit, in family 9: the
  evaluation of a `const` cut short.
- `rationale.md` 1.1, 2.2, 2.3, 2.7, 2.11, 5: the reasons above, and the
  list of what was tried.
- `std/machine.lus`: `add_u64_checked` with `no_room` in its `.None`.
- Compiler: the normalizer of `lus_kernel` evaluates runtime code that is
  closed, `loop` included; the reduction rules of the machine externs;
  the elaborator refuses a closed computation without `const`; the
  lowering of `global_value` emits the value form as operands instead of
  an instance of a function with no arguments; the instance key includes
  the values of the keys.

## Open

- Nothing. Two questions were open and are closed. A limit on the
  checker's evaluation: yes, a code of family 9 (a limit of the compiler,
  section 8) that names the `const`, since termination is proved and a
  `const build(2^40)` ends in years; Zig cuts at a branch quota, and
  Lean's kernel has no cut. Whether "may not end" should be in a
  signature: no, 2.8 and `rationale.md` 2.8 rejected a word on
  definitions, and K2's message names the `unbounded` loop.
