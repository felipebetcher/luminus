# Calls: a written default on a parameter

Depends on `marks.md`: a parameter's class is the class of its type, so a
signature says which parameters are erased. Uses `tuples.md` (`name = e`
for an argument by name) and `labels.md` (what a call writes). Which
spelling the examples use is in the README.

## Decision

- A parameter written `name: T = e` has a default. A call leaves it out,
  and the argument is `e`; or writes it, `name = e'`.
- A default goes on a parameter of class `0`, or on a key (`const.md`
  K6): what is left out has no bits, or is chosen by the checker.
- The same holds for constructor fields, tuple fields, lambda binders and
  loop states.
- `_` as an expression is allowed in an erased position only. In a runtime
  position it is an error: a value that runs is always written.

## Why

A written default covers what the checker cannot find but the author can
write once. The fuel is the case: every caller of a function with a fuel
writes `wf_nat()`, a value that says nothing, and the checker has no rule
that finds an `Acc`. With `fuel: Acc(Nat, Lt, m) = wf_nat()` the caller
writes nothing, and nothing about `Acc` is built into the checker. Python,
Kotlin and Swift write a default as `name: T = e`, and every reader of
those knows that such a parameter may be left out.

Nothing of this runs. A default is on class `0` only, so a left-out
argument has no bits, and a written default is a value the checker reads.
`cap: u64 = 16` would be an expression evaluated where no call writes it,
against "what you read is what runs". A key is the one runtime binder
with a default, `A: const Allocator(id) = allocator.malloc`, because its
value is chosen by the checker and compiled in (`const.md` K6).

## Rules

### C1. The default

```
binder ::= name : type [ = expr ]
```

`name: T = e` needs `T` of class `0`, a type, an index, a proof, a fuel, or
`const T`, a key. On any other runtime parameter it is an error: "`u64`
runs; a value that runs is written at the call". `e` is an expression
checked at the declaration under the parameters before it, and only
those: a telescope has no other order. A binder with a default is never
positional: it is left out or written by name (`labels.md` N4).

A `type` may default a parameter for its uses as a type of a value,
`Vec(T, items, A: Allocator = allocator.malloc)`: the default is part of
the declaration, and `Vec(u64, items)` as a type is
`Vec(u64, items, allocator.malloc)`.

### C2. At a call

A defaulted parameter is left out, and the argument is `e`; or it is
written `name = e'`, where `labels.md` N3 and N4 put the implicit
entries. It is never found by the checker: a parameter that the checker
should find has no default, and being erased is enough (`labels.md` N6).

### C3. A written default and recursion

A call from inside the definition's own body, `self`, a label, or a call in
its cycle of forward declarations (2.2), that leaves out a parameter with a
written default, asks the checker as an implicit slot does and does not get
`e`. Inside, the other arguments have moved, and the value for a fresh call
almost never fits: `wf_nat()` at a recursive call would be a new fuel and
not a piece of the old one, and the call would not be structural. The
message then says to write the argument: `fuel = fuel.below(p)`.

### C4. Loop states

A state is a parameter of the loop (2.14), and its `=` is where it starts.
Four forms:

- `name`: starts from the variable of the same name, with its type, as
  2.14 says: a pun on the entry.
- `name: T`: on a runtime state, the pun with its type declared; on a
  state of class `0`, found by the checker at the entry and at every
  `self`, which leaves it out (`labels.md` N7). An invariant,
  `inv: Eq(Nat, add(k, j), m)`, and an index that the other states fix,
  `j: Nat`, are written this way, with nothing at any `self`.
- `name = e`: starts at `e`, with the type of `e` as it stands.
- `name: T = e`: starts at `e` at the type `T`.

At every `self` a state that runs is given, `name = e'`, and an erased
one is left out and found, or given (C3).

### C5. No hole in a runtime position

`_` as an expression stands only where nothing runs: a proof, an index, a
type, an erased argument. In a runtime position it is an error, and the
message shows the value that unification would have given, so the
program writes it: "write `head` here". `_` in a pattern still ignores a
field.

Today a runtime hole is unification only (2.3), so it never guesses: the
value is forced by the types of the other arguments. It is still a value
that runs and is not written, and three things follow. It can hide work:
`write(_, perm, value)` with `perm` over `at(base, i)` computes the address
where nothing says so. It can consume an owned value that no line names, and
the error for a second use points at a use nobody wrote. And it moves with
the types: change the signature that made `perm`, and the same `_` is
another value, while the call reads the same. No systems language infers
a value that runs. Rust has `_` in types and patterns only; in Haskell `_`
in an expression is a typed hole, always an error that shows the type; C,
Go, Swift and Zig have nothing of the kind. The languages that do infer
one show the cost: Scala's implicit values, found by type in scope, are
the known case of a value that changes when an import does, and Haskell's
dictionaries are values that run and are never written. Agda, Coq and
Lean fill `_` anywhere by unification, and they are proof assistants,
where what runs is not the point.

The library has none: every `_` passed as an argument in `std/` and
`examples/` is in an erased position.

### C6. Removed

- `= _`, the count rule, and the removal of the "occurs later" rule: undone
  by `labels.md` N4 and N8.
- A hole in a runtime position (C5). The two rules of 2.3 on a runtime
  unknown, that it never takes the extra step and that it is solved only by
  what holds where it stands, have nothing left to apply to if `_` was
  their only source. To check in the elaborator before they go.
- Nothing else. `_` as an argument stays the hole of 2.3, in any erased
  position: `le_trans(_, bc)` when `ab` is positional and the caller wants
  the checker to find it for this one call.

## Before and after

```
// a fuel, recursion.md
walk = function (node: Ptr(Node), rest: List(u64), fuel: Acc(Nat, Lt, length(rest))) -> u64 {
    ... self(next, tail, fuel.below(shorter(tail))) ...
};
walk(head, items, wf_nat());
walk = function (node: Ptr(Node), rest: List(u64), fuel: Acc(Nat, Lt, length(rest)) = wf_nat()) -> u64 {
    ... self(node = next, fuel = fuel.below(shorter(tail))) ...        // rest is found from fuel
};
walk(node = head);
```

A loop whose invariant is a state with no start value is the example of
`recursion.md` S7.

## What is in the library

| what changes                                          | how many |
|-------------------------------------------------------|----------|
| calls to a function with a fuel lose `wf_nat()`       | the ones `recursion.md` writes |
| `_` in the place of an argument, patterns included    | about 35, unchanged |

## What each document does

- `lang.md` 2.1: `= expr` on a binder is a default; the grammar line is
  `labels.md`'s.
- `lang.md` 2.3: C1 to C3, inside the rewrite `labels.md` asks for.
- `lang.md` 2.4: a `type` whose parameter has a default.
- `lang.md` 2.14: states, C4.
- `lang.md` 2.3: "In a runtime position that is all it tries" becomes "In a
  runtime position a hole is an error"; `rationale.md` 3.1, "in a runtime
  position a hole is still unification only", says why it is now an error.
- `lang.md` 8: a new error for a hole in a runtime position, with the value
  unification gives; "a default on a runtime parameter".
- `rationale.md` 2.3: the written default and the fuel; a hole never runs;
  the default of Python, Kotlin and Swift. Rejected: a rule that finds
  `Acc(Nat, Lt, n)` as `wf_nat()` (knowledge of `Acc` built into the
  checker, and only for `Nat`); `= _`, in `labels.md`'s entry.
- `std/`, `examples/`: the table above.
- Compiler: the parser reads a default in a binder; the elaborator fills a
  left-out defaulted slot with `e`, or asks the checker as C3; the
  declaration check refuses a default on a runtime binder that is not a
  key.

## Open

- Nothing. Whether a default may mention the parameters after it was open
  and is closed by C1: only the ones before it, as every type in a
  telescope.
