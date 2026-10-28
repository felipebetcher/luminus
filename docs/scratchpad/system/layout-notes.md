# The layout of a sum over a variable

The work stopped before any rule was written. The refined rule, as it was
asked, is unsound. Nothing in `lang.md`, `rationale.md` or the checkers was
changed.

## The disagreement, reproduced

```
(Ref) = std.memory;

none_filled = function (T: 1 Type) -> Filled(.None, T = Option(Ref(T))) { _ };
```

`lus check --root std=std main.lus` gives LUS7001: the core accepts, the
kernel refuses. The core's reading of `Filled` (`lus_core/src/filled.rs`)
decides by `holds_array`, which never asks whether the layout computes, and
writes `filled_no_array` with `.Refl` of `has_array(layout(T))`. Under the
rule as it stands, `layout(Option(Ref(T)))` is stuck in conversion, so that
`.Refl` does not check. The core is the one in error today. Not fixed: which
way it is fixed depends on the rule chosen below.

## The case that stops the refinement

The rule asked for two conditions: every pair of result types unifies, or
does not, whatever the parameters; and every field of every constructor has
a layout known whatever the variables. Both hold here:

```
(size) = std.memory;

Void = 0 type { };
Here = 0 type { Here };

W = type (T: 0 Type) {
    A(x: T),
    B(n: u64),
};

at_void: Eq(size(W(Void)), 8) = .Refl;
at_here: Eq(size(W(Here)), 16) = .Refl;
```

Both facts check today. `A` and `B` both give `Self(T)`, so they unify for
every `T`. `x: T` is of class `0` for every `T: 0 Type`, so its layout is
erased whatever `T`; `n` is a `u64`. Under the two conditions, `W(T)` would be
laid out in a generic function as two constructors under a tag, 16 bytes,
and `function (T: 0 Type) -> Eq(size(W(T)), 16) { .Refl }` would check. At
`T = Void` it gives `Eq(size(W(Void)), 16)`, where `size(W(Void))` computes
to 8: a proof of `Eq(8, 16)`.

The cause is the shape of section 5 "a type of several constructors of
which every one but one has a field of a type of no constructor is laid out
as that one alone". Whether a constructor is ever built is a third question,
beside the tag and the fields. A field whose type is a variable, or a call
stuck on one, may become a type of no constructor once the variable has a
value, and the field need not be in the program for it: `x: 0 T` with
`T: Type`, or `rest: 0 Later(kept)` of `Reply` in `driver.lus` with `Later`
the function `function (kept) { Void }`, do the same.

## What would close it

A third condition: whether each constructor is built is the same whatever
the variables. A field of any constructor, held at `0` or not, whose type is
a variable, an application of one, or a call stuck on one, leaves the type
stuck. A field whose type has a closed head (a `type`, `Ref`, `Array`, an
integer, a tuple type) is decided: `holds_nothing` in both checkers reads
only the declared constructors of the head, never the indices, so the answer
does not move under a substitution.

With it, the rule still reaches `Option(Ref(T))` and `Result(Ref(T), E)` of a
closed `E`, and `Option` of a record laid out for every parameter, as
`Option(Vec(T, items, id))`. `W(T)` stays stuck.

`Step(Later)` of `driver.lus` is reached by no form of the rule: `Wait`
holds a `Request(Later)`, whose `Resume` holds `rest: Later(kept)` in the
program, a field whose layout reads a variable. `Request(Later)`,
`Raced(Later, ..)`, `Reply(Later, ..)` and `Wake(Later, ..)` are stuck for
the same reason.

## Left to decide

- Whether to write the rule with the third condition. Every other part of
  the work (the rule in 2.10 and its table row, the rationale entry, the
  kernel's `several`, the core's `former` with one reading in and out of
  conversion, the fixtures) waits on it.
- Where the core's `Filled` reading should ask that the layout computes, so
  that it refuses what the kernel refuses under whichever rule is chosen.
