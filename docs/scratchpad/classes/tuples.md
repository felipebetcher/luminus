# Tuples without the keyword, and `=` for an argument by name

Depends on `marks.md`: binders carry no mark, so a binder is `name : expr`.
Where `marks.md` and `extern.md` write `tuple (...)` or `tuple out (...)`, read
the spelling of this file. T2 and T3 are superseded by `labels.md` N3 to
N5; T1 and T4 stand. Which spelling the examples use is in the README.

## Decision

- A tuple type is `( binder, binder, ... )`. The word `tuple` goes.
- A field of a tuple type mentions an earlier field bare, as a parameter
  mentions an earlier parameter. A tuple type has no self name.
- An argument given by name is `name = expr`; a field bound by name in a
  pattern is `name = pattern`. Which entries a list writes, and the pun
  `name` for `name = name`, is `labels.md` N2 to N5.
- `:` is followed by a type, everywhere. `=` is followed by a value or a
  pattern, everywhere.

## Why

`(x: u64, y: u64)` already reads as a type: a list of binders is what a
parameter list is, and a parameter list is a telescope. The keyword was doing
two jobs. It told the type from the value, because `x: u64` was also how an
argument went by name, and it carried the self name, `tuple out (...)`, which
was the only way to mention a field. Both jobs go to something the language
already has: `=` for "this name gets this value", as in a binding
`x: T = e;` and in a loop state `i: u64 = 0`; and bare mention of an earlier
name, as in `function (T: Type, ptr: Ptr(T), stored: T, ...)` and in
`vec(base: Ptr(T), ..., perm: ArrayPerm(T, base, ...))`.

Rationale 2.13 rejected bare mention: results reuse parameter names because of
rebinding, so a field could hide a parameter in silence. The library was
checked for the case. Of the 21 tuple types with a self name in `std/` and
`examples/`, none mentions a field whose name is also a parameter in scope.
The hazard is possible and never happens, and a field is structural, so
renaming it costs nothing. That is the price, and it is the same price a
parameter or a constructor field already pays.

## Rules

### T1. The tuple type

```
( binder, binder, ... )         binder ::= name : expr
```

Two binders at least. `(e)` is an error and `{ e }` groups
(`punctuation.md`), `(x: u64)` is an error (no tuple of one, as today), and
`()` does not exist (as today). A mark of `marks.md` goes in front when it
changes the class the fields give: `0 (got: T, same: Eq(T, got, stored))`
is a ghost pair. A number is never applied, so `0 (` is a mark and not a
call, exactly as `0 Type` is.

A later binder mentions an earlier one bare. Names resolve lexically, the
innermost first, as everywhere else: a field with the name of something
outside hides it from that point to the end of the tuple. To reach the outer
name, rename the field. There is no self name and no `self.field`.

```
(got: T, same: Eq(T, got, stored), perm: CellPerm(T, ptr, uninit, whole))
(ptr: Ptr(T), block: Block(T, ptr, 1), perm: CellPerm(T, ptr, uninit, whole))
(region: Region, heap: Heap, pools: Pools(region))
```

Equality is structural, up to renaming of fields, as today. Paths,
`result.ptr`, layout and "not a resource" are as in 2.13 today.

### T2. The tuple value and the argument by name

```
( arg, arg, ... )               arg ::= expr | name = expr | name
```

Which entries a tuple value writes is decided by the class of the tuple
type, `labels.md` N2 to N4. `=` is the spelling of "by name" in a call and
in a loop call too: `vec.new(mut heap, cap = 16, T = u64)`.

`=` is not an operator of expressions and a statement never stands inside
parentheses, so `name = expr` in a list is unambiguous. `==` is another
token.

### T3. The pattern

```
field ::= pattern | name = pattern
```

`le_step(rest)`, `is_cons(same, item = first, tail)`,
`(opened, content, others) = pool.open(pools, handle.share);`,
`(opened, content, others = rest) = pool.open(pools, handle.share);`.
The last one has two `=` on the line, the one inside the pattern and the
one of the binding. Inside the list the label is on the left, as in a
call: the field `others` is the pattern `rest`. The entries follow the
class of the tuple (`labels.md` N5); a module's follow `modules.md` M3.
`tail` in `is_cons` is an implicit field written `tail = tail`: an
implicit binder has no pun (`labels.md` N3).

### T4. Type or value, by the token

A parenthesized list that stands as an expression or as a pattern is read
as follows, and the parser decides alone (a parameter list or a loop head
is after its keyword and mixes the forms):

| entries                          | what it is                              |
|----------------------------------|-----------------------------------------|
| every entry `name : expr [= expr]` | a tuple type (T1); `= expr` is a default |
| bare entries, `name = expr`, `name = pattern` | a tuple value (T2), or a pattern (T3) |
| an entry with `:` beside one without | a syntax error                      |
| one entry, no `:`                | an error: `{ e }` groups (`punctuation.md`) |
| one entry with `:`               | an error: no tuple of one               |

Nothing depends on the expected type, and the parser does not match
entries to fields. A tuple type where a value is expected is a type error
with its own message: "a tuple value writes a runtime field as `name =
value`". A default on a tuple field, `(state: S, A: const Allocator(id) =
malloc)`, is the default of `calls.md` C1: a tuple type is a callee
(`labels.md` N2).

### T5. Removed

- The word `tuple`. It leaves the reserved words.
- The self name of a tuple, `tuple self (...)`, and `self.field` inside a
  tuple type.
- `name : expr` as an argument by name, and `name : pattern` in a pattern.
- The sentence of 2.13 "Constructor fields keep the older convention": there
  is one convention now.

## Before and after

```
// take_cell, memory.lus
-> tuple out (1 got: T, same: Eq(T, out.got, stored), 1 perm: CellPerm(T, ptr, uninit, whole))
-> (got: T, same: Eq(T, got, stored), perm: CellPerm(T, ptr, uninit, whole))

// alloc_cell, memory.lus
-> tuple (1 heap: Heap, 1 cell: Option(tuple out (* ptr: Ptr(T), 1 block: Block(T, out.ptr, 1), 1 perm: CellPerm(T, out.ptr, uninit, whole))))
-> (heap: Heap, cell: Option((ptr: Ptr(T), block: Block(T, ptr, 1), perm: CellPerm(T, ptr, uninit, whole))))

// open_pools, pool.lus
-> tuple out (region: Region, 1 heap: Heap, 1 pools: Pools(out.region))
-> (region: Region, heap: Heap, pools: Pools(region))

// a parameter of function type, lang.md 2.13
* make: function (1 state: S) -> tuple (1 state: S, 1 value: T),
make: * function (state: S) -> (state: S, value: T),

// a call and a pattern; the rest is in labels.md, "Before and after"
(heap, made) = vec.new(heap, 16, T: u64);
(heap, made) = vec.new(heap, 16, T = u64);

is_cons(same, item: first, tail: tail) = chain_cons(pile.chain, has_node);
is_cons(same, item = first, tail = tail) = chain_cons(pile.chain, has_node);
```

The marks in the first four lines follow `marks.md`: none on binders.

## What is in the library

| what changes                          | where                                   | how many |
|---------------------------------------|-----------------------------------------|----------|
| `tuple (` becomes `(`                 | `std/`, `examples/`                     | 24       |
| `tuple out (` becomes `(`, `out.` goes | `std/`, `examples/`                    | 21       |
| `name: e` becomes `name = e` in calls | 7 files, most in `vec.lus`              | about 20 |
| `name: p` becomes `name = p` in patterns, `name` when `p` is `name` and the field is named | `chain.lus`, `rc.lus` | 3 |

The loop states of `binary_search.lus`, `lower: u64 = 0`, already have the
shape `:` type, `=` value, and do not change.

## What each document does

- `lang.md` 2.1: the grammar lines for the tuple type, the tuple value, `arg`,
  `field` and the reserved words. The sentence "`(e)` is grouping" goes
  (`punctuation.md`). Add: "`:` introduces a type; `=` introduces a value
  or a pattern."
- `lang.md` 2.3: "passed by name" shows `T = u64`; the example
  `f(item = uninit, T = CellState(T))`.
- `lang.md` 2.6: `.LeStep(rest)`, `.LeStep(rest, k = k)`, and every pattern
  with a field by name.
- `lang.md` 2.13: rewrite. The type is a list of binders in parentheses; a
  later field mentions an earlier one bare; no self name; type and value told
  by the token; the constructor paragraph goes.
- `lang.md` 3.3, 4.x, 5: every `tuple` in an example, 36 mentions in all.
- `lang.md` 8: LUS2008 as is; LUS2009 as is; one new error for a tuple type
  where a value is expected (T4), and one syntax error for `:` and `=` in one
  list.
- `rationale.md` 2.13: "named through the self name, never bare" becomes its
  opposite, with the count from the library as the reason and renaming as the
  remedy. "`tuple` is a keyword" goes; what it rejected, a `type` with a field
  list, stays rejected for the same reason. "No `()` for `Unit`" stays. Add
  the reason for `=`: `:` and `=` already split type from value in bindings
  and loop states, and one token that reads two ways was the only reason the
  keyword was needed.
- `rationale.md` 2.3: why `=` and not `:` for an argument by name.
- `std/`, `examples/`: the table above.
- Compiler: the parser reads `(` by T4; the resolver treats a tuple field as
  a binder of the telescope, not a path through a self name; the checker's
  "no parameter of that name with a default" reads `=`.

## Open

- Nothing. `(x = 1, y = 2)`, a value naming its fields, was open here and
  `labels.md` decided it: a field is named by the class of the callee (N2).
