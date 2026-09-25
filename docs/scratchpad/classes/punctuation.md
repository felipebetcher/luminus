# Punctuation: `{ e }` groups, and constructors are a list

Depends on `blocks.md` (a block of one expression has that expression as
its value) and `tuples.md` (a parenthesized list is a tuple type, a tuple
value or a pattern). Independent of `const.md`, which writes its examples
this way.

## Decision

- `(e)` is not grouping. `{ e }` groups: it is a block with one expression,
  and its value is `e`. `mid = lower + { upper - lower } / 2;`.
- A parenthesized list of one entry is an error (P3).
- A block, a `match` or a `loop` is never the head of a call or of a path:
  its `}` ends the expression.
- The constructors of a `type` are separated by `,`, with a trailing `,`
  when the list breaks lines: `type { pub None, pub Some(value: T), }`.

## Why

Two rules of punctuation are enough for the whole language, and both exist
already: `;` ends a statement, `,` separates the entries of a list. A
constructor is an entry, like a binder, a field or an argument, and every
other list is written with `,`; with `;` the body of a `type` reads as a
block, and a block is another thing (`blocks.md`). Rust's `enum { A, B(u32)
}` and Zig's `union(enum) { a, b: u32 }` are lists too.

`(e)` was a third reading of `(` beside the tuple type and the tuple value
(`tuples.md` T4). A block already groups, so the reading goes, and `(`
opens a list and nothing else. Rust allows `(e)`, but Rust also has `{ e
}` with the same value, and here one spelling is the rule.

## Rules

### P1. Grouping

```
block ::= { stmt* [ expr ] }         blocks.md B1
```

`{ e }` is a block whose value is `e`. An operator in the tail expression
of a block is hoisted in front of that expression, after the block's own
statements, so its equations stay in scope where the names it mentions
are: `.Some(x) { x + 1 }` binds `t1 = add_u64(x, 1, _)` inside the branch.
A block with no statement is transparent: its operators are hoisted in
front of the statement the block stands in, so `{ upper - lower } / 2`
binds `t1 = sub_u64(upper, lower, _)` first, as `(upper - lower) / 2`
did, and the equation of `t1` stays a hypothesis for the rest of the
statement, which the measure of `binary_search.lus` reads. The line
`( expr )` leaves the grammar of 2.1.

A block, a `match` or a `loop` is never the head of a call or of a path:
`{ f }(x)` and `{ x }.f` are errors, and `}` ends the expression. Without
this, `match v { .A { x } .B { y } }` would read `{ x }.B` as a path and
`{ x } (a, b) { ... }` as a call, because a branch has no separator
(`match.md` M1). A computed function is bound before it is called:
`h = compose(f, g); h(x)`.

### P2. Constructors

```
type [ Self ] [ ( binder, ... ) ] { ctor, ... }
ctor ::= [pub] Ctor [ ( binder, ... ) ] [ : expr ]
```

`,` between constructors, a trailing `,` when the list breaks lines and
none when it fits on one, as `rustfmt` formats a list (README).

### P3. Errors

- `(x)`: "a list of one entry is not a value: write `{ x }`". The row "one
  entry, no `:`: grouping" of `tuples.md` T4 becomes this error.
- `;` after a constructor: "constructors are separated by `,`".

### P4. Removed

- "`(e)` is grouping" in 2.13 and in `tuples.md` T1 and T4.
- `;` after a constructor in 2.4 and in every `type` of the library.

## Before and after

```
// lang.md 2.12, binary_search.lus
mid = lower + (upper - lower) / 2;
mid = lower + { upper - lower } / 2;

// prelude.lus
pub Option = type (T: Type) {
    pub none;
    pub some(1 value: T);
};
pub Option = type (T: Type) {
    pub None,
    pub Some(value: T),
};

Color = type { pub Red, pub Green, pub Blue };
```

## What is in the library

| what changes                          | where                        | how many |
|---------------------------------------|------------------------------|----------|
| `(e)` becomes `{ e }`                 | `lang.md` 2.12 and 2.14, `binary_search.lus` | 3 |
| `;` after a constructor becomes `,`   | every `type` in `std/`, `examples/`, `lang.md` | every constructor |

## What each document does

- `lang.md` 2.1: the grammar line `( expr )` goes; `type` and `ctor` take
  `,`; a block, a `match` or a `loop` is never the head of a call or a
  path.
- `lang.md` 2.4: every example; the sentence on the separator.
- `lang.md` 2.5: "the result type goes in parentheses" for the outer
  function of `function (x: A) -> function (y: B) -> C { ... }` becomes
  `-> { function (y: B) -> C } { ... }`, a block whose value is a type, or
  a named type.
- `lang.md` 2.12: the example `mid`, and the hoisting rule for a block's
  tail expression (P1).
- `lang.md` 2.13: "`(e)` is grouping" goes; a list of one entry is an
  error.
- `lang.md` 8: the two errors of P3.
- `rationale.md` 2.4 and 2.13: `;` for statements, `,` for lists; one
  spelling for grouping.
- `std/`, `examples/`: the table.
- Compiler: the parser reads `,` between constructors and refuses `(x)`
  with the message of P3.

## Open

Nothing.
