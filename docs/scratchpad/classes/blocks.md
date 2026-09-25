# Blocks: `;` discards, and the last expression is the value

Independent of the other files. Which spelling each file's examples use is
in the README, "Decided and not written yet".

## Decision

- `block ::= { stmt* [ expr ] }`. A block whose last item is an expression
  without `;` has that expression as its value. A block that ends with `;`,
  or is empty, has no value.
- A `function` without `-> expr` has no value, and its body has none. A
  call of it is a statement.
- A definition keeps its `;`: `name = expr ;`, including one whose body
  ends in `}`.
- A block with no value where one is expected, and a block with a value
  where none is expected, are two errors, each saying what to add.

## Why

Today every statement ends with `;`, the last one included, and "the value
of a block is its last statement". So `{ succ(n); }` is a lambda body worth
`succ(n)`, and there is no way to write a block that is worth nothing. Two
things ask for one now. `lends.md` makes a function that only reads what
it is lent and makes nothing, `puts(ref host, "hello");`, a body with no
value. And the branch
form of `match.md`, `pattern { stmt* }`, put `{ e; }` around every
one-expression branch and `};` around every nested `match`.

The rule of Rust answers both: `;` discards, no `;` is the value. `{ .zero }` is a branch, `{ e; }`
is a statement with nothing after it, and a body that ends in `;` has no
value, which is Rust's `()`.

What was considered and not taken: keeping "the last statement is the
value" and adding a form for "no value", which would be a second spelling
of `;`; and inferring "no value" from the expected type alone, which would
make `{ e; }` mean two things by context.

## Rules

### B1. Grammar

```
block ::= { stmt* [ expr ] }
stmt  ::= pattern = expr ;
        | name : expr = expr ;
        | pattern = expr else { branch* } ;
        | expr ;
```

A `match`, a `loop` or a call as the last item without `;` is the value of
the block. With `;` it is a statement. A last expression that has no
value, a `match` or a `loop` whose branches have none or a call of a
function without `->`, gives the block no value and needs no `;`: a body
that ends in a valueless `match` ends in `}`, not `};`.

### B2. Value

A block with a last expression has its value and its type. A block that
ends with `;`, or with a binding, or is empty, has no value. A statement
`expr ;` discards its value, and the usage rules of 2.6 and 2.10 apply to
what is discarded as they do today: a `1` value that nothing else uses is
the usage error, a `*` or `0` value is dropped.

A `match` used as a statement is one whose every branch has no value; a
`match` used as a value is one whose every branch has one, and they agree.
A `match` with no branches agrees with both.

### B3. Functions and lambdas

`function (binder, ...) { stmt* }` without `-> expr` has no value. Its
body has no value, and a call of it is a statement: `puts(ref host, "hello");`.
`main` becomes `function (host: ref Host)`, by `lends.md`. Such a function
runs: its type is not class `0` (`marks.md` R1).

A lambda takes its type from context, and with it whether it has a value.

### B4. Errors

- LUS2012 becomes "a block has no value, and a `T` is expected here": the
  block, and the `;` or the binding it ends with. The fix is to drop the
  `;` of the last expression or to add one.
- A new error, "a block has a value, and none is expected here": the
  expression, and the function or the branch that expects none. The fix is
  a `;`, or a `-> T` on the function.

### B5. What stays

- `;` after a definition, `name = expr ;`, whatever the expression ends in.
- `;` after every binding and every statement.
- The rule that a block is the only sequencing construct, and that its
  order is textual.

### B6. Removed

- 2.7 loses "its value is its last statement". 2.1 loses "`;` ends a
  statement, including a definition whose body ends in `}`" and gains "the
  last expression of a block has no `;`; a definition keeps its `;`".

## Before and after

The `half` of `match.md` shows the `;` rule at work on nested matches.

```
// vec.lus, a lambda
cong(len_contents(items: tail), f: function (n) { succ(n); })
cong(len_contents(items = tail), f = function (n) { .succ(n) })
```

```
// lends.md, a body with no value
pub free = function (T: Type = _, A: Allocator = _, vector: Vec(T, nil, A), state: mut A.State) {
    .Vec(_, _, buf, _, _, _) = vector;
    A.free(mut state, buf);
};
```

## What is in the library

| what changes                                   | where              | how many            |
|------------------------------------------------|--------------------|---------------------|
| the last `;` of a body, a lambda, a branch goes | every `.lus`       | every block         |
| bodies with no value                           | with `lends.md`    | every function that makes nothing |

## What each document does

- `lang.md` 2.1: the grammar of `block` and `stmt`; the sentence on `;`.
- `lang.md` 2.5: a `function` without `->`.
- `lang.md` 2.7: rewrite the value paragraph: B2.
- `lang.md` 2.14: a loop body is a block; its exit value is the block's.
- `lang.md` 8: LUS2012 reworded; the new error.
- `rationale.md` 2.7: the reason above; rejected: a form for "no value",
  and inference from the expected type.
- `std/`, `examples/`: the table.
- Compiler: the parser reads an optional last expression; the elaborator
  checks a block against "a value of `T`" or "no value".

## Open

- Whether a statement `expr ;` whose value is `*` should warn. Today it
  does not, and nothing here changes that.
