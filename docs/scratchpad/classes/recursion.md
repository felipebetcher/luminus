# Recursion: `self`, `Self`, labels, nested loops, and termination without `decreases`

Depends on `marks.md` (no marks on binders), `tuples.md` (tuple spelling,
`=` for an argument by name), `calls.md` (a written default) and
`labels.md` (a named slot of class `0` the call leaves out). The
nested-loop example relies on `holes.md` for the facts that `yes(_)`
leaves in scope. Which spelling the examples use is in the README.

## Decision

- `self` is a reserved word naming the innermost `function` with a declared
  type or `loop`. `Self` is a reserved word naming the innermost `type`. They
  are the way to recurse.
- The optional name after `function`, `type` and `loop` stays, as a label for
  what is not innermost. A name never mentioned is an error.
- A lambda and a tuple bind neither word.
- A `loop` that is the last statement of a loop body has its tail positions
  counted as tail positions of that body. A call to the outer loop's name
  from there is a jump to its head.
- `decreases` goes. A definition that calls itself terminates by structural
  recursion, and a `fuel: Acc(...)` is an ordinary state or parameter. When
  no parameter is structural, the checker infers the measure that
  `decreases _` infers today and synthesizes the fuel. Else `unbounded`, on
  a loop. Else an error.
- `unbounded` stays as it is: on a `loop` only, after the state list.
- A `loop` has no result type of its own. Its result is the expected type,
  the same at every turn. What the result depends on from turn to turn is a
  state, written `inv: ...` with no start value (`calls.md` C4).
- A fuel parameter of a function is `fuel: Acc(...) = wf_nat()`, and the
  callers write nothing (`calls.md` C3).

## Why

Every recursive definition in the library names itself with its own
definition name, `add = function add(`, `List = type List(`. The name
carries no information, and it is one mechanism per former for one idea.
Rust has `Self`; every language with labeled loops has the label optional
and rare. Here the name is `self` seen
from inside, and it is written only when something nested has to reach past
the innermost thing.

`decreases m` is defined in 2.14 as sugar: a state `fuel: Acc(Nat, Lt, m)`
that starts at `wf_nat()` and that every call passes as `below(_)`. The
prelude writes that by hand in `acc_below` and `lex_acc`, so the language
already has both spellings side by side. The general case, any type and any
order, has no sugar and no keyword: `Acc` is a library type, and the one
termination rule of the core, "every self call passes a piece of a
parameter", is what accepts `fuel.below(p)`. The keyword only covered `Nat`
and pairs of `Nat`. It goes, and what it hid becomes what is written, or
what the checker finds by itself. Nothing of it runs: `Acc` has one `0`
field, the lemmas are class 0, and a self call in tail position is a jump.

## Rules

### S1. `self` and `Self`

`self` is the innermost enclosing `function (binders) -> T { body }` or
`loop (...) { body }`. `Self` is the innermost enclosing `type`. Each is a
name for that thing inside its body, and only there, with the restrictions
of the self name today (2.5, 2.14).

A `type` inside the body of a function leaves the function reachable as
`self` and is itself `Self`. Two words for two kinds of thing, as in Rust.

### S2. The label

```
function [name] ( binder, ... ) -> expr { stmt* }
type [Name] ( binder, ... ) { ctor ; ... }
type [Name] { ctor ; ... }
loop [name] ( state, ... ) [unbounded] { stmt* }
```

The name is in scope inside the body and means what `self` or `Self` means
there, with the same restrictions. It is for a nested definition that needs
the outer one: a function inside a function, a type inside a type, a loop
inside a loop. A name that no nested definition mentions is an error, so the
habit `add = function add(` cannot come back and there is one spelling for
the innermost thing.

Mutual recursion is unchanged: a forward declaration `g: T;` (2.2), and the
forward-declared name inside its own cycle is read as the self name (2.4,
2.5).

### S3. What binds nothing

A lambda, `function (patterns) { body }`, takes its type from context and
does not recurse (2.5), so it binds no `self`. Inside a lambda, `self` is
the enclosing function, which is what every lambda in the library wants:
`acc(function (lower) { self(lower); })` in `acc_below`. A function that
must recurse on itself is written with a declared type, and that form binds
`self`. A tuple type binds nothing: there is nothing in it that calls.
Inside a lambda in a `loop`, `self` is the loop, and a lambda body is
never a tail position (2.14), so the call is LUS5002; the message says to
label the enclosing `function` to reach it.

### S4. Nested loops

The tail positions of a block are as in 2.14, with one line added: when the
last statement is a `loop`, the tail positions of its body. So a loop that
is the last statement of another loop's body may, in its own tail
positions, call the outer loop's name. That call gives every state variable
of the outer loop a value and jumps to its head, exactly as a call to the
inner loop's own name does for the inner one.

Nothing is added to the core. The outer body ends in a call to the inner
loop, in tail position; the inner body ends in a call to the outer, in tail
position. Two local functions that only tail-call each other are a cycle,
and section 5 compiles a call inside a cycle as a jump. The decrease owed
to the outer loop is `Lt` on its measure at its last entry, which the
index of its fuel fixes, whatever the inner loop rebinds. Owned state of
the outer loop reaches the jump through the inner loop's state, as at any
call. A call to the outer loop's label has the outer loop's result type,
which is the inner loop's expected type too. For the inner loop it is an
exit: it counts as a side that leaves in step 2 of S5, and its usage is
counted as an exit's. For the outer loop it is a call to its name and
owes the decrease of S5.

An inner loop that is bound to a name, `row = loop (...) {...};`, is not in
tail position and cannot jump: there is code after it waiting for `row`.
That is what a jump means, not a restriction. To run code after the inner
loop and also jump to the outer one, the code goes in the inner loop's
exits.

`break` and `continue` stay out. A labeled `continue` is the call above. A
labeled `break` is a value in tail position, as today.

### S5. Termination

A `loop` that says `unbounded` owes nothing and makes the definition
around it one that may not end (2.8); nothing is tried for it. A
`function` with a body, or a `loop` that says nothing, that calls itself
is accepted by the first of these that holds:

1. **Structural.** The checker takes the first parameter, in order, for
   which every self call passes a piece (2.8). A parameter or state
   `fuel: Acc(T, less, x)` is a parameter like any other, and `fuel.below(p)`
   is a piece of it: a piece of function type applied to arguments. So a
   loop over a list is structural on the list, and a loop over any
   well-founded order is structural on its fuel.
2. **Inferred measure.** Otherwise the checker tries the fixed list of
   `decreases _` in 2.14, in order: `sub(nat(b), nat(a))` for each test
   `a < b` in the body with a side that leaves; `nat(x)` for each `u64`
   state or parameter; `x` for each `Nat` one; `length(x)` for each `List`
   one. The first that goes down at every self call is the measure. The
   fuel is synthesized as the translation of 2.14 does today: a state or
   parameter `Acc(Nat, Lt, m)`, `wf_nat()` at the start, `below(_)` at each
   call. A caller of a function sees the declared parameters only. The
   list is finite and every check is decided, so this is a hole like any
   other.
3. **Error.** "Cannot prove that it ends": what was tried, the
   counterexample of the best candidate, and the two ways out: write a
   `fuel`, or `unbounded` on a loop.

A missing proof is never silent: 2 proves or 3 refuses. Step 1 searches
nothing, so the structural case pays nothing. Step 2 is the `Lt` that
`decreases` already checks today, plus the candidates that failed before
it, a small fixed number. Step 2 applies to a `function` as to a `loop`:
the fuel it finds is erased, so nothing that runs changes, and the one
consequence is the checker's, as with a written fuel (2.8): the function
is not unfolded past the point where it takes the fuel apart, and a
proof that needs to unfold it gets that in its error.

### S6. Writing the fuel

`Acc` and its constructor `acc(below: ...)` are in the prelude. With one
constructor, a path reaches the field (2.10): `fuel.below` is the function,
and `fuel.below(p)` with `p: Lt(m', m)` is the fuel for the next call, `y`
implicit. `acc(below) = fuel;` is not needed.

The measure is written once, where `decreases` wrote it, inside `wf_nat`:
`fuel = wf_nat(n = m)` in a loop head, and
`fuel: Acc(Nat, Lt, m) = wf_nat()` in a parameter list, where a call from
outside leaves it out and gets `wf_nat()` (`calls.md` C3). A recursive call
writes it, `fuel = fuel.below(p)`: the default is for a fresh call, and a
fresh fuel would not be a piece of the old one. Two measures: `fuel =
wf_lex(wf_nat, wf_nat, (a, b))`. Another order: the user's
`wf_before(x)`, one lemma, and the same shape.

For that, the start value of a state sees the states before it: in the
head of a loop, the states before a state are in scope in its start value
as variables and shadow the names outside; a state's own name in its start
value is the outer one, so `vector` is still `vector = vector`. The type
of the state is the type of its value under those variables, and the
entry checks it at the start values. So `fuel = wf_nat(n = m)` mentions
the state `i` inside `m`, and `fuel = wf_before(x)` the state `x`. 2.14
today evaluates every start value outside; this is the one change to it.

A written fuel is a parameter, so it is part of the function's type:
`walk` with `fuel: Acc(...) = wf_nat()` has three parameters and does not
fit a `function (node: Ptr(Node), rest: List(u64)) -> u64`, while the
same function with the fuel found by step 2 does. `decreases m` hid the
fuel in both cases; the loss is accepted, since the written fuel is there
to be read.

Write the fuel when the bound on the turns should be read in the source,
when the measure is not in the list of S5, when the proof of the decrease
is a lemma and not arithmetic, `fuel.below(shorter(tail))`, or when the
order is not `Lt` on `Nat`.

### S7. The result of a loop

A `loop` writes no result type. Its result is the expected type, and it is
the same at every turn: an exit gives a value of that type, and a `self`
gives what the next turn gives. With no expected type, the result is an
unknown made outside the loop, as for a `match` (`match.md` M2), and a
binding with a type gives one where it is needed: `index: u64 = loop
(...) { ... };`. Where no value is expected, every exit of the loop has
none and the loop is a statement, as a `match` is (`blocks.md` B2).

`-> T` on a loop read as the type of the loop, and it was not. `T` could
mention the states, and then it was the type of the loop's function at any
turn: the loop as a whole had type `T` at the entry values. That is an
invariant, the thing the checker cannot guess, and it is now written as
what it is: a state that holds at every turn.

```
// in an erased position: Vec here is the length-indexed list of the prelude, spec data
filled: Vec(T, m) = loop (k: Nat = m, j: Nat, acc: Vec(T, j) = nil, inv: Eq(Nat, add(k, j), m)) {
    match k {
        zero => acc,                                    // inv is Eq(Nat, j, m) here: 3.4 casts acc
        succ(rest) => self(rest, cons(item, acc)),      // j by unification, inv by 3.1 from the old inv
    }
};
```

`j` is found at the entry from `nil: Vec(T, zero)` and at each `self` from
the type of `acc`; `inv`, a state of class `0` with no start value
(`calls.md` C4), is proved at the entry, which 3.1 decides as `add(m,
zero) = m`, and at each `self` from the `inv` before it. At the exit it is
the equation that the cast of 3.4 uses. The power is the same as `-> Vec(T, add(k, j))`: that form owed a
conversion of the result at every `self`, and this one owes the invariant;
a result that depends on the states through a tuple or a function type
needed a written `cast` in both. Nothing runs: `inv` and `j` are class `0`.

### S8. `unbounded`

Unchanged (2.8, 2.14): a `loop` only, and a function that recurses without
a proof is the error that says to write a `loop`, so the stack grows only
where a proof bounds it.

### S9. Removed

- `decreases` as a reserved word, the clause `decreases m` on a `function`
  and on a `loop`, `decreases _`, `decreases (a, b)`, and the argument by
  name `decreases = proof` at a call. The exception in 2.1 that let this one
  argument use a reserved word goes with it.
- The self name as the only spelling of recursion. `function add(` for
  `add`'s own calls is an error under S2.
- `acc(below) = fuel;` as the idiom. The path does it.
- `ends` as a nonterminal of the grammar in 2.1. It named "`decreases m` or
  `unbounded`"; what is left is `[unbounded]`.
- `[-> expr]` on a `loop`. The result is the expected type (S7).

## Grammar

```
expr    ::= type [Name] ( binder, ... ) { ctor ; ... }
          | type [Name] { ctor ; ... }
          | function [name] ( binder, ... ) -> expr { stmt* }
          | function ( binder, ... ) -> expr                   function type
          | function ( field, ... ) { stmt* }                  lambda
          | loop [name] ( state, ... ) [unbounded] { stmt* }
          | self | Self
          | ...
```

`decreases` leaves the reserved words and `self` and `Self` join them; the
count is the README's.

## Before and after

```
// direct recursion, prelude.lus
add = function add(* a: Nat, * b: Nat) -> Nat { match a { zero => b, succ(n) => succ(add(n, b)) } };
add = function (a: Nat, b: Nat) -> Nat { match a { zero => b, succ(n) => succ(self(n, b)) } };

// recursive type, prelude.lus
List = type List(T: Type) { nil; cons(head: T, tail: List(T)); };
List = 0 type (T: Type) { nil; cons(head: T, tail: Self(T)); };

// a lambda calling the enclosing function, prelude.lus
acc_below = function acc_below(n: Nat, m: Nat, smaller: Lt(m, n)) -> Acc(Nat, Lt, m) {
    ... acc(function (lower) { acc_below(lower); }) ...
};
acc_below = function (n: Nat = _, m: Nat = _, smaller: Lt(m, n)) -> Acc(Nat, Lt, m) {
    ... acc(function (lower) { self(lower); }) ...
};

// a local function calling the outer one: the label, prelude.lus
lex_acc = function lex_acc(...) -> Acc(...) {
    acc(below_a) = fuel_a;
    inner = function inner(b: B, fuel_b: Acc(B, less_b, b)) -> Acc(...) {
        acc(below_b) = fuel_b;
        acc(function (smaller, y: pair) {
            (first, second) = pair;
            match smaller {
                lex_first(down) => lex_acc(all_b, below_a(down), all_b(b: second), a: first, b: second),
                lex_second(same, down) => { refl = same; inner(below_b(down), b: second); },
            };
        });
    };
    inner(fuel_b, b: b);
};
lex_acc = function lex_acc(...) -> Acc(...) {
    inner = function (b: B = _, fuel_b: Acc(B, less_b, b)) -> Acc(...) {
        acc(function (smaller, y = pair) {
            (first, second) = pair;
            match smaller {
                lex_first(down) => lex_acc(all_b, fuel_a.below(down), all_b(b = second), a = first, b = second),
                lex_second(same, down) => { refl = same; self(fuel_b.below(down), b = second); },
            };
        });
    };
    inner(fuel_b, b);
};

// mutual recursion: the same as today
Tree: Type;
Forest = type { nil; cons(first: Tree, rest: Self); };
Tree = type { node(value: u64, children: Forest); };

// a counted loop, binary_search.lus: the measure is inferred from lower < upper
loop search(vector, lower: u64 = 0, upper = count, upper_ok: Le(nat(upper), length(items)) = _)
    decreases sub(nat(upper), nat(lower))
{ ... search(vector, lower, mid, _) ... search(vector, mid + 1, upper, upper_ok) ... };
loop (vector, lower: u64 = 0, upper = count, upper_ok: Le(nat(upper), length(items)) = _)
{ ... self(vector, lower, mid) ... self(vector, mid + 1, upper) ... };

// a loop over an erased list, chain.lus: the measure is inferred, length(items)
loop drain(heap, items, pile: Stack(items) = pile) decreases length(items) { ... drain(heap, rest, pile) ... };
loop (heap, items, pile: Stack(items) = pile) { ... self(heap, rest, pile) ... };

// a loop with no proof, effects.lus
loop spin(host) unbounded { ... spin(host) ... };
loop (host) unbounded { ... self(host) ... };

// a measure whose decrease is a lemma: the fuel is written
loop walk(node, rest) decreases length(rest) { ... walk(next, tail, decreases: shorter(tail)) ... };
loop (node, rest, fuel = wf_nat(n = length(rest))) { ... self(next, tail, fuel.below(shorter(tail))) ... };

// a bound to be read, or an order of the program's own: the fuel is a state
loop (x = start, fuel = wf_before(x), count: u64 = 0) {
    match step(x) {
        done => count,
        next(y, y_before_x) => self(y, fuel.below(y_before_x), count + 1),
    };
};

// a function with a fuel parameter: the default starts it, the caller writes nothing
walk = function (node: Ptr(Node), rest: List(u64), fuel: Acc(Nat, Lt, length(rest)) = wf_nat()) -> u64 {
    ... self(next, tail, fuel = fuel.below(shorter(tail))) ...
};
walk(head, items);

// nested loops: the inner one is the last statement, and jumps to the outer one
found: Option((row: u64, col: u64)) = loop rows (i: u64 = 0) {
    yes(_) = i < n else { no(_) => none, };
    loop (j: u64 = 0) {
        yes(_) = j < m else { no(_) => rows(i + 1), };       // continue the outer loop
        match cell(i, j) == 0 {
            yes(_) => some((i, j)),                           // leave both
            no(_) => self(j + 1),                             // next column
        };
    };
};
```

In the last example only two things are written that the checker cannot
find: `u64` on `i` and `j`, because a literal has no type of its own, and
the type of the result, on the binding, where no expected type gives it. Everything else is
found: both measures, from the tests that leave; the decrease at
`self(j + 1)` and at `rows(i + 1)`, from the facts `j < m` and `i < n` that
the tests leave in scope (`holes.md`); that both `+ 1` fit, from the same;
both fuels. The jump owes what a `self` of the outer loop owes and nothing
of the inner loop's measure, since it leaves that loop.

What runs: `i`, `j`, three compares, two adds, a load, three jumps. `fuel`, `wf_nat`,
`below` and every proof are class 0.

## What is in the library

| what changes                                   | where                       | how many |
|------------------------------------------------|-----------------------------|----------|
| `function name(` loses the name, calls use `self` | `std/`, `examples/`      | 26       |
| `function lex_acc(` keeps the name; `inner` loses it | `prelude.lus`         | 1        |
| `type Name` loses the name, fields use `Self`  | `std/`                      | 9        |
| `loop name(` loses the name, calls use `self`  | `chain.lus`, `effects.lus`, `binary_search.lus` | 3 |
| `decreases m` goes, the measure is inferred    | `chain.lus`, `binary_search.lus` | 2      |
| `acc(below) = fuel;` becomes `fuel.below(...)` | `prelude.lus`               | 2        |
| `upper_ok: ... = _` becomes `upper_ok: ...` and the `self` calls lose the argument | `binary_search.lus` | 1 |

`unbounded` in `effects.lus` stays.

## What each document does

- `lang.md` 2.1: the grammar lines of `type`, `function` and `loop`; `self`
  and `Self` as expressions; `ends` goes; the reserved words; the
  `decreases` exception goes.
- `lang.md` 2.2: "recursion goes through the self name" becomes "direct
  recursion is `self` or `Self`; a label reaches an outer definition".
- `lang.md` 2.4: `Self` is the word, not a chosen name; the label; the
  positivity text unchanged otherwise.
- `lang.md` 2.5: `self`, the label, what a lambda binds; the recursion
  paragraph rewritten as S5, with the fuel as a parameter; the clause
  `decreases m` on a function goes.
- `lang.md` 2.8: the structural rule unchanged; the paragraph on `Acc` says
  the fuel is written or inferred, and `fuel.below(p)` by path.
- `lang.md` 2.14: `self`; the label; the tail-position line of S4; "How it
  ends" rewritten as S5; the translation kept as the definition of the
  inferred fuel; the example with `find` loses `decreases _`; `-> T` goes
  and "What may be left out" says the result is the expected type (S7);
  the start value of a state sees the states before it (S6).
- `lang.md` 8: the error of S5 step 3, with the counterexample as today's
  "the measure does not go down"; an error for a label never mentioned; an
  error for `unbounded` on a `function` reworded from today's; LUS5001's
  message says to write a `fuel` or a `loop`.
- `rationale.md` 2.2, 2.4, 2.5, 2.14: why a fixed word and a label; why
  lambdas bind nothing; why the sugar goes (the general case had none, the
  keyword covered `Nat` only, the prelude already wrote the fuel); why nested
  loops jump (both loops are join points in GHC's sense, Maurer, Downen,
  Ariola and Peyton Jones, "Compiling without continuations", 2017, and a
  jump to an enclosing join point is allowed from one declared in its
  tail; no core change); why `unbounded` stays on
  loops only; why a loop has no result type (S7: it read as the type of the
  loop and was an invariant). What was rejected: `outer = self;` as the way to reach an
  outer definition (works, but leans on transparency and has no place in a
  `type`); `decreases = m` as an entry of the state list (sound as sugar,
  but `=` giving a type index and not a value); `unbounded` on a function.
- `std/`, `examples/`: the table above.
- Compiler: the parser reads `self`, `Self`, the optional name and the loop
  head without a clause; the resolver binds `self`/`Self` per S1 and checks
  the label is mentioned; the checker runs S5, with today's `decreases _`
  search as step 2 and today's translation as the synthesized fuel; the
  tail-position check takes S4.

## Open

- Whether step 2 of S5 also tries pairs of candidates under `Lex`. Not
  needed by the library; two measures are written with `wf_lex`.
- The exact message of step 4 when several candidates fail: the best one's
  counterexample, or all of them.
