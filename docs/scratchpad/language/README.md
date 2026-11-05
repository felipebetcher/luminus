# Language

What this round decides: the words that mark how a value is used, a sort of
claims, `prop`, an observational equality, operators and comparisons in
types, the names of the operations, and the rules of `lang.md` that refuse
sound programs. Compatibility is no criterion: `std/` and `examples/` are
rewritten to whatever the language becomes. Nothing is open: every point
below is decided and not written yet.

## Marks are words

| Now | Word | In the program | Uses | Which value matters |
|---|---|---|---|---|
| `*` | `free` | yes | any | yes |
| `1` | `linear` | yes | exactly one | yes |
| `0` | `ghost` | no | any | yes |
| `tracked` | `tracked` | no | exactly one | yes |
| none | `prop` | no | any | no |
| `const` | `const` | known when the program is built | | |

- A word stands before any type expression: a name, a call, or a block,
  as in `width: ghost { match wide { .Yes { u64 } .No { u32 } } }`.
- One word does every job its mark does now: a declared type
  (`linear type`), a set of types (`T: free Type`), a binder
  (`value: ghost u64`), a function (`ghost function`).
- A word that changes nothing stays an error (LUS2018): `ghost Nat`,
  `ghost Type`, `prop` before a comparison. One spelling for each thing.
- `free` and `linear` are Austral's two universes. `ghost` and `tracked`
  are Verus's modes. `prop` is the sort of Lean and Rocq. `ghost`, not
  `erased`: `tracked` and `prop` are erased too.

```
pub Decision = free type (P: prop Type) { pub Yes(proof: P), pub No(refutation: Not(P)) };
pub Buffer   = linear type { ... };
Total        = ghost type { ... };

fill = function (T: free Type, value: ghost u64,
                 access: tracked Access(at, value), F: const Machine) -> ...
```

## Memory

`alloc` becomes `allocate` and `free` becomes `deallocate`, as Rust's
`Allocator`, C++'s `std::allocator` and Austral name them. `free` is then
the mark.

## `prop`

A `prop` is a claim: what matters is that a value exists, not which one.

- Two values of one `prop` are the same. Conversion skips an argument, a
  field or an element whose declared type is a `prop`, as Agda skips an
  irrelevant argument, so it needs no types to tell a proof from data.
- A function whose result is a `prop` is never unfolded: a use of a lemma
  depends on its statement only. An edit of a proof is then local to the
  cache; editing the body of `sym` costs 542G today against a 753G cold
  run, almost all of it `bench/async` reading `sym`'s value.
- A `match` on a value of a `prop` with more than one constructor gives a
  `prop`, or refutes with no branch. A `prop` with at most one
  constructor, whose fields are `prop`s that do not name the type itself,
  gives anything: `Empty` refutes.
- No impredicativity: a `prop` that quantifies over `prop`s sits a level
  up, as a type does. An impredicative sort with this equality makes
  checking undecidable (Pujet 2023, section 6).
- `Acc` stays `ghost` and computes (`lang.md` 2.14). In a sort of strict
  propositions it either stops computing or lets checking diverge
  (Felicissimo et al., LICS 2026): a fuel has to compute at closed
  arguments, and checking has to end.
- In `std/`: `Equal` (below), `LessEqual` and so `Less`, `Empty`, `Not`,
  the facts of `atomic.lus` such as `ViewLe`. Not `Acc`, `Decision`,
  `MemoryOrder`, nor ghost data such as `List` and `Nat`.
- `LessEqual` is a function by recursion on the numbers, as Agda's `Prop`
  recommends: `LessEqual(.Zero, n)` is `Unit`, `LessEqual(.Succ(m), .Zero)`
  is `Empty`, `LessEqual(.Succ(m), .Succ(n))` is `LessEqual(m, n)`. It has
  no index, its match is never restricted, and `le_pred_both`, `lt_pred`
  and `le_of_succ_le` are conversion. A call of a lemma of `LessEqual`
  names its numbers, as one of `Lt` does now.
- How to choose: a claim (`LessEqual`, `Sorted`, `Reach`, `Aligned`) is a
  `prop`. A thing a program computes with (`Path`, `Acc`, a ghost list) is
  `ghost`.
- What it buys: `nth_same` and its call in `vec.lus` go; a proof kept in a
  value is one value whatever the proof (`Holds` in
  `examples/binary_search.lus`); a relation by rules (`Reach`, `Perm`)
  needs no restatement as a recursive function.
- What it costs: a function that computes data from which rule proved a
  `prop` is refused, and takes a `ghost` type instead (`Path` beside
  `Reach`).
- It replaces rationale 1.3 "No `Prop` universe", and the rejected
  alternatives that rest on it: 2.3 (the proposition search, the K rule),
  3.1 (`decided` terms), 4.9 (the map as a trie, and the map as a function,
  which funext now allows).

## Equality is observational

`Equal`, now `Eq`, stops being a declared type. This is CIC^obs (Pujet,
Leray, Tabareau 2025), the equality of Pujet and Tabareau 2022 with
Cast-Refl.

- `Equal(a, b)` is a `prop` computed from the type of `a` and `b`: two
  functions pointwise, two `prop`s each implying the other, a constructor
  against the same one field by field and against another `Empty`, tuples
  and records field by field, `Type` by the structure of the two types, a
  quotient by its relation. Type formers are injective only in the weak
  form of the paper: full injectivity is inconsistent (2025, 2.3).
- `.Refl` proves `Equal(a, a)`. Uniqueness of identity proofs holds by
  irrelevance, so the K rule of index unification (2.6) stays.
- `cast` is primitive and computes on the structure of the two types.
  Cast-Refl is a rule of conversion: a `cast` between two convertible
  types is its value. It fires only once the two are found convertible
  (2025, 5.1), and conversion may try three rules at a `cast` (2025, 5).
- An indexed type is elaborated with an equality field in each constructor
  (2025, 4.2), and its `match` keeps its computation by Cast-Refl. A closed
  value may then be a constructor under a `cast` where two indices are
  equal and not convertible.
- Function extensionality, propositional extensionality and quotients are
  theorems: no `extern`.
- Containment. The rules are written as the papers state them. The
  rationale states the set model of each rule the papers do not have
  (types are sets, a `prop` is true or false, classes and erasure vanish).
  The kernel stays written from `lang.md`, apart from `lus_core`.
  Conversion has a bound, and a search that reaches it is an error.
- The decidability of Cast-Refl is mechanized for `Nat` only (2025, 5);
  consistency is proved by a set model (2025, 6.5), and for the extension
  with strict propositions in Rocq (2026).

## Extensions of conversion

Each has a set model and a decision procedure.

- An equation proved in the library may be declared a rule of
  computation: `length(append(xs, ys))` computes to
  `sum(length(xs), length(ys))`. A rule carries its proof
  `Equal(lhs, rhs)`, where Agda's `--rewriting` and Rocq's rewrite rules
  take any rule. The checker checks confluence by the triangle criterion
  and termination (Cockx, Tabareau, Winterhalter, POPL 2021; Leray et al.,
  ITP 2024).
- Conversion decides linear arithmetic over `Nat` and `Int` with no
  hypothesis: `Array(T, a + b)` and `Array(T, b + a)` are one type (CoqMT:
  Strub 2010; Jouannaud, Strub 2017). An equality that needs a hypothesis
  stays a `cast` that 3.4 inserts. A partial operation carries its bound
  in its term: `len + { cap - len }` converts to `cap` because the `-`
  holds its proof of `len <= cap`, and the procedure takes the bound of
  each partial `-` in a term as a hypothesis. Its cost on the corpus
  decides how it is built.
- Quotient types, of erased and of runtime data, as a former of the
  prelude with no syntax of its own: `Quotient(T, relation)`, a value made
  by `.Class(value)`, read by a `match` whose result is the same for two
  related values, proved where the checker asks. The program holds the
  carrier, with no tag, and the `match` emits nothing. A bag may be an
  unsorted array modulo permutation: an insert is a write at the end, and
  two orders are one bag.

```
Bag = Quotient(Array(u64, 3), Permutation);
bag: Bag = .Class(items);
all = match bag { .Class(items) { total(items) } };    // accepted, with a lemma that total ignores order
first = match bag { .Class(items) { items[0] } };      // refused: the first item depends on the order
```

## Tokens

A value of a type that is all there is of it is one value in conversion
everywhere, as a `prop` is: a type of an `extern` former none of whose
arguments is a `tracked Type` (`Access`, `Alloc`, `Shell`, `Stake`), a
declared type of one constructor with no field, or a tuple of such. Two
tokens of one such type say the same address, content and part. The
exception of the mend (2.10) and a shell that names only the other tokens
follow from it. A token is still used once.

## The classical base

An optional module of `std/` declares choice, `Nonempty(T)` to a `ghost T`,
as its one `extern`. Excluded middle is proved from it with the two
extensionalities (Diaconescu). `std/` never imports the module.

## Comparisons and operators

- Operators take the numbers of the language and addresses, nothing else.
  No declared type and no generic `T` takes one, so an operator is never a
  hidden call (2.12).

| Type | Arithmetic | Comparisons | Where |
|---|---|---|---|
| `Nat`, `Int` | `+ - * / %` | all six | where nothing runs |
| `Part` | `+ *` | all six | where nothing runs |
| the eight integer types | `+ - * / %` | all six | everywhere |
| `f32`, `f64` | `+ - * /` | all six | everywhere |
| `Ref(T)` | none | `==`, `!=` | everywhere |

- What an operator owes: on `Nat`, `-` owes `b <= a`; on `Nat` and `Int`,
  `/` and `%` owe a divisor that is not zero; on the integer types, what
  2.12 says; on `Part` and on floats, nothing.
- No `!`, `&&` or `||`. A short circuit is a branch, and an operator is one
  instruction bound in front of its statement (2.12). Tests chain with a
  binding with exits: `.Yes = i < count else { .No { .None } };`.
- Six comparisons: `<`, `<=`, `>`, `>=`, `==`, `!=`, each one instruction
  where it runs (`icmp ult`, `ule`, `ugt`, `uge`, `eq`, `ne` on unsigned
  operands). Operands run left to right, so `f() > g()` and `g() < f()` are
  two programs.
- **Which term.** An operator is one term wherever it stands, chosen by what
  is expected there. Where a sort is expected a comparison is its claim:
  `a < b` is `Less(a, b)`. Where a value is expected it decides its claim:
  `a < b` is `decide(Less(a, b))`, a `Decision(Less(a, b))` whose `.Yes`
  carries a proof of the claim, in code that runs and in an erased position
  alike. `a + b` is the number `sum(a, b)` in both. Today a comparison in a
  type is LUS2016 (2.12).
- The claims: `a < b` is `Less(a, b)`, `a <= b` is `LessEqual(a, b)`,
  `a > b` is `Less(b, a)`, `a >= b` is `LessEqual(b, a)`, `a == b` is
  `Equal(a, b)`, `a != b` is `Not(Equal(a, b))`.
- **The claim is what the code decides.** On floats `a < b` is
  `Before(a, b)`, `a <= b` is `NotAfter(a, b)`, `a == b` is `Same(a, b)`
  and `a != b` is `Not(Same(a, b))`, the comparisons of IEEE 754:
  `0.0 == -0.0` holds and `Equal(0.0, -0.0)` does not. On two `Ref(T)`,
  `a == b` is `Equal(address(at = a), address(at = b))`, so comparing the
  two `address` calls is LUS2046 and names `a == b`.
- **`decide(P)`** is a form of the checker with a fixed table, as an
  operator is. It computes `P` until its head is an entry, binds the
  operands left to right, and calls the entry: at the integer types, the
  floats and addresses an `extern`, one instruction; at `Nat`, `Int` and
  `Part` a function of the prelude by recursion that only the checker runs,
  as `eq_nat` and `int_le_dec` are now. `decide(Not(P))` of an entry `P` is
  the inverse instruction. Its type is `Decision(P)` with `P` as written;
  the kernel sees only the call. A program writes it only where no operator
  serves, `decide(Not(Less(a, b)))` where `a >= b` gives `LessEqual(b, a)`.
  A claim outside the table is an error: `decide(Equal(f, g))` of two
  functions.
- **Mixed operands.** Where nothing runs, a machine integer where `Nat` or
  `Int` is expected is read by `nat` or `int`, an operand or not:
  `buf: Ref(Array(T, cap))` with `cap: u64` checks, and `nat(cap)` there is
  LUS2046. Two operands meet in `Int` when one is signed or an `Int`, and
  in `Nat` otherwise: a `Nat` beside an `Int` is read by `.NonNeg`, an
  `i64` beside a `u64` both by `int`. Each reading is injective. `Part`
  meets no other number and a float no other type: a type error. In code
  that runs two types stay a type error.
- **Arithmetic in a claim** is on `Nat` and `Int`, never the machine's:
  `a + b < c` in a postcondition over `u64` is the sum of the numbers, so a
  signature never owes that a sum fits. Where `u64` is expected in code, an
  operator is the machine's. The position says whether it runs; the
  expected type says which operation it is.
- **Literals.** Where nothing runs, a literal that nothing else gives a type
  is `Nat`, or `Int` where it is negative, decided at the end of its
  definition, as 2.11 decides the type of a literal: `1 < 2` is `Less` of
  `Nat`. `m/n` is a `Part` literal where the other operand is a `Part`. In
  code that runs it stays LUS2002, since the width matters.
- **One spelling.** The operator is the one spelling: `sum(x, y)`,
  `Less(a, b)`, `decide(Less(a, b))` or `nat(cap)` where an operator serves
  is an error that names the operator. Two forms are no second spelling:
  - A tuple pattern on an operator names its result and its equation, as
    2.12 allows on a shift: `(sum = s, same = e) = a + b;` gives the
    equation a `cast` needs.
  - A name stands unapplied where a function is expected: its implicit
    binders are found from the expected type and its keys filled, so
    `Sorted(Less, items)` and `fold(items, sum)` check. A lambda that only
    applies an operator to its binders, where the name has its type, is
    LUS2046: `Sorted(function (a, b) { a < b }, items)` names `Less`. An unapplied name that owes something at the
    instance is refused: `sum` at `u64` owes that the sum fits.
- **The `.No` of a comparison.** 3.1 reads `Not(Not(Equal(a, b)))` over
  numbers as `Equal(a, b)`, so the `.No` branch of `!=` keeps its fact. An
  atom of 3.1 is decidable, so the step is sound.
- The bitwise operators leave the language. `and`, `or`, `xor`, `not`,
  `shift_left` and `shift_right` are functions of `machine.lus`, as
  `rotate_left` and `popcount` are (Gleam, Elm and Roc have no bitwise
  operator either).

```
// joined: Ref(Array(T, len + { cap - len })), cap_ok: len <= cap
buf: Ref(Array(T, cap)) = joined;    // no cast: the proof of len <= cap is inside `-`
n = len + 1;                         // runs: a u64 sum that owes that it fits
m: Nat = len + 1;                    // erased: the number nat(len) + 1
.Yes(proof = inside) = i < count else { .No { .None } };   // runs: decide(Less(i, count))
// from here inside: Less(i, count), the type `i < count` is where a sort is expected
```

## Names

A name is whole words, as `allocate`, `square_root` and `shift_left` are
already. An abbreviation has two readings (`rem`, `div`), and the naming
guidelines of Swift and .NET refuse one. A type, and so a claim, starts
with a capital; a function that gives a value does not.

| Now | Name |
|---|---|
| `Eq`, `Dec` | `Equal`, `Decision` |
| `Lt`, `Le`, `IntLt`, `IntLe`, `PartLt`, `PartLe`, the `Less` and `LessEqual` of `machine.lus` | `Less`, `LessEqual`: one function each (below) |
| `add`, `mul` of `Nat`, `exact_sub`, `exact_div`, `exact_rem`, `int_add` and its kin, `part_sum`, `part_of`, `add_exact` and its kin | `sum`, `difference`, `product`, `quotient`, `remainder`: one function each |
| the total `sub`, `div` and `rem` of `Nat`, which give 0, 0 and `a` where the operator owes | `truncated_difference`, `total_quotient`, `total_remainder` |
| `int_floor`, `int_mod` | `floored_quotient`, `modulo` |
| `add_wrap`, `add_checked` and their kin | `wrapping_sum`, `checked_sum` and their kin |
| `min`, `max` of `machine.lus` | `minimum`, `maximum`: one function each |
| `lt`, `le`, `eq`, `ne` of `machine.lus`, `eq_ref`, `ne_ref`, the `less`, `less_equal`, `equal`, `not_equal` of `floats.lus`, `eq_nat`, `int_le_dec` and their kin | entries of `decide`, named `decide_` and the claim, `decide_less`, `decide_same`, which a program never names |
| `Ord` | `Order` and `DecidableOrder` (below); the `Order` of `atomic.lus` becomes `MemoryOrder`, as C++ names it |

- The arithmetic names are nouns: the five exist as nouns, `remainder`
  has no verb, and the float externs are named so already.
- `lesser` and `greater` of `Nat` are whole words and stay, as the
  functions 3.1 reads as atoms.
- **One function per operation.** `Less`, `LessEqual`, `sum`,
  `difference`, `product`, `quotient`, `remainder`, `minimum` and `maximum`
  are each one function of the prelude that reads an instance of its trait
  as a key. Where the table fills the key, the name is the operator written
  out: `Less(i, count)` is `i < count`. What a name means at a number is a
  field of that number's instance, which no other name reaches: the
  `LessEqual` of `Nat` by recursion, and its `Less` from it, are fields of
  `Order(Nat)`. So `std.prelude` and `std.machine`, both in scope bare
  (2.9), hold one `Less` between them. An operator elaborates to that
  field's value, so a comparison costs no unfolding of the function that
  reads the key. At the integer types `minimum` and `maximum` are the
  `min` and `max` instructions.
- **Instances.** An instance a program writes is named `of_` and its
  trait, in the module of its type: `point.of_order`. A program never
  writes the table's instances (LUS2046).

## Traits of operations

`std/` declares one trait per operation, and a type implements the ones it
has: a vector has `Addition` and no `Multiplication`. An instance is passed
as a key, as in 4.7, with no new word and no search.

**The table.** For a number of the language the checker fills a key of
these traits from a fixed table, as it takes an operator's extern: after
unification and before a default, and where `T` is still open there, at
the end of the definition, LUS2002 if it stays open. It fills the key of a
type's parameter too: `SortedMap(K = u64)` takes its order. Writing the key
the table gives is LUS2046, checked on the source: a generic body that
passes its own key on writes no such key, whatever `T` becomes. A trait a
program declares is never filled by the table: its key is passed, or takes
a default.

| Number | Traits the table gives |
|---|---|
| `Nat`, `Int` | `Order`, and the five arithmetic traits |
| `Part` | `Order`, `Addition`, `Multiplication` |
| the eight integer types | `DecidableOrder` and the `Order` inside it, `DecidableEquality`, the five arithmetic traits |
| `f32`, `f64` | `Addition`, `Subtraction`, `Multiplication`, `Division` |
| `Ref(T)` | none: its `==` decides the equality of two numbers |

**Arithmetic.** `Addition`, `Subtraction`, `Multiplication`, `Division` and
`Remainder`, over `T: Type`. What an operation owes is a field, `Owes`,
nothing by default: `Addition(u64)` owes `Fits`, `Addition(i64)` the pair
of `Fits` and `Under`, `Addition(f64)` nothing. The instance at a machine
type wraps the extern, which gives its equation too. The class of a field
is computed at the instance (rule 2 of 1.3), so the `sum` of `Addition(Nat)`
is erased and that of `Addition(u64)` runs. A generic function that adds
asks for a hypothesis decided at the call, so a total over `u64` is refused
with its counterexample and one over `f64` passes.

**Order.**

- `Order(T)`, `ghost`: `Less`; `LessEqual`, by default `Not(Less(b, a))`;
  and the laws `irreflexive`, `transitive`, `total` and the two that tie
  `LessEqual` to `Less`. Each law is in goal form, as `total` is now:
  `Not(Less(a, b))` and `Not(Equal(a, b))` give `Less(b, a)`. 3.1 decides
  such goals over numbers, so an order read off numbers, as `by_key`
  builds it, writes no law. Every ordered type has one, whether its values
  run or not.
- `DecidableOrder(T)`, `free`, over `T: free Type`: `order: Order(T)` and
  `compare`, which runs. A type whose values are copyable data writes this
  one, and its claims read the `Order` inside. A type whose values do not
  run writes `Order` alone: no code holds its values. Each ordered type
  writes one instance.
- `PartialOrder(T)`, `ghost`, for an order that is not total, sets by
  inclusion: `Less`; `LessEqual`, by default `Less` or `Equal`;
  `irreflexive`, `transitive`, and the laws of `LessEqual`, in goal form.
  `order.partial(o)` gives the `PartialOrder` of an `Order`, for a lemma
  about partial orders: an `Order` is its fields and `total`, so nothing is
  written twice. A partial order that runs is decided by a function by
  name; no generic algorithm takes one.

`compare` takes two values and gives `Comparison(Less(a, b), Equal(a, b),
Less(b, a))`, one case with its proof. It holds no token, so it is a term:
it runs under `const`, stands in a type, and a proof may call it. The
builders take `total` from it, so a type that runs never proves `total` by
hand. Its proofs come from the comparisons of numbers it calls and from
`Equal` of a record, computed field by field; a case given the wrong proof
does not check. The prelude declares `Comparison`, `free` as `Decision` is
so that its tag runs, and `Or`, a `prop`.

**Data in memory.** A `Vec` is indexed by its items and used once, so no
`DecidableOrder` has it as carrier. Its order is that of its contents,
`lexicographic(item)` over `List(T)`, and `vec.compare(left, right, item)`
reads both through their addresses with read accesses and gives the
`Comparison` of `left.items` and `right.items`. Text is ordered the same
way. A function that takes tokens is an action (4.5), so such a comparison
runs in code only, and a container keyed by data in memory takes it as a
function value with its tokens in its type (4.5).

**Building an order.** `std/` builds an order with its laws and its
`compare`, so a declared type rarely proves one by hand. Each builder is a
function the checker runs, so what it gives is a value form, usable as a
key, through which a call is direct (2.15):

- `lexicographic(item)`: the `Order` of lists item by item. The first
  difference decides, and a list that ends first comes first.
- `pair(first, second)`: two values. The first decides, and on a tie the
  second.
- `by_key(key, of_key)`: the order of a key computed from the value, with
  the key's order and a proof that the key tells any two values apart,
  found where conversion shows it. It builds an `Order`, or a
  `DecidableOrder` from a `DecidableOrder` of the key. `Point` is ordered
  by the pair `(x, y)`, and eta of records shows that the pair tells two
  points apart.
- `reversed(o)`: the opposite order, as Rust's `Reverse`, Haskell's `Down`
  and Mathlib's `OrderDual`: a descending sort, a heap of the largest.

The same pieces build `DecidableEquality`. Rust's `derive(Ord)`, Mathlib's
`LinearOrder.lift'` and Haskell's `comparing` do this job. An order no
piece builds proves its laws by hand, where in Rust a wrong order breaks
`sort` with no error.

**Equality.** `Equal` needs no trait. `DecidableEquality(T)`, `free`, over
`T: free Type`, decides it in code: `decide_equal` takes two values and
gives `Decision(Equal(a, b))`.

**Floats** have no order trait and no `DecidableEquality`. The IEEE `<=` is
no order: `NaN <= NaN` is false, and `0.0 <= -0.0` and `-0.0 <= 0.0` hold
of two values that are not `Equal`; Rust's documentation of `PartialOrd`
says so. Their comparisons come from the table: `Before`, `NotAfter`,
`Same`. Floats with no NaN, modulo `Same`, a quotient, are ordered by `<`.

```
pub Order = ghost type (T: Type) {
    pub Order(
        Less: function (a: T, b: T) -> prop Type,
        LessEqual: function (a: T, b: T) -> prop Type = function (a, b) { Not(Less(b, a)) },
        irreflexive: function (a: T) -> Not(Less(a, a)),
        transitive: function (a: T, b: T, c: T, ab: Less(a, b), bc: Less(b, c)) -> Less(a, c),
        total: function (a: T, b: T, no_less: Not(Less(a, b)), no_equal: Not(Equal(a, b))) -> Less(b, a),
        to_less_equal: function (a: T, b: T, no_less: Not(Less(b, a))) -> LessEqual(a, b),
        from_less_equal: function (a: T, b: T, at_most: LessEqual(a, b)) -> Not(Less(b, a)),
    ),
};

pub DecidableOrder = free type (T: free Type) {
    pub DecidableOrder(
        order: Order(T),
        compare: function (a: T, b: T) -> Comparison(order.Less(a, b), Equal(a, b), order.Less(b, a)),
    ),
};

// money.lus: values that do not run, ordered by cents; the order of Int from the table
pub of_order: Order(Money) = order.by_key(key = function (m) { m.cents });

// point.lus: copyable values, ordered by x and then y; the two orders of u64 from the table
pub of_order: DecidableOrder(Point) = order.by_key(key = function (p) { (p.x, p.y) }, of_key = order.pair());

fact: Sorted(point.of_order.order.Less, points)            // a claim reads the Order inside
result = vec.compare(left = name.ref, right = other.ref);  // text: the order of u8 from the table

pub total = function (
    T: free Type,
    addition: const Addition(T),
    never_owes: function (a: T, b: T) -> addition.Owes(a, b),
    zero: T,
    ...
) -> T { ... addition.sum(a = so_far, b = item) ... };

cost = total(items = prices, zero = 0.0);                                  // f64: from the table
moved = total(items = moves, zero = origin, addition = vec3.of_addition);  // Vec3: passed
bytes = total(items = lengths, zero = 0);                                  // u64: refused, 2^63 + 2^63
```

## Floats

- A float crosses to C in the registers the C convention of the target
  gives; LUS6012 goes.
- A comparison and a test of floats compute in `const`, as their
  arithmetic does: `Before` and `Same` are definitions over the bits.

## Rules of `lang.md` that refuse sound programs

In this round:

1. Eta for records and tuples (2.10, LUS2001).
2. Congruence at a dependent position (3.2, LUS3002).
3. A path on a type of one constructor that refines an index (2.10,
   LUS2011).
4. Injectivity and disjointness of constructors: computation of `Equal`.
5. Floats to C: above.
6. Level polymorphism, inferred per definition with no variable written
   (1.4, LUS2006). `std/` worked around its absence three times.
7. Function extensionality: a theorem of `Equal`.
8. Each said to be needed by no program yet: a spec over a call through a
   function value (LUS4021), the bound of `nat(x)` at an open width (3.1),
   positivity through a type function (LUS5004), a tag over one decided
   pair (5), `Valid` of a tag that is not closed (3.5), ranges of two
   counts (3.2), a local function with a `const` result (LUS2018), an
   invariant over a `Type` field (4.8).

The rules of spelling stay: LUS2018, LUS2026, LUS2003, LUS2032, LUS2028,
LUS1012, LUS2037, LUS4016 each keep one way to write a thing.

## Not in this round

- Operators on a declared type or a generic `T`, and an instance found for
  a declared type: overloading.
- Callbacks to C (LUS6011).
- A task chosen at run time, an explicit boxed task, and the two async
  restrictions: two causes of LUS2044 (2.5), an async function that awaits
  itself through a box (2.5).

## Order of work

1. The words, `allocate` and `deallocate`, the bits by name: mechanical.
2. `prop`, the observational equality, tokens, `LessEqual`, and rules 1 to
   4, in the checker and in the kernel, the kernel from `lang.md`.
3. Comparisons and operators in types, `decide`, one spelling, the names,
   and the traits of operations with their table.
4. The extensions of conversion, the arithmetic after its cost is measured.
5. The classical module, floats, levels, and rule 8.

## Sources

- Austral, the universes `Free` and `Linear`:
  https://austral.github.io/tutorial/generic-types
- Verus, modes `ghost` and `tracked`:
  https://verus-lang.github.io/verus/guide/reference-var-modes.html
- Verus, arithmetic in specifications:
  https://verus-lang.github.io/verus/guide/spec-arithmetic.html
- Agda, `Prop`: https://agda.readthedocs.io/en/latest/language/prop.html
- Lean, axioms and computation:
  https://lean-lang.org/theorem_proving_in_lean4/axioms_and_computation.html
- Lean, decidable propositions and `decide`:
  https://lean-lang.org/theorem_proving_in_lean4/type_classes.html
- Rocq, the logic and its axioms:
  https://github.com/rocq-prover/rocq/wiki/The-Logic-of-Coq
- Rust, one trait per operator:
  https://doc.rust-lang.org/stable/core/ops/trait.Add.html
- Rust, `PartialOrd`, where the `<=` of floats is no order:
  https://doc.rust-lang.org/core/cmp/trait.PartialOrd.html
- Agda's standard library, orders and decidable orders:
  https://www.cs.cmu.edu/~runmingl/stop/Relation.Binary.Structures.html
- Mathlib, `LinearOrder` and `LinearOrder.lift'`:
  https://florisvandoorn.com/LeanCourse25/docs/Mathlib/Order/Defs/LinearOrder.html
- Swift, API design guidelines:
  https://www.swift.org/documentation/api-design-guidelines/
- .NET, general naming conventions:
  https://learn.microsoft.com/dotnet/standard/design-guidelines/general-naming-conventions
- Pujet, Tabareau, "Observational Equality: Now For Good", POPL 2022:
  https://pujet.fr/pdf/OTT_now_for_good.pdf
- Pujet, "Impredicative Observational Equality", POPL 2023:
  https://pujet.fr/pdf/impredicative_obseq.pdf
- Pujet, Leray, Tabareau, "Observational Equality Meets CIC", TOPLAS
  2025: https://pujet.fr/pdf/toplas25_cicobs.pdf
- Felicissimo et al., "Definitional Proof Irrelevance Made Accessible",
  LICS 2026: https://pujet.fr/pdf/irrelevant_accessibility.pdf
- Gilbert, Cockx, Sozeau, Tabareau, "Definitional Proof-Irrelevance
  without K", POPL 2019:
  https://rocq-prover.org/papers/definitional-proof-irrelevance-without-k
- Cockx, Tabareau, Winterhalter, "The Taming of the Rew", POPL 2021:
  https://repository.tudelft.nl/record/uuid:14ecb3cc-e435-4e5e-afe9-a6af3d25c352
- Leray, Gilbert, Tabareau, Winterhalter, "The Rewster", ITP 2024:
  https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2024.26
- Strub, "Coq Modulo Theory", CSL 2010:
  https://rd.springer.com/content/pdf/10.1007%2F978-3-642-15205-4_40.pdf
- Danielsson, "Erased Postulates, Identity Types and Quotients", 2026:
  https://arxiv.org/abs/2609.08578
- Tejiščák, "Erasure in dependently typed programming":
  https://research-repository.st-andrews.ac.uk/handle/10023/28867
