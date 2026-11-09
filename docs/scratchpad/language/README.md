# Language

What this round decides: the words that mark how a value is used, a sort of
claims, `proposition`, an observational equality, operators and comparisons in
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
| none | `proposition` | no | any | no |
| `constant` | `constant` | known when the program is built | | |

- A word stands before any type expression: a name, a call, or a block,
  as in `width: ghost { match wide { .Yes { u64 } .No { u32 } } }`.
- One word does every job its mark does now: a declared type
  (`linear type`), a set of types (`T: free Type`), a binder
  (`value: ghost u64`), a function (`ghost function`).
- A word that changes nothing stays an error (LUS2018): `ghost Natural`,
  `ghost Type`, `proposition` before a comparison. One spelling for each thing.
- `free` and `linear` are Austral's two universes. `ghost` and `tracked`
  are Verus's modes. `proposition` is the sort of Lean and Rocq. `ghost`, not
  `erased`: `tracked` and `proposition` are erased too.

```
public Decision = free type (P: proposition Type) { public Yes(proof: P), public No(refutation: Not(P)) };
public Buffer   = linear type { ... };
Total        = ghost type { ... };

fill = function (T: free Type, value: ghost u64,
                 access: tracked Access(at, value), F: constant Machine) -> ...
```

## Memory

`allocation` becomes `allocate` and `free` becomes `deallocate`, as Rust's
`Allocator`, C++'s `std::allocator` and Austral name them. `free` is then
the mark.

## `proposition`

A `proposition` is a claim: what matters is that a value exists, not which one.

- Two values of one `proposition` are the same. Conversion skips an argument, a
  field or an element whose declared type is a `proposition`, as Agda skips an
  irrelevant argument, so it needs no types to tell a proof from data.
- A function whose result is a proof, a value of a `proposition`, is never
  unfolded: a use of a lemma depends on its statement only. A function
  whose result is a `proposition Type`, a claim such as `LessOrEqual`, is no lemma
  and computes. An edit of a proof is then local to the cache; editing the
  body of `symmetry` costs 542G today against a 753G cold run, almost all of it
  `bench/async` reading `symmetry`'s value.
- A `match` on a value of a `proposition` with more than one constructor gives a
  `proposition`, or refutes with no branch. A `proposition` with at most one
  constructor, whose fields are `proposition`s that do not name the type itself,
  gives anything: `Empty` refutes.
- No impredicativity: a `proposition` that quantifies over `proposition`s sits a level
  up, as a type does. An impredicative sort with this equality makes
  checking undecidable (Pujet 2023, section 6).
- `Accessible` stays `ghost` and computes (`lang.md` 2.14). In a sort of strict
  propositions it either stops computing or lets checking diverge
  (Felicissimo et al., LICS 2026): a fuel has to compute at closed
  arguments, and checking has to end.
- In `std/`: `Equal` (below), `LessOrEqual` and so `Less`, `Empty`, `Not`,
  the facts of `atomic.lus` such as `ViewLessOrEqual`. Not `Accessible`, `Decision`,
  `MemoryOrder`, nor ghost data such as `List` and `Natural`.
- `LessOrEqual` is a function by recursion on the numbers, as Agda's `Prop`
  recommends: `LessOrEqual(.Zero, n)` is `Unit`, `LessOrEqual(.Successor(m), .Zero)`
  is `Empty`, `LessOrEqual(.Successor(m), .Successor(n))` is `LessOrEqual(m, n)`. It has
  no index, its match is never restricted, and `predecessor_keeps_less_or_equal`, `predecessor_keeps_less`
  and `dropping_successor_keeps_less_or_equal` are conversion. A call of a lemma of `LessOrEqual`
  names its numbers, as one of `NaturalLess` does now.
- How to choose: a claim (`LessOrEqual`, `Sorted`, `Reach`, `Aligned`) is a
  `proposition`. A thing a program computes with (`Path`, `Accessible`, a ghost list) is
  `ghost`.
- What it buys: `element_ignores_bound_proof` and its call in `array_list.lus` go; a proof kept in a
  value is one value whatever the proof (`Holds` in
  `examples/binary_search.lus`); a relation by rules (`Reach`, `Perm`)
  needs no restatement as a recursive function.
- What it costs: a function that computes data from which rule proved a
  `proposition` is refused, and takes a `ghost` type instead (`Path` beside
  `Reach`).
- It replaces rationale 1.3 "No `Prop` universe", and the rejected
  alternatives that rest on it: 2.3 (the proposition search, the K rule),
  3.1 (`decided` terms), 4.9 (the map as a trie, and the map as a function,
  which funext now allows).

## Equality is observational

`Equal`, now `Eq`, stops being a declared type. This is CIC^obs (Pujet,
Leray, Tabareau 2025), the equality of Pujet and Tabareau 2022 with
Cast-Refl.

- `Equal(a, b)` is a `proposition` computed from the type of `a` and `b`: two
  functions pointwise, two `proposition`s each implying the other, a constructor
  against the same one field by field and against another `Empty`, tuples
  and records field by field, `Type` by the structure of the two types, a
  quotient by its relation. Type formers are injective only in the weak
  form of the paper: full injectivity is inconsistent (2025, 2.3).
- At a machine integer type, `Equal(a, b)` computes to the equality of the
  numbers, `Equal(natural(a), natural(b))`, or of `int` where the sort is signed or
  not known. The reading is injective at a fixed width, which is its set
  model, so a claim about two words is one claim however it is reached,
  and 3.1 reads it.
- `.Reflexivity` proves `Equal(a, a)`. Uniqueness of identity proofs holds by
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
  theorems: no `external`.
- Containment. The rules are written as the papers state them. The
  rationale states the set model of each rule the papers do not have
  (types are sets, a `proposition` is true or false, classes and erasure vanish).
  The kernel stays written from `lang.md`, apart from `lus_core`.
  Conversion has a bound, and a search that reaches it is an error.
- The decidability of Cast-Refl is mechanized for `Natural` only (2025, 5);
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
- Conversion decides linear arithmetic over `Natural` and `Integer` with no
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
everywhere, as a `proposition` is: a type of an `external` former none of whose
arguments is a `tracked Type` (`Access`, `Allocation`, `Shell`, `Stake`), a
declared type of one constructor with no field, or a tuple of such. Two
tokens of one such type say the same address, content and part. The
exception of the mend (2.10) and a shell that names only the other tokens
follow from it. A token is still used once.

## The classical base

An optional module of `std/` declares choice, `Nonempty(T)` to a `ghost T`,
as its one `external`. Excluded middle is proved from it with the two
extensionalities (Diaconescu). `std/` never imports the module.

## Comparisons and operators

- Operators take the numbers of the language and addresses, nothing else.
  No declared type and no generic `T` takes one, so an operator is never a
  hidden call (2.12).

| Type | Arithmetic | Comparisons | Where |
|---|---|---|---|
| `Natural`, `Integer` | `+ - * / %` | all six | where nothing runs |
| `Part` | `+ *` | all six | where nothing runs |
| the eight integer types | `+ - * / %` | all six | anywhere |
| `f32`, `f64` | `+ - * /` | all six | anywhere |
| `Pointer(T)` | none | `==`, `!=` | anywhere |

- What an operator owes: on `Natural`, `-` owes `b <= a`; on `Natural` and `Integer`,
  `/` and `%` owe a divisor that is not zero, and on `Integer` they round
  towards zero, as 2.12 says of the machine; on the integer types, what
  2.12 says; on `Part` and on floats, nothing. Where no statement can bind
  it, in a type, an operator is its call in place and what it owes is a
  hole there.
- No `!`, `&&` or `||`. A short circuit is a branch, and an operator is one
  instruction bound in front of its statement (2.12). Tests chain with a
  binding with exits: `.Yes = i < count else { .No { .None } };`.
- Six comparisons: `<`, `<=`, `>`, `>=`, `==`, `!=`, each one instruction
  where it runs (`icmp ult`, `ule`, `ugt`, `uge`, `eq`, `ne` on unsigned
  operands). Operands run left to right, so `f() > g()` and `g() < f()` are
  two programs.
- **Claim or decision.** Where a sort is expected a comparison is its
  claim: `a < b` is `Less(a, b)`. Anywhere else it decides its claim, where
  a value is expected and where nothing is, as a `match` scrutinee or a
  binding with no type: `a < b` is `decide(Less(a, b))`, a
  `Decision(Less(a, b))` whose `.Yes` carries a proof of the claim. This
  holds in code that runs and in an erased position alike, so
  `match i + 1 < n { ... }` is one term in a type and in a body. Today a
  comparison in a type is LUS2016 (2.12).
- The claims: `a < b` is `Less(a, b)`, `a <= b` is `LessOrEqual(a, b)`,
  `a > b` is `Less(b, a)`, `a >= b` is `LessOrEqual(b, a)`, `a == b` is
  `Equal(a, b)`, `a != b` is `Not(Equal(a, b))`.
- **The claim is what the code decides.** On floats `a < b` is
  `Before(a, b)`, `a <= b` is `BeforeOrSame(a, b)`, `a == b` is
  `Same(a, b)` and `a != b` is `Not(Same(a, b))`, the comparisons of IEEE
  754: `0.0 == -0.0` holds and `Equal(0.0, -0.0)` does not. `NotAfter`
  becomes `BeforeOrSame`: `<=` is false at a NaN, where "not after" holds.
  On two `Pointer(T)`, `a == b` is `Equal(address(at = a), address(at = b))`.
  At the integer types every claim is the claim about the numbers (below),
  so the `.Yes` of `y == x` in a body proves the `y == x` of a signature.
- **Which arithmetic.** An operator follows the types of its operands, as
  in code. Two places read machine integers as numbers instead. Where a
  binder is declared `Natural` or `Integer`, a machine integer is read by `nat` or
  `int`, an operand or not: `buf: Pointer(Array(T, cap))` with `cap: u64`
  checks. Under a comparison where a sort is expected, operands of machine
  integer types meet as numbers, so `a + b < c` in a postcondition over
  `u64` is the sum of the numbers and a signature never owes that a sum
  fits. Elsewhere the operator is the machine's, even in a type:
  `Foo(n = x + 1)` with `n: u64` is the machine sum, which owes that it
  fits.
- **Mixed operands.** Read as numbers, two operands meet in `Integer` when one
  is signed, of a sign not known, or an `Integer`, and in `Natural` otherwise: a
  `Natural` beside an `Integer` is read by `.NonNegative`, an `i64` beside a `u64`
  both by `int`, and `MachineInteger(sign, width)` with `sign` open by `int`,
  which 3.1 reads as `nat` where the sign is known unsigned (`integer_natural`).
  Each reading is injective. Two arguments that meet in one binder whose
  type is still open, `Equal(length(items), len)` and `Equal(len,
  length(items))` alike, follow this rule whichever comes first. A signed
  integer where `Natural` is declared is a type error, as `nat` reads unsigned
  integers only. `Part` meets no other number, and floats are never read as
  numbers: a float beside another type is a type error. In code that runs
  two types stay a type error.
- **Literals.** Where nothing runs, a literal that nothing else gives a type
  is `Natural`, or `Integer` where it is negative, decided at the end of its
  definition, as 2.11 decides the type of a literal. `m/n` of two digit
  literals waits the same way: a `Part` when anything ties it to a `Part`,
  as `1/2 + 1/3 < p` does, and otherwise the quotient of `Natural`. At the end
  of a definition the literals are decided first, the binders of the table
  next, and what is still open is LUS2002. In code that runs a literal with
  no type stays LUS2002, since the width matters.
- **`decide(P)`** is a form of the checker with a fixed table, as an
  operator is. It reads the head of `P` before each step of computing it,
  as 3.1 reads a goal, and stops at an entry: the claims of the table's
  numbers, `Before`, `BeforeOrSame` and `Same`, and `Not` and `Not(Not(·))`
  of one. The heads it reads are the definitions of each number, which are
  private to their modules (below), so an operator that elaborates to one
  still decides by its instruction. It calls the entry: at the integer
  types, floats and addresses an `external`, one instruction, with `Not` the
  inverse instruction; at `Natural`, `Integer` and `Part` a ghost function of the
  prelude by recursion, as `decide_natural_equal` and `decide_integer_less_or_equal` are now. It binds the
  operands left to right where a statement can, and is the call in place
  elsewhere. Its type is `Decision(P)` with `P` as written; the kernel sees
  only the call. A program writes it only where no operator serves:
  `decide(Not(Less(a, b)))`, where `a >= b` gives `LessOrEqual(b, a)`. A
  claim outside the table is an error: `decide(Equal(f, g))` of two
  functions.
- **One spelling.** The check is on the source. Where the table fills the
  instance, an operation written by name with its operands, `sum(x, y)`,
  `Less(a, b)`, `decide(Less(a, b))`, `minimum(a, b)` stays legal (below),
  or `natural(cap)` where it is read alone, is an error that names the
  operator. A claim that no operator writes stays legal: `Equal(a, b)` of
  two floats or two addresses, `decide(Not(Less(a, b)))`. These are no
  second spelling either:
  - A tuple pattern on an arithmetic operator names its result and its
    equation, as 2.12 allows on a shift: `(sum = s, same = e) = a + b;`
    gives the equation a `cast` needs. The result is named after the
    operation at every number: `sum`, `difference`, `product`, `quotient`,
    `remainder`.
  - A name stands unapplied where a function is expected: its implicit
    binders are found from the expected type and its instance filled, so
    `Sorted(Less, items)` and `fold(items, sum)` check. A lambda that
    applies an operator to its binders in order, where the name has its
    type, is LUS2046: `Sorted(function (a, b) { a < b }, items)` names
    `Less`; `function (a, b) { b < a }` names nothing. An unapplied name
    that owes something is refused where the expected type has no binder
    for it: `sum` at `u64` fits `function (a, b, owes: Fits(.Sum, a, b))`
    and no binary function.
- **The `.No` of a comparison.** The checker and the kernel read
  `Not(Not(P))` as `P` for every claim of `decide`'s table, floats
  included, so the `.No` branch of `!=` keeps its fact. Each such claim is
  decidable, so the step is sound.
- The bitwise operators leave the language. `and`, `or`, `xor`, `not`,
  `shift_left` and `shift_right` are functions of `machine.lus`, as
  `rotate_left` and `popcount` are (Gleam, Elm and Roc have no bitwise
  operator either).

```
// joined: Pointer(Array(T, len + { cap - len })), capacity_ok: len <= cap
buf: Pointer(Array(T, cap)) = joined;    // no cast: the proof of len <= cap is inside `-`
n = len + 1;                         // runs: a u64 sum that owes that it fits
m: Natural = len + 1;                    // erased: the number natural(len) + 1
.Yes(proof = inside) = i < count else { .No { .None } };   // runs: decide(Less(i, count))
// from here inside: Less(i, count), the type `i < count` is where a sort is expected
```

## Names

A name is whole words, as `allocate`, `square_root` and `shift_left` are
already. An abbreviation has two readings (`rem`, `div`), and the naming
guidelines of Swift and .NET refuse one. Every name of `std/` and of the
language follows the patterns below, the two tables included.

- **Patterns.**
  - An operation is a noun, the same at every number and in every trait:
    `sum`, `minimum`. The five of arithmetic exist as nouns, `remainder`
    has no verb, and the float externs are named so already. Where `Natural`
    and `Integer` each have a function that no trait holds, the number's name
    comes first: `natural_minimum`, `integer_total_quotient`. A function only one
    number has needs no prefix: `truncated_difference`.
  - What decides is named `decide`: the form `decide(P)`, the operation of
    every trait `DecidableX`, and, with what it decides after it, an entry
    of the table (`decide_less`) and a module's function
    (`array_list.decide_order`).
  - A claim, a type and a field whose value is a type start with a capital:
    `Less`, `Comparison`, `Owes`. Two claims joined read as English, with
    `Or`: `LessOrEqual`, `BeforeOrSame`.
  - A binder that holds an instance is named by its role where it has one,
    `item`, `key`, `first`, `second`, and by its trait's name in lower case
    otherwise: `addition: Addition(T)`, `decidable_order:
    DecidableOrder(T)`. A trait that fixes types, as `Allocator` fixes
    `Instance` and `State`, is held by a capital, `A`, since it is read in
    types as a type is: `A.Owned`.
  - An instance is named `of_` and the other side: in the module of its
    trait, what it is over, `stream.of_file`; in the module of its type, the
    trait, `point.of_decidable_order`. Two of one trait at one type add
    what tells them apart: `person.of_order_by_name`.

Applied. The full table, every name of `std/` with the statement of each
lemma, is the file shared on Board as `nomes.md`.

| Was | Name |
|---|---|
| `pub`, `extern`, `const`, `mut`, `prop`, `.ref`, `.deref` | `public`, `external`, `constant`, `mutable`, `proposition`, `.pointer`, `.dereference` |
| `Nat`, `Int`, `nat(x)`, `int(x)` | `Natural`, `Integer`, `natural(x)`, `integer(x)` |
| `Integer(sign, width)`, `.W8` … `.W64` | `MachineInteger(sign, width)`, `.Bits8` … `.Bits64` |
| `Ref(T)` | `Pointer(T)`: a typed address with no right; `address(at = p)` is its number |
| `usize` | removed: `u64` |
| `Vec`, `DList` and their modules | `ArrayList` (`array_list`), `LinkedList` (`linked_list`) |
| `.Succ`, `.Refl`, `.Cons`, `Init`, `Uninit` | `.Successor`, `.Reflexivity`, `.Prepend`, `Initialized`, `Uninitialized` |
| `Lt`, `Le`, `IntLt`, `IntLe`, `PartLt`, `PartLe`, the `IntegerLess` of `machine.lus` | `NaturalLess`, `NaturalLessOrEqual`, `IntegerLess`, `IntegerLessOrEqual`, `PartLess`, `PartLessOrEqual`, `MachineIntegerLess`, `MachineIntegerLessOrEqual`: each number's own, to become private |
| `add`, `mul`, `exact_sub`, `exact_div`, `exact_rem` | `natural_sum`, `natural_product`, `natural_difference`, `natural_quotient`, `natural_remainder` |
| `int_add`, `int_sub`, `int_mul`, `int_exact_div`, `int_exact_rem`; the old `int_difference` of two `Nat` | `integer_sum`, `integer_difference`, `integer_product`, `integer_quotient`, `integer_remainder`; `signed_difference` |
| `part_of`; `add_exact` and its kin; the float `sum` and its kin | `part_product`; `machine_integer_sum` and its kin; `float_sum` and its kin |
| `lt`, `le`, `eq`, `ne` of `machine.lus`; `less`, `less_equal`, `equal`, `not_equal` of `floats.lus`; `eq_nat`, `eq_int`, `int_le_dec`; `eq_ref`, `ne_ref` | `decide_machine_integer_less` and its kin; `decide_before`, `decide_before_or_same`, `decide_same`, `decide_not_same`; `decide_natural_equal`, `decide_integer_equal`, `decide_integer_less_or_equal`; `decide_address_equal`, `decide_address_not_equal` |
| `min`, `max` of `machine.lus`; `min`, `max`, `lt`, `eq` of `simd.lus` | `machine_integer_minimum`, `machine_integer_maximum`; `lanes_minimum`, `lanes_maximum`, `lanes_less`, `lanes_equal` |
| the instances `nat_order`, `u64_decidable_order` and their kin; `nat_compare`, `u64_compare` | `order_of_natural`, `decidable_order_of_u64`: the trait, `of`, the number, since `natural_remainder` is the operation; `decide_order_of_natural`, `decide_order_of_u64` |
| `floor_log2`, `negate` | `binary_logarithm`, rounded down as `integer_square_root` is; `negation` |
| lemmas, `le_trans`, `mul_comm`, `div_rem` | a short sentence of what the lemma states: `natural_less_or_equal_is_transitive`, `natural_product_is_commutative`, `quotient_and_remainder_rebuild_dividend` |

- **A lemma's name is its statement, short.** A law of an operation:
  the subject, `is_`, the law (`natural_product_is_commutative`). An
  equation: left side, `is`, right side
  (`length_of_append_is_sum_of_lengths`). A fact about values in plain
  English, `<` read `below` and `<=` read `at_most`
  (`ones_are_at_most_width`). An implication: the premise, `gives`, the
  conclusion (`less_gives_successor_less_or_equal`). The type comes first
  only where the module has two types with the law. Five words, seven at
  most. `cast`, `congruence`, `symmetry` and `transitivity` stay nouns.
- **Names of the world outside** stay: `malloc`, `libc`, `epoll`, `tcp`,
  `xor`, `receive` and every C symbol an `external` names.
- `evented.lus` and `ring.lus` hold copies of the same private lemmas;
  they are to become one.

- **One function per operation.** `Less`, `LessOrEqual`, `sum`,
  `difference`, `product`, `quotient`, `remainder`, `minimum` and `maximum`
  are each one function of the prelude that reads an instance of its trait.
  Each is the operation where the table fills the instance:
  `Less(i, count)` is `i < count`, and the name stands unapplied,
  `Sorted(Less, items)`. An instance a program passes is read by its field:
  `order.Less(a, b)`, `addition.sum(...)`, and `Less(a, b, order = order)`
  is LUS2046 naming `order.Less`.
- **What a name means at a number** is a definition private to that
  number's module, which the number's instance holds and no `public` name
  reaches: the recursive `LessOrEqual` of `Natural`, its `Less`, and the `Less`
  of `machine.lus` are such. So `std.prelude` and `std.machine`, both in
  scope bare (2.9), hold one `Less` and one `sum` between them, and `decide`
  and 3.1 still read each number's own head. An operator elaborates to that
  definition at the number, so a comparison costs no unfolding of the
  function that reads the instance. The arithmetic externs are private
  the same way, and the operator is the extern itself.
- **`minimum` and `maximum`** are written once over a `DecidableOrder`,
  from its `decide`: no type writes them. Where the table fills the
  instance they elaborate to the extern, as an operator does: one `min` or
  `max` instruction, whose equation a tuple pattern names,
  `(minimum = m, same = e) = minimum(a, b);`, and whose value 3.1 reads as
  `natural_minimum`. So `minimum(a, b)` there is no second spelling: no
  operator writes it.
- **Modules.** A program never writes the table's instances (LUS2046). The
  builders of `Order` are in the module `orders` and those of
  `DecidableOrder` in `decidable_orders`, plural, so that a binder named
  after its trait hides no module (4.7).

## Traits of operations

`std/` declares one trait per operation, and a type implements the ones it
has: a vector has `Addition` and no `Multiplication`. An instance is passed
as in 4.7, with no new word and no search: as a key where the body calls
through it, and as an erased binder where it only names it in types, as
`A: ghost Allocator` is.

**The table.** For a number of the language the checker fills a binder of
these traits from a fixed table, as it takes an operator's extern: a key
or an erased binder, of a function or of a type former,
`SortedMap(K = u64)` included. It fills after unification and before a
default; where `T` is still open there, at the end of the definition, after
the literals. Each entry at the integer types is a function of the sign and
the width, so it fills at `MachineInteger(sign, width)` with the keys open, as
`machine.lus` writes its code. Writing the table's own instance, or one
that converts to it, is LUS2046, checked on the source: a generic body
that passes its own instance on writes none, whatever `T` becomes, and any
other instance at a number is legal, `sort(items, decidable_order =
decidable_orders.reversed())` for a descending sort of `u64`. A trait a
program declares is never filled by the table: its instance is passed, or
takes a default.

| Number | Traits the table gives |
|---|---|
| `Natural`, `Integer` | `Order`, and the five arithmetic traits |
| `Part` | `Order`, `Addition`, `Multiplication` |
| the eight integer types | `DecidableOrder` and the `Order` inside it, `DecidableEquality`, the five arithmetic traits |
| `f32`, `f64` | `Addition`, `Subtraction`, `Multiplication`, `Division` |
| `Pointer(T)` | none: its `==` decides the equality of two numbers |

At the integer types the `Order` is read off the numbers: `Less(a, b)` is
the `Less` of `natural(a)` and `natural(b)`, or of `int` where they are signed,
and `LessOrEqual` likewise, so a claim about two `u64` is the claim about
their numbers whichever way it is reached. `Equal` computes the same way
(the equality section).

**Arithmetic.** `Addition`, `Subtraction`, `Multiplication`, `Division` and
`Remainder`, over `T: Type`. Each has a field `Owes`, what the operation
owes, nothing by default, and the operation itself, of one shape:
`sum: function (a: T, b: T, owes: Owes(a, b)) -> T`. `Addition(u64)` owes
`Fits`, `Addition(i64)` `Fits` and `Under` together, `Addition(f64)`
nothing. At a number the operator is the extern itself, which gives the
equation of 2.12; the instance's field wraps it and gives the value alone,
so generic code knows of a sum its type and nothing more. The class of a
field is computed at the instance (rule 2 of 1.3), so the `sum` of
`Addition(Natural)` is erased and that of `Addition(u64)` runs. A generic
function that adds asks for what each sum owes and passes it, so a total
over `u64` is refused with its counterexample and one over `f64` passes.

**Order.**

- `Order(T)`, `ghost`: `Less`; `LessOrEqual`, by default `Not(Less(b, a))`;
  the laws `irreflexive` and `transitive`; `trichotomy`, a ghost function
  that tells which of `Less(a, b)`, `Equal(a, b)` and `Less(b, a)` holds,
  with its proof, and computes as `Accessible` does; and the two laws that
  tie `LessOrEqual` to `Less`, in goal form. Every ordered type has one,
  whether its values run or not. `trichotomy` is what lets a proof split
  on two values without the classical module, so antisymmetry, the laws of
  a pair and of a list, and `orders.partial` are proved once, generically.
  `rationals.lus` decides its order the same way.
- `DecidableOrder(T)`, `free`, over `T: free Type`: `order: Order(T)` and
  `decide`, which runs. A type whose values are copyable data writes this
  one, and its claims read the `Order` inside. A type whose values do not
  run writes `Order` alone: no code holds its values. Each ordered type
  writes one instance.
- `PartialOrder(T)`, `ghost`, for an order that is not total, sets by
  inclusion: `Less`; `LessOrEqual`, by default `Or(Less(a, b), Equal(a,
  b))`; `irreflexive`, `transitive`, and the laws that tie `LessOrEqual` to
  `Less` and `Equal`, in goal form. `orders.partial(order)` gives the
  `PartialOrder` of an `Order`, its laws proved from `trichotomy`, for a
  lemma about partial orders. A partial order that runs is decided by a
  function by name; no generic algorithm takes one.

`decide` takes two values and gives `Comparison(Less(a, b), Equal(a, b),
Less(b, a))`, one case with its proof. It holds no token, so it is a term:
it runs under `constant`, stands in a type, and a proof may call it. Its
proofs come from the comparisons of numbers it calls and from `Equal` of a
record, computed field by field; a case given the wrong proof does not
check. The prelude declares `Comparison`, `free` as `Decision` is so that
its tag runs, with the constructors `.Less(proof)`, `.Equal(proof)` and
`.Greater(proof)`, and `Or`, a `proposition`, with `.Left(proof)` and
`.Right(proof)`. The form `decide(Less(a, b))` and the field `decide` are
one word for one act: the form decides a claim of the table, the field
decides for its instance.

**Data in memory.** A `ArrayList` is indexed by its items and used once, so no
`DecidableOrder` has it as carrier. Its order is that of its contents,
`orders.list(item)` over `List(T)`, and
`array_list.decide_order(left, right, item)` reads both through their addresses
with read accesses and gives the `Comparison` of `left.items` and
`right.items`. Text is ordered the same way, and so is a value used once
held behind an address, a heap of `Task`s by deadline. A function that
takes tokens is an action (4.5), so such a comparison runs in code only.
`std/` names its function type once, `InPlaceDecider(T, order)`, so every
container keyed by data in memory takes the same kind of value, with the
tokens in its type (4.5).

**Building an order.** Each builder is a function the checker runs, so
what it gives is a value form, usable as an instance, through which a call
is direct (2.15). It takes its parts as binders the table fills, so the
order of a number is never written:

- `list(item)`, in `orders`: lists item by item, lexicographic. The first
  difference decides, and a list that ends first comes first.
- `pair(first, second)`, in both modules: two values. The first decides,
  and on a tie the second.
- `by_key(key, key_order)`, in both modules: the order of a key computed
  from the value, with the key's order and a proof that the key tells any
  two values apart, found where conversion shows it. `Point` is ordered by
  the pair `(x, y)`, and eta of records shows that the pair tells two
  points apart.
- `reversed`, in both modules, of one order: the opposite order, as Rust's
  `Reverse`, Haskell's `Down` and Mathlib's `OrderDual`: a descending
  sort, a heap of the largest.
- `from(Less, decide, irreflexive, transitive)`, in `decidable_orders`: an
  order written by hand. It takes `trichotomy` from `decide`, so no type
  that runs writes `trichotomy`.
- `equality`, in `decidable_orders`, of one `DecidableOrder`: the
  `DecidableEquality` its `.Equal` case gives.

Rust's `derive(Ord)`, Mathlib's `LinearOrder.lift'` and Haskell's
`comparing` do this job. An order no piece builds proves its laws by hand,
where in Rust a wrong order breaks `sort` with no error.

A key that does not tell values apart, records sorted by age, is no order
of the records. Such a sort takes the key and the key's `DecidableOrder`,
as Rust's `sort_by_key` does, and so does a record with a ghost field,
whose equality no code decides.

**Equality.** `Equal` needs no trait. `DecidableEquality(T)`, `free`, over
`T: free Type`, decides it in code: its field `decide` takes two values
and gives `Decision(Equal(a, b))`.

**Floats** have no order trait and no `DecidableEquality`. The IEEE `<=` is
no order: `NaN <= NaN` is false, and `0.0 <= -0.0` and `-0.0 <= 0.0` hold
of two values that are not `Equal`; Rust's documentation of `PartialOrd`
says so. Their comparisons come from the table: `Before`, `BeforeOrSame`,
`Same`. Floats with no NaN, modulo `Same`, a quotient, are ordered by `<`.

```
public Order = ghost type (T: Type) {
    public Order(
        Less: function (a: T, b: T) -> proposition Type,
        LessOrEqual: function (a: T, b: T) -> proposition Type = function (a, b) { Not(Less(b, a)) },
        irreflexive: function (a: T) -> Not(Less(a, a)),
        transitive: function (a: T, b: T, c: T, ab: Less(a, b), bc: Less(b, c)) -> Less(a, c),
        trichotomy: ghost function (a: T, b: T) -> Comparison(Less(a, b), Equal(a, b), Less(b, a)),
        to_less_or_equal: function (a: T, b: T, no_less: Not(Less(b, a))) -> LessOrEqual(a, b),
        from_less_or_equal: function (a: T, b: T, at_most: LessOrEqual(a, b)) -> Not(Less(b, a)),
    ),
};

public DecidableOrder = free type (T: free Type) {
    public DecidableOrder(
        order: Order(T),
        decide: function (a: T, b: T) -> Comparison(order.Less(a, b), Equal(a, b), order.Less(b, a)),
    ),
};

// money.lus: values that do not run, ordered by cents; the order of Integer from the table
public of_order: Order(Money) = orders.by_key(key = function (m) { m.cents });

// point.lus: copyable values, ordered by x and then y; the orders of u64 from the table
public of_decidable_order: DecidableOrder(Point) = decidable_orders.by_key(
    key = function (p) { (p.x, p.y) },
    key_order = decidable_orders.pair(),
);

fact: Sorted(point.of_decidable_order.order.Less, points)       // a claim reads the Order inside
result = array_list.decide_order(left = name.pointer, right = other.pointer);  // text: the order of u8 from the table
smaller = minimum(a = x, b = y);                                 // u64: one min instruction
closer = minimum(a = p, b = q, decidable_order = point.of_decidable_order);

public total = function (
    T: free Type,
    addition: constant Addition(T),
    never_owes: function (a: T, b: T) -> addition.Owes(a, b),
    zero: T,
    ...
) -> T { ... addition.sum(a = so_far, b = item, owes = never_owes(a = so_far, b = item)) ... };

cost = total(items = prices, zero = 0.0);                                  // f64: from the table
moved = total(items = moves, zero = origin, addition = vec3.of_addition);  // Vec3: passed
bytes = total(items = lengths, zero = 0);                                  // u64: refused, 2^63 + 2^63
```

## Objectivity of propositions and captures

Decided. A thread-relative fact (`In`, `Acquires`, `Releases`) is an
observation, not a statement, and stays `ghost`.

- A proposition is objective by its sort, so `order.Less(a, b)`, a variable
  `P: proposition Type` or a stuck call that gives one needs no fact. No
  thread fact is a proposition; reduction keeps the sort; no squash turns a
  type that is not objective into a proposition; an `external` that gives
  `proposition Type` promises it.
- Each field of a `proposition type` is a proposition, a value fixed by the
  constructor's result indices (as a variable or under constructors only,
  Lean's criterion), or of an objective type. A field of a type parameter
  that is not fixed makes the former ask `Objective(T)` at each use, decided
  as a hole. Anything else is refused at the declaration: write `ghost type`,
  or state the fact of the view value and carry `In(v)` beside it.
- An erased lambda whose result type is objective may mention anything of
  its scope. Thread facts are monotone in the view, so `A -> B` with `B`
  objective is the same at every view (iRC11's Kripke reading). Every thread
  fact, now and later, is monotone. A lambda whose result is not objective
  keeps LUS4028.
- Function types stay objective: no modes. Rejected:
  - a law of objectivity per trait, which covers only the traits that carry it;
  - a parameter on each generic function, which spreads through every signature;
  - modes à la Rust or OCaml, which in a theory with proof irrelevance sit on
    every binder, need mode polymorphism, and meet the opaque case again at
    the crossing.
- Sources: iRC11 (POPL 2020) and Iris `pure_objective`; ATS `prop`/`view`;
  Rocq SProp and Lean's subsingleton criterion.

## How a call fills its binders

Decided: what is implicit is read off the declaration alone; nothing is
inferred from where a binder occurs.

1. **A function that runs.** A binder that runs is written by name. Every
   other binder (types, proofs, tokens, facts, keys) is implicit by its
   class, with no mark: the checker finds it, or the call writes it by name
   after the named entries, in the order of the declaration.
2. **A type former or an erased function.** Every binder is positional, in
   order, and `_` in a place asks the checker this once. A binder with a
   default, `= _` or `= e`, is implicit: left out, or written by name after
   the positional entries. `= _` is found by the checker at each call, as
   `_` is: by unification, a decision of section 3, the table, or search.
   `nth = ghost function (T: Type = _, items: List(T), ...)`.

This replaces the occurrence rule ("left out where it occurs later, not under
a defined function"), the found binders, the propositions of the call, the
eight traits of the table and the implicit `Objective` parameter of a former.
As in Lean (`{T}`), Agda and Rocq, implicitness is written. Rejected: names
everywhere, which bloat every type; `= _` on the binders of functions that
run, which their classes settle; inference from occurrence, which writers
get wrong.

Which binders are implicit is no part of a function type: conversion
ignores it, as Lean 4 and Rocq do, and a call reads the roles of the type
it goes through.

Decided after the merge, written into `lang.md` 2.3 with the checker and the
migration, by `lus check --fix`:

- **Implicit is `= _` everywhere.** A binder of any function, type or
  constructor is left out where its declaration writes `= _` (the checker
  finds it) or `= e` (a default); any other binder is written. A function
  that runs marks its types, tokens, proofs and keys `= _` too, so that the
  declaration says what a call leaves out with no class to know.
- **How a binder is written stays as it is.** At a function that runs, a
  constructor of a type that is not `ghost` and a `loop`, by name; at an
  erased function, a type former and a constructor of a `ghost` type, by
  position. An implicit binder a call writes goes by name after the others.
- **One spelling, by four errors:** writing a `= _` binder the checker
  finds there; writing a default's own value; `= _` on a binder nothing can
  find (no later binder and no result fixes it where unification inverts,
  and it is no proof, token or key the checker decides or searches); a
  default on a binder that runs.
- A binder that the result fixes may be `= _`: a lemma used against a goal
  takes its arguments from it. Where no call has a goal, as at
  `trichotomy`, the declaration writes the binder positional.

Rejected: every argument positional, which lets two values of one type be
swapped unseen; classes deciding implicitness at a function that runs, which
a reader cannot see in the declaration.

Still to do in this round, before the whole suite runs. The migration runs
last, once every other branch is in, as it touches nearly every file:
- The migration of `std/` to the rule above: `= _` on every binder a
  function that runs finds by its class today, and a binder every call
  writes made positional, from what the compiler sees of every call. A count
  of the calls the checker read missed the modules that failed, and made
  positional binders those calls leave out.
- `lus check --fix`: each error of spelling carries its fix as an edit, and
  the option applies them. The Luminus sources of the tests leave the
  strings of `lus_elab`'s tests for `.lus` files, a snapshot is written
  again by `--bless`, and most fixtures mark only the code and the line.

## Floats

- A float crosses to C in the registers the C convention of the target
  gives; LUS6012 goes.
- A comparison and a test of floats compute in `constant`, as their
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
8. Not lifted yet: ranges of two counts (3.2).

Decided: the rule of 4.8 stays, and is checked. The content of an invariant
is at the lowest level of 1.4, and the driver binds a task's state in one, so
the state of an async function keeps no type or family of types as a value
across an `await` (4.11, LUS2006). What a term over its indices and its small
kept values names is no field: `f(P) { g(P).await }` and
`Q = pick(x); g(Q).await` pass, and a family an `await` gave is refused. The
driver's requests carry names, not families. Rejected: the later modality of
Iris in the model, which costs a credit at every open of an invariant and
fails two ghost opens in a row; a content that holds codes is unsound
without it (Krebbers et al., ESOP 2017). It comes back if a real program
keeps a family an `await` gave.

The rules of spelling stay: LUS2018, LUS2026, LUS2003, LUS2032, LUS2028,
LUS1012, LUS2037, LUS4016 each keep one way to write a thing.

## The body of a row reached on two paths is one block

`lang.md` 5 says the copies of such a body jump to one block. The backend
lowers each copy where it stands for now. The first backend, on core values,
renamed a copy into the scope of its `match` and compared copies as printed
terms. The backend on kernel values holds the store read-only, so the copies
are compared without building a term: a walk of two terms side by side, with
each variable read through the move, or a body at the `match`'s scope written
by the checker and checked by the kernel.

## Not in this round

- Operators on a declared type or a generic `T`, and an instance found for
  a declared type: overloading.
- Callbacks to C (LUS6011).
- A task chosen at run time, an explicit boxed task, and the two async
  restrictions: two causes of LUS2044 (2.5), an async function that awaits
  itself through a box (2.5).

## Order of work

1. The words, `allocate` and `deallocate`, the bits by name: mechanical.
2. `proposition`, the observational equality, tokens, `LessOrEqual`, and rules 1 to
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
