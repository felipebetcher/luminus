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
  stays a `cast` that 3.4 inserts. Its cost on the corpus decides how it
  is built.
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

- Operators take the numbers of the language and addresses, nothing else:
  `Nat`, `Int` and `Part` where nothing runs, the eight integer types and
  the two float types, and `==` and `!=` on two `Ref(T)`. No declared type
  and no generic `T` takes one, so an operator is never a hidden call
  (2.12).
- No `!`, `&&` or `||`. A short circuit is a branch, and an operator is one
  instruction bound in front of its statement (2.12). Tests chain with a
  binding with exits: `.Yes = i < count else { .No { .None } };`.
- Six comparisons: `<`, `<=`, `>`, `>=`, `==`, `!=`, each one instruction
  (`icmp ult`, `ule`, `ugt`, `uge`, `eq`, `ne` on unsigned operands).
  Operands run left to right, so `f() > g()` and `g() < f()` are two
  programs.
- An operator is one term wherever it stands. `a + b` is the number
  `sum(a, b)`, and `a < b` is the claim `Less(a, b)`. Where a type is
  expected the claim is that type. In code that runs the claim is decided:
  `a < b` is `decide(Less(a, b))`, a `Decision(Less(a, b))`, and the proof
  its `.Yes` carries has the type the claim is. Today a comparison in a
  type is LUS2016 (2.12).
- The claims: `a < b` is `Less(a, b)`, `a <= b` is `LessEqual(a, b)`,
  `a > b` is `Less(b, a)`, `a >= b` is `LessEqual(b, a)`, `a == b` is
  `Equal(a, b)`, `a != b` is `Not(Equal(a, b))`.
- The claim of a comparison is what its code decides. On floats `a == b`
  is `Same(a, b)` and `a < b` is `Before(a, b)`, the comparisons of IEEE
  754: `0.0 == -0.0` holds and `Equal(0.0, -0.0)` does not. On two
  `Ref(T)`, `a == b` is `Equal(address(at = a), address(at = b))`.
- `decide(P)` is a form of the checker with a fixed table, as an operator
  is: each entry is an `extern` of `machine.lus`, `floats.lus` or
  `memory.lus`, one instruction. A program writes it only where no
  operator serves, `decide(InRange(i))` with `InRange(i)` defined as
  `i < count`. A claim outside the table is an error:
  `decide(Equal(f, g))` of two functions.
- Where `Nat` or `Int` is expected, `+`, `-`, `*`, `/` and `%` are the
  functions of those numbers, with no width, and an operand of a machine
  type is read by `nat` or `int`. Where `u64` is expected, an operator is
  the machine's, erased where its position is. The position says whether
  it runs; the expected type says which operation it is.
- In a type, two operands that give no type are `Nat`, or `Int` where one
  is negative: `1 < 2` is `Less` of `Nat`. A machine operand beside a
  `Nat` or an `Int` is read by `nat` or `int`, and a `Nat` beside an `Int`
  by `.NonNeg`: each reading is injective. In code two literals stay
  LUS2002 and two types stay a type error, since there the width matters.
- `-` on `Nat` owes `b <= a`, as in code; `/` and `%` owe a divisor that is
  not zero. Nothing else is owed: there is no width.
- The operator is the one spelling: `sum(x, y)`, `Less(a, b)`,
  `decide(Less(a, b))` or `nat(cap)` where an operator serves is an error
  that names the operator. A name stands unapplied where no operator can:
  `Sorted(Less, items)`, `fold(items, sum)`.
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
// from here inside: Less(i, count), the type `i < count` is where a type is expected
```

## Names

A name is whole words, as `allocate`, `square_root` and `shift_left` are
already. An abbreviation has two readings (`rem`, `div`), and the naming
guidelines of Swift and .NET refuse one. A type, and so a claim, starts
with a capital; a function that gives a value does not.

| Now | Name |
|---|---|
| `Eq`, `Dec` | `Equal`, `Decision` |
| `Lt`, `Le`, `IntLt`, `IntLe`, `PartLt`, `PartLe` | `Less`, `LessEqual`, in the module of each number |
| `add`, `sub`, `mul`, `div`, `rem` of `Nat`, `int_add` and the rest, `part_sum`, `add_exact` and the rest | `sum`, `difference`, `product`, `quotient`, `remainder`, in the module of each number |
| `add_wrap`, `add_checked` and the rest | `wrapping_sum`, `checked_sum` and the rest |
| `lesser` and `greater` of `Nat`, `min`, `max` | `minimum`, `maximum` |
| `lt`, `le`, `eq`, `ne`, `eq_ref`, `ne_ref` | `decide_less`, `decide_less_equal`, `decide_equal`, `decide_not_equal`: entries of `decide`, which a program never names |
| `Ord` | `Order` and `DecidableOrder` (below); the `Order` of `atomic.lus` becomes `MemoryOrder`, as C++ names it |

- The arithmetic names are nouns: the five exist as nouns, `remainder`
  has no verb, and the float externs are named so already.
- Each name is one function of `std/` that reads an instance of its trait
  (below), and where the table fills the instance it is the operator
  written out: `Less(i, count)` is `i < count`. What a name means at each
  number is a field of that number's instance: the `Less` of `Nat`, by
  recursion, is a field of `Order(Nat)`.

## Traits of operations

`std/` declares one trait per operation, and a type implements the ones it
has: a vector has `Addition` and no `Multiplication`. An instance is passed
as a key, as in 4.7, with no new word and no search. For a number of the
language the checker fills the key from a fixed table, as it takes an
operator's extern. Writing the key the table gives is an error, one
spelling. A trait a program declares is always passed.

**Arithmetic.** `Addition`, `Subtraction`, `Multiplication`, `Division` and
`Remainder`, over `T: Type`. What an operation owes is a field, `Owes`,
nothing by default: `Addition(u64)` owes `Fits`, `Addition(f64)` owes
nothing. The class of a field is computed at the instance (rule 2 of 1.3),
so the `sum` of `Addition(Nat)` is erased and that of `Addition(u64)` runs.
A generic function that adds asks for a hypothesis decided at the call, so
a total over `u64` is refused with its counterexample and one over `f64`
passes.

**Order.** Three traits, each holding the one before it:

- `PartialOrder(T)`, `ghost`: `Less`; `LessEqual`, by default `Less` or
  `Equal`; `irreflexive` and `transitive`. For an order that is not total,
  sets by inclusion.
- `Order(T)`, `ghost`: the same fields and `trichotomy`, with its
  `PartialOrder` a field computed from them. Every type has it, whether it
  runs or not. Where `Less` is arithmetic, 3.1 finds the three laws, so an
  instance writes `Less` alone.
- `DecidableOrder(T)`, `free`: `order: Order(T)` and `compare`, which runs.
  A type that runs has this one. A type that does not run has `Order`
  alone: no code can look at its values. Each type writes one instance.

`compare` takes two addresses and a read access to each, as `vec.get` does
and as Rust's `cmp(&self, &other)`: a `Vec` or a text is used once, and a
search that holds part of an access cannot move a value out. It gives
`Comparison(Less(x, y), Equal(x, y), Less(y, x))` of the two contents, each
case with its proof, and the accesses back. The proofs come from the
comparisons of numbers it calls and from `Equal` of a record computed field
by field; a case given the wrong proof does not check. A function that
takes a token is an action (4.5) and no proof calls it, so `trichotomy`
stays a field of `Order`.

**Building an order.** `std/` builds an order with its laws and its
`compare`, so a declared type rarely proves one by hand:

- `lexicographic`: lists item by item. The first difference decides, and a
  list that ends first comes first. The order of `Vec` and of text.
- `pair`: two values. The first decides, and on a tie the second.
- `by_key`: the order of a key computed from the value, a key that tells
  any two values apart. `Point` is ordered by the pair `(x, y)`.

Rust's `derive(Ord)`, Mathlib's `LinearOrder.lift'` and Haskell's
`comparing` do this job. An order no piece builds proves its laws by hand,
where in Rust a wrong order breaks `sort` with no error.

**Equality.** `Equal` needs no trait. `DecidableEquality(T)`, `free`,
decides it in code for a type that runs, taking addresses as `compare`
does.

**Floats** have no order trait and no `DecidableEquality`. The IEEE `<=` is
no order: `NaN <= NaN` is false, and `0.0 <= -0.0` and `-0.0 <= 0.0` hold
of two values that are not `Equal`; Rust's documentation of `PartialOrd`
says so. Their operators come from the table: `Before`, `NotAfter`, `Same`.
Floats with no NaN, modulo `Same`, a quotient, are ordered by `<`.

**The table** fills `Order` at `Nat`, `Int` and `Part`, `DecidableOrder`
and `DecidableEquality` at the eight integer types, and the arithmetic
traits at every number. `Ref(T)` has no `DecidableEquality`: its `==`
decides the equality of two numbers.

```
pub Order = ghost type (T: Type) {
    pub Order(
        Less: function (a: T, b: T) -> prop Type,
        LessEqual: function (a: T, b: T) -> prop Type = function (a, b) { Or(Less(a, b), Equal(a, b)) },
        irreflexive: function (a: T) -> Not(Less(a, a)),
        transitive: function (a: T, b: T, c: T, ab: Less(a, b), bc: Less(b, c)) -> Less(a, c),
        trichotomy: function (a: T, b: T) -> Trichotomy(Less(a, b), Equal(a, b), Less(b, a)),
    ),
};

pub DecidableOrder = free type (T: Type) {
    pub DecidableOrder(order: Order(T), compare: ...),
};

// money.lus: a type that does not run; 3.1 finds the laws
pub of_order: Order(Money) = .Order(Less = function (a, b) { a.cents < b.cents });

// point.lus: a type that runs, ordered by x and then y
pub of_order: DecidableOrder(Point) = order.by_key(key = function (p) { (p.x, p.y) });

text_order = vec.of_order(T = u8);                         // lexicographic, from the order of u8
result = text_order.compare(a = left.ref, b = right.ref);  // runs: a loop over the items
fact: Sorted(text_order.order.Less, keys)                  // a claim reads the Order inside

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
