# Language

What this round decides: the words that mark how a value is used, a sort
of claims, `prop`, and the rules of `lang.md` that refuse sound programs.
Compatibility is no criterion: `std/` and `examples/` are rewritten to
whatever the language becomes.

## Decided, not written yet

### Marks are words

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
- `free` and `linear` are Austral's two universes. `ghost` and `tracked`
  are Verus's modes. `prop` is the sort of Lean and Coq. `ghost`, not
  `erased`: `tracked` and `prop` are erased too.

```
pub Dec    = free type (P: prop Type) { pub Yes(proof: P), pub No(refutation: Not(P)) };
pub Buffer = linear type { ... };
pub Le     = prop type (m: Nat, n: Nat) { ... };
Total      = ghost type { ... };

fill = function (T: free Type, value: ghost u64,
                 access: tracked Access(at, value), F: const Machine) -> ...
```

### Memory

`alloc` becomes `allocate` and `free` becomes `deallocate`, as Rust's
`Allocator`, C++'s `std::allocator` and Austral name them. `free` is then
the mark.

### `prop`

A `prop type` is a claim: what matters is that a value exists, not which
one.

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
  gives anything: `Eq` transports, `Empty` refutes.
- No impredicativity: a `prop` that quantifies over `prop`s sits a level
  up, as a type does. Lean's conversion is undecidable through `Acc` in an
  irrelevant sort; here `Acc` stays `ghost` and computes (`lang.md` 2.14).
- In `std/`: `Eq`, `Le` and so `Lt`, `Empty`, `Not`, the facts of
  `atomic.lus` such as `ViewLe`. Not `Acc`, `Dec`, `Order`, nor ghost data
  such as `List` and `Nat`.
- How to choose: a claim (`Le`, `Sorted`, `Reach`, `Aligned`) is a `prop`.
  A thing a program computes with (`Path`, `Acc`, a ghost list) is `ghost`.
- What it buys:
  - `nth_same` and its call in `vec.lus` go;
  - a proof kept in a value is one value whatever the proof (`Holds` in
    `examples/binary_search.lus`, an index that knows it is in bounds);
  - a relation by rules (`Reach`, `Perm`) needs no restatement as a
    recursive function;
  - excluded middle can be stated later without a value no machine
    computes.
- What it costs: a function that computes data from which rule proved a
  `prop` is refused, and takes a `ghost` type instead (`Path` beside
  `Reach`). Every `match` on a proof of `Le` seen in `std/` gives a proof
  of `Le`; check them all.
- It replaces rationale 1.3 "No `Prop` universe", and the rejected
  alternatives that rest on it: 2.3 (the proposition search, the K rule),
  3.1 (`decided` terms), 4.9 (the map as a trie).

### A comparison where a type is expected is a claim

There `a < b` is `Less(a, b)` and `a == b` is `Eq(a, b)`. Anywhere else
each is the test that runs and gives a `Dec`, as now. Today a comparison in
a type is LUS2016 (2.12).

```
fill = function (items: List(u64), index: u64, count: u64,
                 in_bounds: index < count) -> u64 { ... };
```

## Open

- `prop { condition }`: the word before a condition, as in
  `in_bounds: prop { index < count }`, where `index < count` alone is
  already the claim (above). It is a mark that changes nothing, item 10.
- Excluded middle, once `prop` exists.
- A task chosen at run time. `Machine` holds types, so it is a key or
  nothing (4.11), and a router or a set of plugins chosen at run time
  cannot be written. An explicit boxed task would do it: the frame in an
  allocation the program sees, `step` called through a code address.
- Rules of `lang.md` that refuse sound programs, in the order to take
  them:
  1. Eta for records and tuples (2.10, LUS2001).
  2. Congruence at a dependent position (3.2, LUS3002). The stated reason,
     "uniqueness of identity proofs in the core", already holds through K.
  3. A path on a type of one constructor that refines an index (2.10,
     LUS2011).
  4. Injectivity and disjointness of the constructors of an indexed type
     in the decider (3.2).
  5. Callbacks to C (LUS6011): a mark of C's convention on a definition,
     as Rust's `extern "C" fn` and Zig's `callconv(.C)`.
  6. Floats to C (LUS6012): floats classified in the backend's ABI.
  7. Level polymorphism, inferred per definition with no variable written
     (1.4, LUS2006). `std/` worked around its absence three times.
  8. Function extensionality: a primitive, or an observational `Eq` on
     functions.
  9. Each said to be needed by no program yet: a spec over a call through
     a function value (LUS4021), the bound of `nat(x)` at an open width
     (3.1), positivity through a type function (LUS5004), a tag over one
     decided pair (5), `Valid` of a tag that is not closed (3.5), ranges
     of two counts (3.2), two causes of LUS2044 (2.5), a local function
     with a `const` result (LUS2018), an async function that awaits itself
     through a box (2.5), an invariant over a `Type` field (4.8).
  10. Rules of spelling that refuse no program: the redundant marks of
      LUS2018, LUS2026, LUS2003, LUS2032 (no shadowing), LUS2028, LUS1012,
      LUS2037, LUS4016.

## Order of work

1. The words, and `allocate` and `deallocate`: mechanical, and the whole
   gate shows nothing changed in meaning.
2. `prop`, in the checker and in the kernel, the kernel from `lang.md`.
3. Items 1 to 4 above, which `prop` makes simpler.
4. Items 5 and 6, then items 7 and 8.

The boxed task is not in this round: it is a round of its own.

## Sources

- Austral, the universes `Free` and `Linear`:
  https://austral.github.io/tutorial/generic-types
- Verus, modes `ghost` and `tracked`:
  https://verus-lang.github.io/verus/guide/reference-var-modes.html
- Idris 2, multiplicities erased, linear, unrestricted:
  https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html
- Lean, propositions: https://lean-lang.org/doc/reference/4.21.0-rc3/The-Type-System/Propositions/
- Lean, axioms and computation:
  https://lean-lang.org/theorem_proving_in_lean4/axioms_and_computation.html
- Agda, irrelevance: https://agda.readthedocs.io/en/latest/language/irrelevance.html
- Agda, `Prop`: https://agda.readthedocs.io/en/latest/language/prop.html
- Gilbert, Cockx, Sozeau, Tabareau, "Definitional Proof-Irrelevance
  without K", POPL 2019:
  https://rocq-prover.org/papers/definitional-proof-irrelevance-without-k
- Abel, Scherer, "On Irrelevance and Algorithmic Equality in Predicative
  Type Theory": https://lmcs.episciences.org/1045
- Tejiščák, "Erasure in dependently typed programming":
  https://research-repository.st-andrews.ac.uk/handle/10023/28867
- Move, abilities: https://move-book.com/move-basics/abilities-introduction.md
