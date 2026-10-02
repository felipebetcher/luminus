# Luminus

A small dependently typed language with linear resources and zero-cost proofs.
What you read is what runs: machine integers, addresses, moves, jumps, no GC,
no hidden calls, no implicit destructors. Proofs and linearity sit on top and
are erased before codegen. The target writer is a language model.

## The map

| | |
|---|---|
| `docs/lang.md` | the language reference: the rules, the grammar, the errors. The source of truth |
| `docs/rationale.md` | why each rule is what it is, under the same section numbers |
| `docs/compiler.md` | what the compiler is: decisions, pipeline, checker, backend |
| `docs/scratchpad/` | the working notes of a round of work, one folder per round, deleted when the round closes |
| `std/` | the standard library in `.lus`: `prelude` and `machine`, always in scope; `memory`, `bytes`, `device` and `effects`; `ord`, `vec`, `chain` and `dlist`; `ghost`, `prophecy`, `trade`, `invariant`, `atomic`, `threads`, `mutex` and `arc` |
| `examples/` | whole programs: `hello.lus`, `binary_search.lus` next to the C program it is measured against, and twelve more, one for each part of the library |
| `compiler/` | the compiler `lus`, a Cargo workspace; its tests in `compiler/tests/` |
| `model/` | the model in Rocq over Iris that proves what `std/` assumes of memory and of concurrency; `model/README.md` has the versions and the build |

## Running the checker

```
cd compiler
cargo run -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples
```

`compiler/check.sh` runs format, lints and every test.
