# Luminus

## Goal

Luminus is a very low-level programming language first. What you read is what
runs: machine integers, addresses, moves, jumps, no GC, no hidden calls, no
implicit destructors.

Proofs and linearity sit on top of that layer. They are erased before codegen
and cost nothing at runtime.

The target user is an LLM. LLMs write Luminus to produce programs that are as
fast as C and that the checker has verified: no out-of-bounds read, no overflow,
no leak of a linear resource, no double free.

When a design choice trades machine control or runtime cost for nicer proofs,
the low-level side wins. A proof feature is welcome only if it erases to zero.

## Repository

`README.md` is the map. In short:

- `docs/lang.md` is the language reference. It is the source of truth, and it
  states rules only.
- `docs/rationale.md` is why each rule is what it is, under the same section
  numbers as `lang.md`.
- `docs/compiler.md` is what the compiler is: decisions, pipeline, checker,
  backend.
- `docs/scratchpad/<round>/` is the working notes of one round of work,
  created with the round and deleted when it closes; git is the archive.
  `docs/scratchpad/compiler/` is the round that builds the compiler: the
  protocol for the agents, the milestones and the briefs.
- `std/` is the standard library and `examples/` holds whole programs, all in
  `.lus`.
- `compiler/` is the compiler, a Cargo workspace.

## Rules

- Keep `lang.md` and the `.lus` files in sync. A syntax or rule change updates
  both.
- Prove every lemma. `extern` is the only trust boundary, so never add one to
  skip a proof.
- A design decision is a rule in `lang.md` and an entry in the same section of
  `rationale.md`: the decision, then the reason and what was rejected. Both are
  edited in place when a rule changes. What is decided and not written yet is
  listed in the round's README.
- A design decision is for the whole language, not for the code that exists
  today. `std/` and `examples/` are evidence, never the whole argument.
  Reason from every use the language will have, in every scenario, before
  reading a count off the library.
- Write in English, in plain short sentences, like `lang.md`.
- Commits follow Conventional Commits: `docs(lang): ...`, `feat(std): ...`.
- The code, its comments, its tests and fixtures, and every commit message
  never mention the plan: no `docs/scratchpad`, `compiler.md`, milestone,
  package, wave, round, review, orchestrator or agent. A comment says why in
  terms of the language and the code, and cites `lang.md` by section when a
  rule of the language is the reason. Only the files under `docs/scratchpad/`
  name those things.
