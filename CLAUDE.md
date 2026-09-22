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

There is no compiler yet. The repository is the design.

- `lang.md` is the language reference. It is the source of truth.
- `examples/` is the standard library and sample programs, written in `.lus`.
- `comparison/` is one program in C, Rust and Luminus.
- `compiler.md` is the plan for the compiler: decisions, pipeline, milestones.
- `compiler/` is the compiler, a Cargo workspace. `compiler/plan/` is the
  execution plan: the protocol for the agents that build it, and one file for
  each milestone.

## Rules

- Keep `lang.md` and the `.lus` files in sync. A syntax or rule change updates
  both.
- Prove every lemma. `extern` and `axiom` are the only trust boundary, so never
  add one to skip a proof.
- A design decision gets a row in section 7 of `lang.md`. An unresolved one goes
  in section 8.
- Write in English, in plain short sentences, like `lang.md`.
- Commits follow Conventional Commits: `docs(lang): ...`, `feat(examples): ...`.
- The code, its comments, its tests and fixtures, and every commit message
  never mention the plan: no `compiler/plan`, `compiler.md`, milestone,
  package, wave, round, review, orchestrator or agent. A comment says why in
  terms of the language and the code, and cites `lang.md` by section when a
  rule of the language is the reason. Only the files under `compiler/plan/`
  name those things.
