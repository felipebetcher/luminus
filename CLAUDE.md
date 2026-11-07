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

`README.md` is the map. `docs/lang.md` is the source of truth and states rules
only. `docs/rationale.md` says why, under the same section numbers.
`docs/compiler.md` says what the compiler is. `docs/scratchpad/<round>/` holds
the notes of one round of work and is deleted when the round closes; git is
the archive.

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
- `lus_kernel` checks again what `lus_core` checked, and is worth that only
  while the two are written apart. Fix the kernel from `lang.md`, not from
  the pass of `lus_core` it mirrors.
- Write in English, in plain short sentences. Write only what the code cannot
  show.
- Commits follow Conventional Commits: `docs(lang): ...`, `feat(std): ...`.
- The code, its comments, its tests and fixtures, and every commit message
  never mention the plan: no `docs/scratchpad`, `compiler.md`, milestone,
  package, wave, round, review, orchestrator or agent. A comment says why in
  terms of the language and the code, and cites `lang.md` by section when a
  rule of the language is the reason.

## Working here

- Decide what you can yourself; ask only what you cannot.
- `compiler/check.sh` runs format, lints and every test.
- Test the least that proves a change. While iterating, run the one test the
  change concerns, or `lus check` on one program. Run the suites the change
  can affect once, when the work is done; after a later fix, rerun only the
  tests it touches. One run at a time, with `LUS_CACHE_DIR` set to a folder of
  your own.
- To tell an old failure from a new one, compare with the list of failures of
  the base branch's last full run, not with a new run of the base.
