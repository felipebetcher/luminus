# The sweep: no test, fixture or comment names a work package

The rule is `CLAUDE.md`, last bullet: the code, its comments, its tests
and fixtures never mention the plan. Today about 400 lines under
`compiler/` and one under `compiler/tests/build/` break it with tags like
`#[ignore = "LATER: E4"]`, `"a_case",  // E3a` in a `LATER` list, or a
comment `// B3`. You replace every one by the reason in the words of the
language, and you remove those whose reason is gone.

## The words to use

Each tag names what the test waits for. Write the reason as a short
phrase, the same phrase for the same reason everywhere, with a `lang.md`
section when one rule is the reason. The map from tag to reason:

| Tag | Reason to write |
|---|---|
| E4, K6 | `waits for the ending check` (recursion, measures, `wf_lex`, the fuel search: lang.md 4) |
| B3 | `waits for the build of a whole program` (`main`, keys and constants in the backend, the CLI's build, the C symbols of the root module) |
| MB1 | `waits for the layouts of cells` |
| MB2a, MB2b | `waits for lends and paths in the backend` / `waits for the externs table of the backend` |
| ME1a | `waits for places, literals and allocation` (lang.md 2.10) |
| ME1b | `waits for lends` (lang.md 2.10, the content discipline) |
| ML1 | `waits for the lends pass` |
| L1a, L1b | `waits for the library ladder` / `waits for the corpus` |
| S5 | look at the case: it is probably `waits for the build of a whole program` or a stale tag |
| E1, E1a, E1b, E2, E3, E3a, E5, K2a, K2b, K5, M1, B2 | these are built. Take the tag off, run the test or the case; if it passes, it stays without a tag (and the `LATER` entry goes); if it fails, the reason is what the failure says, in the same words (`waits for the refinement of a path in the context`, `waits for the kernel's builtin of succ_u64`, `waits for a match on a record with a runtime field to report usage`). Report every one of these with the failure text. |

A `LATER` list keeps its shape (a `&[&str]` with one comment per entry, or
one comment per group of entries with the same reason). An `#[ignore]`
carries the reason in its string. A bare comment `// E3a` on a line of
code or a test becomes the reason or is deleted if the line says it
already.

The words `LATER`, `later` may stay as the name of the list. The words
milestone, package, wave, round, review, orchestrator, agent, plan,
scratchpad, `compiler.md` and every tag of the table must be gone from
`compiler/`, `std/` and `examples/` when you finish. Check with:

    grep -rnE 'LATER: *[A-Z]+[0-9]|// *(E|K|B|M|S|F|H|D|R|ME|MC|MB|ML|L)[0-9]' compiler std examples
    grep -rniE 'milestone|orchestrator|scratchpad|compiler\.md' compiler/crates compiler/tests std examples

Both must print nothing (the second may print lines about a `round` of a
loop or a `round trip`; leave those).

## The files

    compiler/crates/lus_cli/tests/{elab_fail,holes,check,check_fail,build,cli,library,kernel,parity,modules}.rs
    compiler/crates/lus_cli/src/lowering.rs
    compiler/crates/lus_elab/tests/{elab_loops,elab_measure_search,elab_memory,elab_inductive,elab_operators,elab_holes,elab,elab_forms}.rs
    compiler/crates/lus_backend/tests/{leaves,facts_lowered,externs,body,erase,differential,instance}.rs
    compiler/crates/lus_core/src/check/usage.rs
    compiler/crates/lus_kernel/tests/{evidence,mutants}.rs
    compiler/tests/build/sum_to_hundred/main.lus

Do not change what a test asserts. Do not un-ignore a test whose tag is
in the "waits for" rows of the table: those features are not built.

## Report

`compiler/check.sh` must pass. Report: the two `grep` outputs (empty), the
count of tags replaced, every test of the "built" row you un-ignored, and
every one that still fails with its failure text and the reason you
wrote. Stage with `git add -A`, do not commit. End with the absolute path
of your worktree and `git status --short`.
