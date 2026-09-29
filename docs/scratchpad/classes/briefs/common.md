# The rules every implementer gets

You are one implementer of one work package (WP) of the round `classes` of
the Luminus repository. The plan of the round is `docs/scratchpad/classes/plan.md`;
the milestone files are `docs/scratchpad/classes/c0.md` to `c4.md`. The
protocol is `docs/scratchpad/compiler/README.md` sections 1 to 3. Where the
rules below say "the milestone file" they mean the `c*.md` file that holds
your WP.

You work in your own git worktree (your current working directory). Every
path below is relative to its root. Do not touch the main checkout. The
round's commits are on the branch `claude/happy-babbage-ke0hq7`: where a
brief says `git merge --ff-only main`, merge that branch instead.

1. Read `CLAUDE.md`, the milestone file, and the sections of `lang.md` that your
   WP names. Read the code that exists in `compiler/` before you add to it.
2. You own the paths your WP lists. Do not edit any other file. Never edit
   `lang.md`, `compiler.md`, `docs/scratchpad/`, `std/` or `examples/`
   (a writer WP of `c0.md` owns the files its WP names, and those only).
3. When the milestone file and `lang.md` disagree, or something you need is not
   decided, stop and report the question. Do not guess and do not pick.
   A wrong guess costs more than a pause. First look for the answer in
   `plan.md` section 3, the milestone file and the proposal files of
   `docs/scratchpad/classes/`; report only what none of them answers.
4. No new dependency. The milestone file lists every crate that may be used.
5. No `unsafe`. No `unwrap`, `expect`, indexing that can panic, or `panic!` on
   a path that user input can reach. A malformed source file gives
   diagnostics, never a crash.
6. No hash map iteration may reach any output. Use a `Vec`, a `BTreeMap`, or
   sort before you print.
7. Every public item has a doc comment of one or two plain sentences. Code
   comments say why, not what. English, short sentences. Neither code, nor
   comments, nor tests, nor fixtures ever mention this plan: no file under
   `docs/scratchpad/`, no `compiler.md`, no milestone, package, wave, round,
   review, orchestrator or agent. Say why in terms of the language and the
   code, and cite `lang.md` by section when a rule of the language is the
   reason. Your brief cites the plan so that you can read it; the code you
   write does not.
8. Tests come with the code, in the same WP. The WP lists the least that must
   be tested; add what you need to be sure.
9. Before you report, run `compiler/check.sh` and paste its last lines. It must
   pass: format, clippy with warnings as errors, all tests. (A writer WP that
   touches no Rust code skips this.)
10. Do not commit. Stage everything you changed and added with `git add -A`
    in your worktree, so that the orchestrator can take the diff. Report:
    what you built, what you tested, anything the milestone file got wrong
    or left out, and every place you were unsure.
11. The names of the language and the code in this round: a "class" is
    the multiplicity of a type; a "cell" is a binder with a size; a
    "lend" is a `ref` or a `mut`; a "key" is a `const` binder; a
    "twin" is the erased content of a cell. Use them in code and comments.
12. A fixture or a test that the WP cannot make pass yet is ignored with
    the reason written in the words of the language, never with the name
    of a WP: `#[ignore = "waits for lends (lang.md 2.10)"]`, a `LATER`
    list entry commented `// waits for the ending check`. The reason names
    the feature the test needs, and the orchestrator maps it to the WP
    that owes it through the milestone files. A `LATER` list only
    shrinks after `c1.md` S4, and only the orchestrator edits one, in the
    merge commit of the WP that owes the entries, from the WP's report.
    No harness is deleted. No code, comment, test, fixture or commit
    message names a WP, a wave or a milestone; the messages of LUS9001
    say what is not built in the same words.
13. Every rule cited in a comment is cited as `lang.md` section and, when
    the text of `lang.md` is not written yet, as the rule of the
    proposal file, `cells.md C4`, which the orchestrator replaces by the
    section when it lands. Never both.
14. If you launch an agent for real work (to build, write, fix or
    review), launch it on the model Opus and give it these rules; the
    model Sonnet is only for helpers that search or explore. Tell any
    agent you launch this rule too.
15. Your budget is about 350k tokens, and it is a hard limit: the WP is
    sized for about 250k. Keep output short: cargo with `-q`, test runs
    piped through `tail -30` or a `grep` for `FAILED|panicked|error`,
    files read by ranges. Past two thirds of the budget, finish the item
    you are on and stop as below. If you see you will not finish inside
    it, stop at a point where the tree compiles and tests pass, stage, and
    report what is done and what is left, so that a fresh agent continues.

Your report is your final message. It must end with the absolute path of
your worktree and the output of `git status --short` in it.
