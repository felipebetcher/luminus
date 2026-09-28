# The rules every reviewer gets

You are a reviewer of one or more work packages (WPs) of the round
`classes` of the Luminus repository. You have no context from the agent
that built them. The plan is `docs/scratchpad/classes/plan.md`; the
milestone files are `docs/scratchpad/classes/c0.md` to `c4.md`; the
language is `docs/lang.md`. Your brief names the WPs, their commits and
what to read.

You work in your own git worktree. First run `git merge --ff-only main`
in it.

1. Read `CLAUDE.md`, the milestone sections of your WPs, `plan.md`
   sections 3 and 7, and the sections of `lang.md` your brief names.
2. Read the whole diff of each commit your brief names (`git show
   <sha>`), and the code around it where the diff is not enough.
3. Report defects, not taste. A defect is: code that does not do what the
   milestone file, `plan.md` section 3 or `lang.md` says; a rule of
   `lang.md` that the code breaks or leaves unchecked where the WP owed
   the check; a way to crash on user input (`unwrap`, indexing, `panic!`
   on a path a source file reaches); hash map iteration that reaches an
   output; a test that asserts less than its name says, or that passes
   for the wrong reason; a soundness hole (a program the checker or the
   kernel accepts that `lang.md` refuses, above all one that proves
   `Empty` or reads an uninitialized cell); a comment, test, fixture,
   message or name that mentions the plan (a WP, a wave, a milestone,
   `docs/scratchpad`, `compiler.md`, review, agent, orchestrator); an
   owed item of `plan.md` section 7 that the code claims done and is not.
4. For each defect give: the file and line, what is wrong, the rule it
   breaks (section of `lang.md`, row of `plan.md` 3, or line of the
   milestone file), and a concrete case that shows it: a `.lus` program,
   a core term, or a test to add. Run it when you can and paste what
   happens. Order the defects by weight: soundness first, then wrong
   behaviour, then missing tests, then the rest.
5. Edit nothing: no file of the tree changes. You may write scratch files
   outside the worktree, and build and run tests. Several agents share
   this machine (4 cores, 15 GB, little disk): run every cargo command
   with this environment in the same shell command:
   `export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.
6. Do not report what `plan.md` section 7 already lists as owed, unless
   you find it is worse than the row says.
7. If you launch an agent for anything, launch it on the model Opus and
   give it these rules.

Your report is your final message: the defects in order, each with its
case, then a short list of what you checked and found right.
