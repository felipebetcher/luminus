//! A goal decided where its statement stands (`lang.md` 3.1, "When", and
//! 4.6, "Where the search runs"): with the hypotheses bound before that point
//! and no other, with one of three answers, and with the proof a hole of the
//! same goal is filled with at the end of the definition.
//!
//! A hole whose goal holds no unknown where it is made is decided there; any
//! other waits for the end. Most tests turn on the switch of the context that
//! asks the goal of every hole where the hole is made, whatever it holds, so
//! that a `_` in a body is a goal asked at that statement.
//!
//! Every test runs against the real `std/`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::PathBuf;

use lus_core::ids::TermId;
use lus_core::ids::{Ix, Name};
use lus_core::print::{PrintOptions, print_open_term};
use lus_core::store::Evidence;
use lus_core::term::Term;
use lus_core::zonk::zonk;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::holes::{Asked, HoleError, MentionedBy};
use lus_elab::{Ctx, collect, load, top};
use lus_testkit::{repo_root, snapshot};

/// The disk with one file that is not on it, so that the silent
/// `import prelude` finds `std/prelude.lus` and nothing of `std/`
/// is written to.
struct WithSource {
    path: String,
    text: String,
}

impl Files for WithSource {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if path == self.path {
            return Ok(self.text.clone());
        }
        DiskFiles.read(path)
    }

    fn identity(&self, path: &str) -> Option<String> {
        if path == self.path {
            return Some(self.path.clone());
        }
        DiskFiles.identity(path)
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let mut found = DiskFiles.list(dir)?;
        if let Some(name) = self.path.strip_prefix(&format!("{dir}/")) {
            found.push(name.to_string());
            found.sort();
        }
        Some(found)
    }
}

/// What one goal answered where it was asked, as a test reads it.
#[derive(Debug)]
enum Answer {
    /// The proof, as the core writes it.
    Proved(Proof),
    /// The error a hole would report.
    Refuted(Shown),
    /// The unknown as an error writes it, the hypotheses set aside, and
    /// what the goal answered without them.
    Waits {
        unknown: String,
        set_aside: Vec<String>,
        without: Option<Shown>,
    },
}

/// A proof as the core writes it. Its scope is gone when a test reads it, so
/// each binder it mentions is written by its index, `#0` the innermost.
#[derive(Debug, PartialEq, Eq)]
struct Proof {
    /// The term.
    term: String,
    /// What stands behind it when it is a `decided` term of `lang.md` 3.1:
    /// its goal, the hypotheses it used and its certificate.
    decided: Option<String>,
}

/// An error of a goal: its code, its line, its data and its notes.
#[derive(Debug)]
struct Shown {
    code: String,
    message: String,
    data: Vec<(String, String)>,
    notes: Vec<String>,
}

impl Shown {
    fn of(error: &HoleError) -> Shown {
        Shown {
            code: error.code.to_string(),
            message: error.message.clone(),
            data: error
                .data
                .iter()
                .map(|(name, value)| (name.to_string(), shown(value)))
                .collect(),
            notes: error.notes.clone(),
        }
    }

    /// One data field, as text.
    fn field(&self, key: &str) -> String {
        self.data
            .iter()
            .find(|(name, _)| name == key)
            .map(|(_, value)| value.clone())
            .unwrap_or_default()
    }

    /// The error as a snapshot writes it.
    fn write(&self, out: &mut String) {
        let _ = writeln!(out, "  {} {}", self.code, self.message);
        for (name, value) in &self.data {
            let _ = writeln!(out, "  {name}: {value}");
        }
        for note in &self.notes {
            let _ = writeln!(out, "  note: {note}");
        }
    }
}

/// One data value as a test reads it.
fn shown(value: &Data) -> String {
    match value {
        Data::Str(text) => text.clone(),
        Data::List(items) => items.iter().map(shown).collect::<Vec<String>>().join(", "),
        Data::Map(entries) => entries
            .iter()
            .map(|(name, value)| format!("{name} = {}", shown(value)))
            .collect::<Vec<String>>()
            .join(", "),
    }
}

/// What one run left: the errors of the source, each goal of the source as
/// it answered in place, by the line its `_` is on, and each hole of the
/// source as the end of its definition filled it, by the same line.
struct Out {
    diagnostics: Vec<Diagnostic>,
    asked: Vec<(u32, Answer)>,
    filled: Vec<(u32, Proof)>,
    /// The lines of the holes decided where they were made.
    in_place: Vec<u32>,
}

impl Out {
    /// The errors as `code message`.
    fn errors(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect()
    }

    /// What the goal on a line answered in place.
    fn at(&self, line: u32) -> &Answer {
        let found: Vec<&Answer> = self
            .asked
            .iter()
            .filter(|(at, _)| *at == line)
            .map(|(_, answer)| answer)
            .collect();
        assert_eq!(found.len(), 1, "line {line}: {:#?}", self.asked);
        found[0]
    }

    /// The proof of the goal on a line, as it was given in place.
    fn proved_at(&self, line: u32) -> &Proof {
        match self.at(line) {
            Answer::Proved(proof) => proof,
            other => panic!("line {line} is not proved: {other:#?}"),
        }
    }

    /// The error of the goal on a line that does not hold.
    fn refuted_at(&self, line: u32) -> &Shown {
        match self.at(line) {
            Answer::Refuted(error) => error,
            other => panic!("line {line} is not refuted: {other:#?}"),
        }
    }

    /// The proof the end of the definition filled the hole on a line with.
    fn filled_at(&self, line: u32) -> &Proof {
        let found: Vec<&Proof> = self
            .filled
            .iter()
            .filter(|(at, _)| *at == line)
            .map(|(_, proof)| proof)
            .collect();
        assert_eq!(found.len(), 1, "line {line}: {:#?}", self.filled);
        found[0]
    }

    /// Every answer given in place, in the order the goals were asked,
    /// which is what a snapshot holds.
    fn answers(&self) -> String {
        let mut out = String::new();
        for (line, answer) in &self.asked {
            match answer {
                Answer::Proved(proof) => {
                    let _ = writeln!(out, "line {line}: proved\n  {}", proof.term);
                    for part in proof.decided.iter().flat_map(|decided| decided.lines()) {
                        let _ = writeln!(out, "  {part}");
                    }
                }
                Answer::Refuted(error) => {
                    let _ = writeln!(out, "line {line}: refuted");
                    error.write(&mut out);
                }
                Answer::Waits {
                    unknown,
                    set_aside,
                    without,
                } => {
                    let _ = writeln!(out, "line {line}: waits for {unknown}");
                    for hypothesis in set_aside {
                        let _ = writeln!(out, "  set aside: {hypothesis}");
                    }
                    if let Some(error) = without {
                        error.write(&mut out);
                    }
                }
            }
        }
        out
    }
}

/// Where the snapshots of this file live.
fn snapshot_path(name: &str) -> PathBuf {
    repo_root()
        .join("compiler/crates/lus_elab/tests/snapshots/elab_in_place")
        .join(name)
}

/// One source elaborated against the real library, with the goal of every
/// hole asked where the hole is made. The first line of the source is line 1.
fn run(text: &str) -> Out {
    run_with(text, true, None)
}

/// The same, with the goals asked in place or at the end only, and with the
/// budget of work one goal of `lang.md` 3.1 may cost, when a test lowers it.
fn run_with(text: &str, in_place: bool, budget: Option<u64>) -> Out {
    lus_testkit::with_big_stack(|| {
        let root = repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/a_goal_asked_in_place.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let file = session
            .modules()
            .iter()
            .find(|module| {
                session
                    .path_of(module.id)
                    .ends_with("a_goal_asked_in_place.lus")
            })
            .map(|module| module.file);
        let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
        // A hole reads as its unknown given the binders of its site as the
        // values of its scope, and as its proof once the unknown is solved.
        // The solution is read at the end of its statement, while the values
        // of its definition stand. A run made again from the start reads it
        // again, and the last reading stands.
        let mut filled: BTreeMap<(u32, usize), Proof> = BTreeMap::new();
        let mut elaboration = top::elaborate_with_each(
            &session,
            |ctx| {
                if in_place {
                    ctx.ask_holes_in_place();
                }
                if let Some(budget) = budget {
                    ctx.set_hole_budget(budget);
                }
            },
            &mut |run, _, whole| {
                if whole {
                    return;
                }
                let ctx = run.ctx_mut();
                let sites: Vec<_> = ctx
                    .hole_sites()
                    .iter()
                    .enumerate()
                    .filter_map(|(at, site)| Some((at, site.origin, site.meta?, site.arity)))
                    .collect();
                for (at, origin, meta, arity) in sites {
                    let loc = ctx.loc(origin);
                    if Some(loc.file) != file {
                        continue;
                    }
                    let line = session.sources.position(loc.file, loc.span.start).line;
                    let store = ctx.cx_mut().store_mut();
                    let args: Vec<TermId> = (0..arity.0)
                        .rev()
                        .map(|ix| store.add(Term::Var(Ix(ix)), origin))
                        .collect();
                    let args = store.add_terms(&args);
                    let term = store.add(Term::MetaIn(meta, args), origin);
                    let Ok(term) = zonk(ctx.cx_mut(), arity, term) else {
                        continue;
                    };
                    filled.insert((line, at), proof_of(ctx, term));
                }
            },
        );
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        diagnostics.retain(|diagnostic| Some(diagnostic.loc.file) == file);
        let ctx = elaboration.ctx_mut();
        let line_of = |ctx: &Ctx, origin| {
            let loc = ctx.loc(origin);
            (Some(loc.file) == file)
                .then(|| session.sources.position(loc.file, loc.span.start).line)
        };
        let mut asked = Vec::new();
        for (origin, answer) in ctx.asked_in_place().to_vec() {
            let Some(line) = line_of(ctx, origin) else {
                continue;
            };
            let answer = match answer {
                Asked::Proved(term) => Answer::Proved(proof_of(ctx, term)),
                Asked::Refuted(error) => Answer::Refuted(Shown::of(&error)),
                Asked::Waits(waits) => match waits.mentioned_by {
                    MentionedBy::Goal => Answer::Waits {
                        unknown: waits.shown,
                        set_aside: Vec::new(),
                        without: None,
                    },
                    MentionedBy::Hypothesis { set_aside, without } => Answer::Waits {
                        unknown: waits.shown,
                        set_aside: set_aside
                            .iter()
                            .map(|aside| format!("{} mentions {}", aside.hypothesis, aside.shown))
                            .collect(),
                        without: Some(Shown::of(&without)),
                    },
                },
            };
            asked.push((line, answer));
        }
        let filled: Vec<(u32, Proof)> = filled
            .into_iter()
            .map(|((line, _), proof)| (line, proof))
            .collect();
        let in_place = ctx
            .decided_in_place()
            .to_vec()
            .into_iter()
            .filter_map(|origin| line_of(ctx, origin))
            .collect();
        Out {
            diagnostics,
            asked,
            filled,
            in_place,
        }
    })
}

/// A proof as a test reads it.
fn proof_of(ctx: &Ctx, term: TermId) -> Proof {
    let cx = ctx.cx();
    let text = |name: Name| ctx.text_of(name);
    let print = |term| {
        print_open_term(
            cx.store(),
            cx.signature(),
            &text,
            &[],
            term,
            PrintOptions::verbose(),
        )
    };
    let head = match cx.store().term(term) {
        Some(Term::App(head, _)) => head,
        _ => term,
    };
    let decided = match cx.store().term(head) {
        Some(Term::Decided(id)) => cx.store().decided(id).map(|data| {
            let hypotheses: Vec<String> = cx
                .store()
                .terms(data.hypotheses)
                .iter()
                .map(|term| print(*term))
                .collect();
            let evidence: Option<&Evidence> =
                data.certificate.and_then(|id| cx.store().evidence(id));
            format!(
                "goal: {}\nhypotheses: {}\ncertificate: {evidence:?}",
                print(data.goal),
                hypotheses.join(", ")
            )
        }),
        _ => None,
    };
    Proof {
        term: print(term),
        decided,
    }
}

// ---- a goal of 3.1 at a point ------------------------------------------------

/// The goal `i < n + 1` asked twice: before the statement that binds the
/// proof of `i < n`, and after it.
const BEFORE_AND_AFTER: &str = "\
public external use_it: function (i: u64) -> u64;
public probe = function (i: u64, n: u64) -> u64 {
    early: i < n + 1 = _;
    .Yes(proof = low) = i < n else {
        .No { 0 }
    };
    late: i < n + 1 = _;
    use_it(i)
};
";

#[test]
fn a_goal_of_arithmetic_is_proved_from_the_hypotheses_bound_before_it() {
    let out = run(BEFORE_AND_AFTER);
    let proof = out.proved_at(7);
    let decided = proof.decided.as_deref().expect("a decided term");
    // The goal is closed over the binders it reads of the scope at line 7,
    // `low` among them, and the certificate rests on `low` alone.
    assert!(
        decided.contains("low: MachineIntegerLess(Unsigned, Bits64, i, n)")
            && decided.contains("hypotheses: #0"),
        "{decided}"
    );
    snapshot(&snapshot_path("before_and_after.txt"), &out.answers());
}

#[test]
fn the_same_goal_one_statement_earlier_is_refuted_with_its_counterexample() {
    let out = run(BEFORE_AND_AFTER);
    let error = out.refuted_at(3);
    assert_eq!(error.code, "LUS3001");
    assert_eq!(error.field("goal"), "i < n + 1");
    assert_eq!(
        error.field("counterexample"),
        "natural(i) = 1, natural(n) = 0"
    );
    // The hole written there fails at the end as it failed in place.
    assert_eq!(
        out.errors(),
        vec![format!("LUS3001 {}", error.message)],
        "{:#?}",
        out.errors()
    );
}

// ---- when a hole of the program is decided ------------------------------------

#[test]
fn a_hole_whose_goal_holds_no_unknown_is_decided_where_it_stands() {
    // With no switch on: the goal of line 4 names `i` and `j`, which are in
    // scope, and nothing else.
    let out = run_with(
        "\
public external use_it: function (i: u64) -> u64;
public probe = function (i: u64, j: u64) -> u64 {
    .Yes = i < j else { .No { i } };
    below: i < j = _;
    use_it(i)
};
",
        false,
        None,
    );
    assert_eq!(out.errors(), Vec::<String>::new());
    assert_eq!(out.in_place, vec![4]);
    let filled = out.filled_at(4).decided.as_deref().expect("a decided term");
    assert!(filled.contains("hypotheses: #"), "{filled}");
}

#[test]
fn a_hole_whose_goal_holds_an_unknown_is_decided_at_the_end() {
    // The second number of the goal of line 6 is an unknown where the hole is
    // made, which the next statement fixes: the hole waits for the end.
    let out = run_with(
        "\
public external use_it: function (i: u64) -> u64;
public probe = function (i: u64) -> u64 {
    fact: NaturalLessOrEqual(
        1,
        _,
    ) = _;
    same: NaturalLessOrEqual(1, 3) = fact;
    use_it(i)
};
",
        false,
        None,
    );
    assert_eq!(out.errors(), Vec::<String>::new());
    assert_eq!(out.in_place, Vec::<u32>::new());
    let filled = out.filled_at(6).decided.as_deref().expect("a decided term");
    assert!(
        filled.contains("goal: NaturalLessOrEqual(1, 3)"),
        "{filled}"
    );
}

// ---- a goal of 3.2 at a point ------------------------------------------------

#[test]
fn a_goal_of_equality_is_proved_from_an_eq_in_scope() {
    let out = run("\
public external use_it: function (xs: List(u64)) -> u64;
public probe = function (
    xs: List(u64),
    ys: List(u64),
    zs: List(u64),
    one: xs == ys,
    two: ys == zs,
) -> u64 {
    same: xs == zs = _;
    use_it(xs = xs)
};
");
    assert_eq!(out.errors(), Vec::<String>::new());
    let proof = out.proved_at(9);
    // The closure leaves a chain over the two hypotheses and no `decided`
    // term (`lang.md` 3.2).
    assert_eq!(proof.term, "trans(List(u64), #4, #3, #2, #1, #0)");
    assert_eq!(proof.decided, None);
    assert_eq!(proof, out.filled_at(9));
}

// ---- a goal that waits -------------------------------------------------------

#[test]
fn a_goal_that_mentions_an_unknown_waits_and_names_it() {
    // The second number of the goal is an unknown where the goal is asked:
    // the next statement fixes it.
    let out = run("\
public external use_it: function (i: u64) -> u64;
public probe = function (i: u64) -> u64 {
    fact: NaturalLessOrEqual(
        1,
        _,
    ) = _;
    same: NaturalLessOrEqual(1, 3) = fact;
    use_it(i)
};
");
    assert_eq!(out.errors(), Vec::<String>::new());
    match out.at(6) {
        Answer::Waits {
            unknown,
            set_aside,
            without: None,
        } => {
            // The number the `_` of line 5 stands for, as an error of the
            // definition would write it.
            assert_eq!(unknown, "?1");
            assert!(set_aside.is_empty(), "{set_aside:?}");
        }
        other => panic!("{other:#?}"),
    }
    // At the end the unknown is `3`, and the hole is decided.
    let filled = out.filled_at(6).decided.as_deref().expect("a decided term");
    assert!(
        filled.contains("goal: NaturalLessOrEqual(1, 3)"),
        "{filled}"
    );
}

#[test]
fn a_hypothesis_that_mentions_an_unknown_is_set_aside_and_reported() {
    // `known` states `i < m` for an `m` nothing has fixed at line 5, and it
    // is the one hypothesis the goal could rest on.
    let out = run("\
public external small: ghost function (i: u64, m: Natural) -> i < m;
public external use_it: function (i: u64) -> u64;
public probe = function (i: u64) -> u64 {
    known = small(i, _);
    wanted: natural(i) <= 12 = _;
    fixes: natural(i) < 12 = known;
    use_it(i)
};
");
    assert_eq!(out.errors(), Vec::<String>::new());
    match out.at(5) {
        Answer::Waits {
            unknown,
            set_aside,
            without: Some(error),
        } => {
            // The `m` that the `_` of line 4 stands for.
            assert_eq!(unknown, "?1");
            assert_eq!(set_aside, &vec!["known mentions ?1".to_string()]);
            assert_eq!(error.code, "LUS3001");
            assert_eq!(error.field("counterexample"), "natural(i) = 13");
            assert_eq!(
                error.notes,
                vec!["the hypothesis `known` was set aside: it mentions the unknown `?1`"]
            );
        }
        other => panic!("{other:#?}"),
    }
    // Line 6 fixes `m`, so at the end the hole rests on `known`, held
    // under the type its binding declares (`lang.md` section 3).
    let filled = out.filled_at(5).decided.as_deref().expect("a decided term");
    assert!(
        filled.contains(
            "hypotheses: { _: NaturalLess(natural(Bits64, #0), 12) = small(#0, 12); _; }"
        ),
        "{filled}"
    );
    snapshot(&snapshot_path("set_aside.txt"), &out.answers());
}

/// `made` is bound by a call that is no term, and its type holds the unknown
/// `T` until line 10 fixes it. The goals at lines 8 and 9 do not mention it
/// (`lang.md` 4.6): each is proved from `same`, with `made` set aside, and
/// the read at line 9 finds the access to `b`.
const UNDER_AN_UNKNOWN_BINDER: &str = "\
(Event, Host) = std.effects;
(Pointer, Access) = std.memory;
public external fresh: function (T: Type, done: List(Event), host: Host(done)) -> (host: Host(append(_, done)), made: Option(T));
public external keep: function (o: Option(u64)) -> u64;
public probe = function (done: List(Event), host: Host(done), at: Pointer(u64), b: Pointer(u64), same: Equal(at, b), v: ghost u64,
                      access: Access(b, .Initialized(v))) -> (host: Host(append(_, done)), got: u64, access) {
    (made) = fresh();
    back: Equal(b, at) = _;
    got = at.dereference;
    kept = keep(o = made);
    (got)
};
";

#[test]
fn a_goal_that_does_not_mention_the_unknown_of_a_binder_is_proved_without_it() {
    let out = run(UNDER_AN_UNKNOWN_BINDER);
    assert_eq!(out.errors(), Vec::<String>::new());
    assert_eq!(out.proved_at(8).term, "sym(Pointer(u64), #16, #15, #14)");
}

#[test]
fn a_read_under_a_binder_whose_type_is_not_known_yet_finds_its_access() {
    let out = run_with(UNDER_AN_UNKNOWN_BINDER, false, None);
    assert_eq!(out.errors(), Vec::<String>::new());
}

// ---- in place and at the end -------------------------------------------------

#[test]
fn a_goal_decided_in_place_and_its_hole_at_the_end_give_the_same_proof() {
    let out = run("\
public external use_it: function (i: u64) -> u64;
public probe = function (i: u64, n: u64) -> u64 {
    .Yes(proof = low) = i < n else {
        .No { 0 }
    };
    late: i < n + 1 = _;
    use_it(i)
};
");
    assert_eq!(out.errors(), Vec::<String>::new());
    let in_place = out.proved_at(6);
    assert!(in_place.decided.is_some(), "{in_place:#?}");
    assert_eq!(in_place, out.filled_at(6));
}

#[test]
fn a_goal_under_a_branch_gives_the_same_proof_in_place_and_at_the_end() {
    // The branch defines `m`, so the goal is closed over the binders it
    // needs alone (`lang.md` 2.6), at both times.
    let out = run("\
public probe = ghost function (m: Natural) -> Natural {
    match m {
        .Zero { 0 }
        .Successor(k) {
            fact: k < m = _;
            k
        }
    }
};
");
    assert_eq!(out.errors(), Vec::<String>::new());
    let in_place = out.proved_at(5);
    assert!(in_place.decided.is_some(), "{in_place:#?}");
    assert_eq!(in_place, out.filled_at(5));
}

// ---- the budget --------------------------------------------------------------

/// A goal over a chain of truncated `truncated_difference`s, each of which is a case split
/// (`lang.md` 3.1).
fn chain_of_subs(length: u32) -> String {
    let mut chain = String::new();
    let mut last = "a".to_string();
    for at in 0..length {
        let _ = writeln!(chain, "    d{at} = sub({last}, b);");
        last = format!("d{at}");
    }
    format!(
        "\
public external use_it: function (i: u64) -> u64;
public probe = function (i: u64, a: Natural, b: Natural) -> u64 {{
{chain}    deep: {last} <= a = _;
    use_it(i)
}};
"
    )
}

/// What a goal that passes its budget gives: LUS9003, a limit of the
/// compiler, and no answer.
const PAST_THE_BUDGET: &str = "LUS9003 the compiler found its own data wrong: \
                               the search did more work than it allows itself";

#[test]
fn a_goal_over_a_chain_of_subs_is_decided_with_the_budget_of_a_run() {
    let text = chain_of_subs(24);
    let out = run(&text);
    assert_eq!(out.errors(), Vec::<String>::new());
    assert!(out.proved_at(27).decided.is_some());
}

#[test]
fn a_goal_that_passes_the_budget_is_a_limit_of_the_compiler_where_it_is_asked() {
    let text = chain_of_subs(24);
    let in_place = run_with(&text, true, Some(1_000));
    assert!(in_place.asked.is_empty(), "{:#?}", in_place.asked);
    assert_eq!(in_place.errors(), vec![PAST_THE_BUDGET.to_string()]);
}

#[test]
fn a_goal_that_passes_the_budget_is_a_limit_of_the_compiler_at_the_end() {
    let text = chain_of_subs(24);
    let at_the_end = run_with(&text, false, Some(1_000));
    assert_eq!(at_the_end.errors(), vec![PAST_THE_BUDGET.to_string()]);
}

/// A goal of `lang.md` 3.2 asks 3.1 whether two of its terms are equal.
/// When that search passes its budget, the terms are not known to differ:
/// the hole is the limit of the compiler, not a goal that fails.
#[test]
fn a_goal_of_terms_whose_equality_passes_the_budget_is_a_limit_of_the_compiler() {
    let text = "\
public external use_it: function (i: u64) -> u64;
public probe = function (i: u64, a: Natural, b: Natural, none: b == 0) -> u64 {
    d = sub(sub(a, b), b);
    same: Option.Some(value = d) == Option.Some(value = a) = _;
    use_it(i)
};
";
    let out = run(text);
    assert_eq!(out.errors(), Vec::<String>::new());
    let low = run_with(text, false, Some(1));
    let expected = "LUS9003 the compiler found its own data wrong: \
                    the search did more work than it allows itself";
    assert_eq!(low.errors(), vec![expected.to_string()]);
}
