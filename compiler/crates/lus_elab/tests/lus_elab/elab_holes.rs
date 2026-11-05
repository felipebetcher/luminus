//! The holes the checker decides (`lang.md` section 3): which goal forms it
//! takes, what it leaves in the core, what it reads out of the scope, and what
//! it says about a goal it cannot decide.
//!
//! Every test runs against the real `std/`, so `Natural`, `natural_sum`, `truncated_difference`,
//! `half`, `natural`, `NaturalLessOrEqual`, `NaturalLess`, `Equal`, `Lexicographic`, `NoSize` and the lemmas `transitivity`,
//! `symmetry` and `congruence` are the ones the library defines.

use std::sync::OnceLock;

use lus_core::check::typing::{Locals, type_of};
use lus_core::eval::{eval, open_telescope};
use lus_core::ids::{DecidedId, Lvl, Name, TermId};
use lus_core::level::LevelGraph;
use lus_core::print::{PrintOptions, print_open_term};
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::{Env, Value};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{ReportedHole, collect, dump, holes, load, top};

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

/// What one run left: the errors, the core of the file, every hole the
/// checker looked at, and the goal of every decided hole the store holds.
struct Out {
    diagnostics: Vec<Diagnostic>,
    dump: String,
    holes: Vec<ReportedHole>,
    decided: Vec<String>,
    rests_on: Vec<usize>,
    stored: Vec<Stored>,
}

/// One decided hole as the store keeps it, written under the binders of its
/// goal: each hypothesis term, and the type the core finds for it.
#[derive(Debug)]
struct Stored {
    hypotheses: Vec<String>,
    types: Vec<Option<String>>,
}

impl Out {
    /// The errors as `code message`, which is what a failing test shows.
    fn shown(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect()
    }

    /// The whole run passed.
    fn is_clean(&self) -> bool {
        self.diagnostics.is_empty()
    }

    /// The goal of each hole, in the order they were found.
    fn goals(&self) -> Vec<String> {
        self.holes.iter().map(|hole| hole.goal.clone()).collect()
    }

    /// The hypotheses of one hole, in the order they were bound.
    fn hypotheses(&self, at: usize) -> Vec<String> {
        match self.holes.get(at) {
            Some(hole) => hole.hypotheses.clone(),
            None => Vec::new(),
        }
    }

    /// True when every hole the run met was decided.
    fn all_decided(&self) -> bool {
        !self.holes.is_empty() && self.holes.iter().all(ReportedHole::is_decided)
    }

    /// The only error of the run.
    fn only(&self) -> &Diagnostic {
        assert_eq!(
            self.diagnostics.len(),
            1,
            "expected one error, found {:?}",
            self.shown()
        );
        &self.diagnostics[0]
    }

    /// One data field of the only error, as text.
    fn field(&self, key: &str) -> String {
        let Some((_, value)) = self.only().data.iter().find(|(name, _)| *name == key) else {
            return String::new();
        };
        shown(value)
    }

    /// Every note of the only error, as text.
    fn notes(&self) -> Vec<String> {
        self.only()
            .notes
            .iter()
            .map(|note| note.message.clone())
            .collect()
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

/// One source of a test, elaborated against the real library, with a
/// report of every hole. The holes the library itself has are left out: a
/// test reads its own.
fn run(text: &str) -> Out {
    run_reporting(text, true)
}

/// The same, with the report of every hole asked or not.
fn run_reporting(text: &str, reports: bool) -> Out {
    let from = library_decided();
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_hole_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
        let mut elaboration = top::elaborate_with(&session, |ctx| {
            if reports {
                ctx.report_holes();
            }
        });
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        let module = session.modules().iter().find(|module| {
            session
                .path_of(module.id)
                .ends_with("one_hole_of_a_test.lus")
        });
        let file = module.map(|module| module.file);
        let dump = match module.map(|module| module.id) {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        let holes: Vec<ReportedHole> = holes::reported(elaboration.ctx_mut())
            .into_iter()
            .filter(|hole| Some(hole.loc.file) == file)
            .collect();
        let (decided, rests_on) = decided_goals(&elaboration, from);
        let stored = stored_hypotheses(&mut elaboration, from);
        Out {
            diagnostics,
            dump,
            holes,
            decided,
            rests_on,
            stored,
        }
    })
}

/// How many decided holes the library leaves in the store. The library is
/// elaborated before the module of a test, so the holes of the test are the
/// ones after these.
fn library_decided() -> u32 {
    static COUNT: OnceLock<u32> = OnceLock::new();
    *COUNT.get_or_init(|| {
        lus_testkit::with_big_stack(|| {
            let root = lus_testkit::repo_root();
            let library = root.join("std").to_string_lossy().to_string();
            let path = format!("{library}/one_hole_of_a_test.lus");
            let files = WithSource {
                path: path.clone(),
                text: String::new(),
            };
            let mut session = load(&files, &[("std".to_string(), library)], &[path]);
            collect(&mut session);
            let elaboration = top::elaborate(&session);
            let cx = elaboration.ctx().cx();
            let mut count = 0;
            while cx.store().decided(DecidedId::new(count)).is_some() {
                count += 1;
            }
            count
        })
    })
}

/// The goal of every decided hole the store holds, as a term is written, and
/// how many hypotheses each one rests on.
///
/// A decided hole carries its goal as a closed type: the `Pi` over the
/// binders it stands under (`lang.md` 3.1). What a test reads here is that
/// `Pi`, so that the type of each binder is seen.
fn decided_goals(run: &top::Elaboration, from: u32) -> (Vec<String>, Vec<usize>) {
    let ctx = run.ctx();
    let cx = ctx.cx();
    let (mut goals, mut rests_on) = (Vec::new(), Vec::new());
    for number in from.. {
        let Some(data) = cx.store().decided(DecidedId::new(number)) else {
            break;
        };
        let text = |name: Name| ctx.text_of(name);
        goals.push(print_open_term(
            cx.store(),
            cx.signature(),
            &text,
            &[],
            data.goal,
            PrintOptions::default(),
        ));
        rests_on.push(cx.store().terms(data.hypotheses).len());
    }
    (goals, rests_on)
}

/// The hypotheses every decided hole of the store rests on, each with the type
/// the core finds for it.
///
/// The goal of a decided hole is a `Pi` over the binders the hole stood under,
/// and its hypotheses stand under those binders (`lang.md` 3.1), so they are
/// read and typed there.
fn stored_hypotheses(run: &mut top::Elaboration, from: u32) -> Vec<Stored> {
    // For each hole: the names of its binders, its hypotheses, their types.
    type Read = (Vec<Name>, Vec<TermId>, Vec<Option<TermId>>);
    let mut found: Vec<Read> = Vec::new();
    {
        let cx = run.ctx_mut().cx_mut();
        let mut levels = LevelGraph::new();
        for number in from.. {
            let Some(data) = cx.store().decided(DecidedId::new(number)) else {
                break;
            };
            let hypotheses = cx.store().terms(data.hypotheses).to_vec();
            let mut locals = Locals::new(cx.region());
            let mut names = Vec::new();
            if let Ok(Value::Pi(closure, _)) = eval(cx, &Env::empty(), data.goal) {
                let count = cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..count).map(|at| Value::var(Lvl(at))).collect();
                for binder in open_telescope(cx, &closure, &fresh, 0).unwrap_or_default() {
                    names.push(binder.name);
                    locals.push_bound(binder.ty);
                }
            }
            let depth = locals.depth();
            let mut types = Vec::new();
            for hypothesis in &hypotheses {
                let ty = type_of(cx, &mut levels, &mut locals, *hypothesis)
                    .ok()
                    .and_then(|ty| quote(cx, depth, &ty, QuoteMode::Folded).ok());
                types.push(ty);
            }
            found.push((names, hypotheses, types));
        }
    }
    let ctx = run.ctx();
    let cx = ctx.cx();
    let text = |name: Name| ctx.text_of(name);
    let print = |names: &[Name], term: TermId| {
        print_open_term(
            cx.store(),
            cx.signature(),
            &text,
            names,
            term,
            PrintOptions::default(),
        )
    };
    found
        .iter()
        .map(|(names, hypotheses, types)| Stored {
            hypotheses: hypotheses.iter().map(|term| print(names, *term)).collect(),
            types: types
                .iter()
                .map(|ty| ty.map(|term| print(names, term)))
                .collect(),
        })
        .collect()
}

/// The body of one definition as the dump writes it.
fn body_of(out: &Out, name: &str) -> String {
    let wanted = format!("{name} = ");
    out.dump
        .lines()
        .find_map(|line| line.strip_prefix(wanted.as_str()))
        .unwrap_or_default()
        .to_string()
}

/// A lemma that takes a proof of `goal`, and a definition that calls it. The
/// lemma is a runtime callee whose binders are all erased, so they are
/// implicit: the two numbers are written by name and the proof is left out,
/// which asks the checker for it (`lang.md` 2.3).
fn with_goal(goal: &str) -> Out {
    run(&format!(
        "\
public external lemma: function (a: Natural, b: Natural, proof: {goal}) -> u64;
public use_it = function (a: Natural, b: Natural) -> u64 {{
    lemma(a = a, b = b)
}};
"
    ))
}

// ---- the goal forms of linear arithmetic (lang.md 3.1) ----------------------

#[test]
fn a_hole_of_le_is_decided_and_leaves_a_hole_in_the_core() {
    // `a <= a + b` holds for every pair of natural numbers.
    let out = with_goal("a <= a + b");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals(), vec!["a <= a + b"]);
    // A decided hole prints as a bare `_` (`lang.md` 3.1).
    let body = body_of(&out, "use_it");
    assert!(body.contains("lemma(a, b, _)"), "{body}");
}

#[test]
fn a_hole_of_lt_is_decided_although_lt_is_a_definition() {
    let out = with_goal("a < .Successor(a + b)");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_of_an_equality_between_two_nat_terms_is_decided_by_arithmetic() {
    // `Equal` over `Natural` is two inequalities and no congruence (`lang.md` 3.1).
    let out = with_goal("a + b == b + a");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_of_a_not_of_an_inequality_is_decided() {
    let out = with_goal("Not(.Successor(a) <= a)");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_of_a_not_of_an_equality_between_two_nat_terms_is_decided() {
    let out = with_goal("a != .Successor(a)");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_that_needs_a_truncated_sub_and_a_half_is_decided() {
    // `truncated_difference` is truncated and `half` is two facts (`lang.md` 3.1).
    let out = with_goal("half(sub(a, b)) <= a");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

// ---- decided equality (lang.md 3.2) -----------------------------------------

/// A lemma over lists, so that the goal is an `Equal` at a type that is not
/// `Natural` and the closure has to decide it.
const LISTS: &str = "\
public external lemma: function (
    xs: List(u64),
    ys: List(u64),
    proof: xs == ys,
) -> u64;
";

#[test]
fn an_equality_at_another_type_is_decided_from_a_hypothesis() {
    let out = run(&format!(
        "{LISTS}
public use_it = function (xs: List(u64), ys: List(u64), known: xs == ys) -> u64 {{
    lemma(xs = xs, ys = ys)
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // The closure emits a proof term and no `Decided`, so the hole is the
    // hypothesis itself (`lang.md` 3.2).
    assert!(body_of(&out, "use_it").contains("known"), "{}", out.dump);
}

#[test]
fn an_equality_at_another_type_is_decided_by_congruence() {
    // `.Prepend` takes its head at a position nothing depends on, so `congruence`
    // closes the goal from an equality between the heads (`lang.md` 3.2).
    let out = run(&format!(
        "{LISTS}
public use_it = function (a: u64, b: u64, xs: List(u64), known: a == b) -> u64 {{
    lemma(xs = .Prepend(a, xs), ys = .Prepend(b, xs))
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let body = body_of(&out, "use_it");
    assert!(body.contains("cong("), "{body}");
}

#[test]
fn a_proof_the_computed_reading_finds_stands_beside_a_value_too_deep() {
    // `big` speaks of `replicate(16384, 0)`, which computes deeper than the
    // checker goes, so the closure leaves it out. The goal holds by
    // computation alone: `append(.Prepend(a, .Nil), xs)` is `.Prepend(a, xs)`. Read
    // as written, the two sides have different heads and nothing joins them,
    // so the hole is decided only because the proof of the computed reading
    // is kept (`lang.md` 3.2).
    let out = run(&format!(
        "{LISTS}
public use_it = function (
    a: u64,
    xs: List(u64),
    other: List(Natural),
    big: other == replicate(16384, 0),
) -> u64 {{
    lemma(xs = append(.Prepend(a, .Nil), xs), ys = .Prepend(a, xs))
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // The two sides are one node of the closure, so the proof is `Reflexivity` and
    // reads no hypothesis. `big` stands in the parameters only.
    let body = body_of(&out, "use_it");
    let call = body.split_once(") { ").map_or("", |(_, call)| call);
    assert!(call.contains("Reflexivity"), "{body}");
    assert!(!call.contains("big"), "{body}");
}

#[test]
fn a_function_that_ends_in_years_is_cut_short() {
    // `twice(64)` calls itself twice at each step: it is 64 calls deep and
    // `2^64` calls long. The calls are counted, so the check ends, with the
    // limit of the compiler (`lang.md` section 8, LUS9002).
    let out = run("
public twice = function (w: Natural) -> Natural {
    match w {
        .Zero { 1 }
        .Successor(w1) { self(w1) + self(w1) }
    }
};

public small = function (x: Natural, below: x < twice(64)) -> x < .Successor(twice(64)) { _ };
");
    let codes: Vec<String> = out
        .diagnostics
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    assert_eq!(codes, vec!["LUS9002".to_string()], "{:#?}", out.shown());
}

#[test]
fn a_goal_the_computed_reading_cannot_decide_is_read_again_folded() {
    // Here the goal itself holds `replicate(16384, 0)`, so the computed
    // reading leaves a side out and proves nothing. Read as written, `big`
    // joins `other` with that call, and `.Prepend(1, _)` of both is congruence:
    // the folded reading decides it, with `big` in the proof.
    let out = run("\
public deep = function (other: List(Natural) = _, big: other == replicate(16384, 0))
    -> Equal(.Prepend(1, other), .Prepend(1, replicate(16384, 0)), T = List(Natural)) {
    _
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let body = body_of(&out, "deep");
    assert!(body.contains("big"), "{body}");
}

// ---- no size (lang.md 3.3) ---------------------------------------------------

#[test]
fn a_hole_of_no_size_of_a_declared_type_is_decided() {
    let out = run("\
public external Heap: tracked Type;

public flat: NoSize(Heap) = _;
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // The library decides holes of its own; this file adds one goal to them.
    let mut expected = run("").goals();
    expected.push("NoSize(Heap)".to_string());
    assert_eq!(out.goals(), expected);
}

#[test]
fn a_hole_of_no_size_of_a_record_of_erased_fields_is_decided() {
    let out = run("\
public Witness = type (n: Natural) {
    public Witness(small: 0 <= n, same: n == n),
};

public flat: NoSize(Witness(3)) = _;
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_of_a_function_type_to_no_size_is_decided_under_its_parameter() {
    // One proof for every `shares`, decided under the parameter, which stays
    // in the goal a reader sees (`lang.md` section 3).
    let out = run("\
public Witness = type (n: Natural) {
    public Witness(same: n == n),
};

public flat: function (shares: Natural) -> NoSize(Witness(shares)) = _;
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // A `_` checked against a function type is that function, so the goal
    // stands under the parameter and speaks of it.
    assert_eq!(out.goals(), vec!["NoSize(Witness(shares))"]);
}

// ---- Lexicographic, decided as its two cases (lang.md 2.8) -----------------------------

/// A lemma that takes a `Lexicographic` over two `Natural` measures, both ordered by `NaturalLess`
/// through a definition of its own.
const LEX: &str = "\
public less = function (m: Natural, n: Natural) -> Type { m < n };
";

#[test]
fn a_hole_of_lex_is_decided_when_the_first_measure_goes_down() {
    let out = run(&format!(
        "{LEX}
public external lemma: function (
    a: Natural,
    b: Natural,
    proof: Lexicographic(less, less, (first = a, second = b), (first = .Successor(a), second = .Successor(b))),
) -> u64;

public use_it = function (a: Natural, b: Natural) -> u64 {{
    lemma(a = a, b = b)
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_of_lex_is_decided_when_the_first_stays_and_the_second_goes_down() {
    let out = run(&format!(
        "{LEX}
public external lemma: function (
    a: Natural,
    b: Natural,
    proof: Lexicographic(less, less, (first = a, second = b), (first = a, second = .Successor(b))),
) -> u64;

public use_it = function (a: Natural, b: Natural) -> u64 {{
    lemma(a = a, b = b)
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_of_lex_that_neither_case_holds_shows_both_counterexamples() {
    let out = run(&format!(
        "{LEX}
public external lemma: function (
    a: Natural,
    b: Natural,
    proof: Lexicographic(less, less, (first = .Successor(a), second = .Successor(b)), (first = a, second = b)),
) -> u64;

public use_it = function (a: Natural, b: Natural) -> u64 {{
    lemma(a = a, b = b)
}};
"
    ));
    assert_eq!(out.shown().len(), 1, "{:#?}", out.shown());
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert!(
        out.only().message.contains("Lexicographic"),
        "{}",
        out.only().message
    );
    assert_eq!(out.notes().len(), 2, "{:?}", out.notes());
}

// ---- what a hole reads out of the scope (lang.md 3.1) ------------------------

/// A lemma that wants `a <= b`.
const LE: &str =
    "public external lemma: function (a: Natural, b: Natural, proof: a <= b) -> u64;\n";

#[test]
fn an_erased_local_of_a_goal_form_is_a_hypothesis() {
    let out = run(&format!(
        "{LE}
public use_it = function (a: Natural, b: Natural, known: a <= b, other: Natural) -> u64 {{
    lemma(a = a, b = b)
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // Only what is of a goal form is read; `other: Natural` says nothing.
    assert_eq!(out.hypotheses(0), vec!["known: a <= b".to_string()]);
}

#[test]
fn an_erased_field_of_a_record_in_scope_is_a_hypothesis_by_path() {
    let out = run("\
public Bounded = type (limit: Natural) {
    public Bounded(value: u64, value_ok: value <= limit),
};

public external lemma: function (n: u64, limit: Natural, small: natural(n) < .Successor(limit)) -> u64;

public use_it = function (limit: Natural, box: Bounded(limit)) -> u64 {
    lemma(n = box.value, limit = limit)
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(
        out.hypotheses(0),
        vec!["box.value_ok: box.value <= limit".to_string()]
    );
}

#[test]
fn a_field_of_a_field_of_a_record_in_scope_is_a_hypothesis_by_path() {
    // Fields of fields are read too, and the path a reader sees is the whole
    // path (`lang.md` 2.10).
    let out = run("\
public Inner = type (limit: Natural) {
    public Inner(value: u64, value_ok: value <= limit),
};

public Outer = type (limit: Natural) {
    public Outer(box: Inner(limit)),
};

public external lemma: function (n: u64, limit: Natural, small: natural(n) < .Successor(limit)) -> u64;

public use_it = function (limit: Natural, wrap: Outer(limit)) -> u64 {
    lemma(n = wrap.box.value, limit = limit)
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(
        out.hypotheses(0),
        vec!["wrap.box.value_ok: wrap.box.value <= limit".to_string()]
    );
}

#[test]
fn the_equation_an_operator_leaves_behind_is_a_hypothesis_named_by_the_operator() {
    // `a + b` is a binding whose second field, `same`, says what the sum is
    // (`lang.md` 2.12), which every later hole reads. The program has no name
    // for it, so it is listed by the operator (`lang.md` 3.1).
    let out = run("\
public above = function (a: u64, b: u64, fits: a + b < pow2(64)) -> u64 {
    sum = a + b;
    grown: natural(a) <= natural(sum) = _;
    sum
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let last = out.hypotheses(out.holes.len().saturating_sub(1));
    assert!(
        last.iter()
            .any(|text| text == "the `same` of `a + b` at line 2: Is(Add, sum, a, b)"),
        "{last:?}"
    );
}

/// A runtime decision that brings a proof into scope, and a lemma that wants
/// one (`lang.md` section 3).
const A_DECISION: &str = "\
public external decide_le: function (a: Natural, b: Natural) -> Decision(a <= b);
public external lemma: function (a: Natural, b: Natural, proof: a <= b) -> u64;
";

#[test]
fn a_fact_a_pattern_leaves_out_is_a_hypothesis_with_no_name() {
    // The `.Yes` branch of a decision brings an erased proof into scope. Bound
    // by name it is listed by that name; left out it is still in scope, and
    // it is listed by the pattern that left it out (`lang.md` 2.6 and 3.1).
    let named = run(&format!(
        "{A_DECISION}
public probe = function (a: Natural, b: Natural) -> u64 {{
    .Yes(proof = small) = decide_le(a = a, b = b) else {{ .No {{ 0 }} }};
    lemma(a = a, b = b)
}};
"
    ));
    assert!(named.is_clean(), "{:#?}", named.shown());
    assert!(named.all_decided(), "{:?}", named.goals());
    assert_eq!(
        named.hypotheses(0),
        vec![
            "small: a <= b".to_string(),
            "the hypothesis of the branch `.Yes(proof = small)` at line 5: decide_le(a = a, b = b) == Yes"
                .to_string(),
        ]
    );

    let nameless = run(&format!(
        "{A_DECISION}
public probe = function (a: Natural, b: Natural) -> u64 {{
    .Yes = decide_le(a = a, b = b) else {{ .No {{ 0 }} }};
    lemma(a = a, b = b)
}};
"
    ));
    assert!(nameless.is_clean(), "{:#?}", nameless.shown());
    assert!(nameless.all_decided(), "{:?}", nameless.goals());
    assert_eq!(
        nameless.hypotheses(0),
        vec![
            "the `proof` that `.Yes` leaves out at line 5: a <= b".to_string(),
            "the hypothesis of the branch `.Yes` at line 5: decide_le(a = a, b = b) == Yes"
                .to_string(),
        ]
    );
}

#[test]
fn a_fact_matched_with_an_underscore_is_a_hypothesis_with_no_name() {
    // A `_` binds no name, and the fact it matched stays in scope all the
    // same (`lang.md` 3.1). The pair is erased, so its fields are positional
    // and `_` discards one (`lang.md` 2.6).
    let out = run(&format!(
        "{LE}
public external both: function (a: Natural, b: Natural) -> (low: a <= b, high: b <= a);
public use_it = function (a: Natural, b: Natural) -> u64 {{
    (_, high) = both(a = a, b = b);
    lemma(a = a, b = b)
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(
        out.hypotheses(0),
        vec![
            "the `low` bound by `_` at line 5: a <= b".to_string(),
            "high: b <= a".to_string(),
            "the hypothesis of the branch `(_, high)` at line 5: \
             both(a = a, b = b) == (the `low` bound by `_` at line 5, high)"
                .to_string(),
        ]
    );
}

#[test]
fn a_fact_under_a_nested_underscore_is_a_hypothesis_with_no_name() {
    // `_` inside a nested pattern keeps its fact as well (`lang.md` 3.1).
    let out = run(&format!(
        "{LE}
public Boxed = type (a: Natural, b: Natural) {{
    public Boxed(value: u64, both: (low: a <= b, high: b <= a)),
}};

public use_it = function (a: Natural, b: Natural, box: Boxed(a, b)) -> u64 {{
    .Boxed(value, both = (_, _)) = box;
    lemma(a = a, b = b)
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let found = out.hypotheses(0);
    assert!(
        found
            .iter()
            .any(|text| text == "the `low` bound by `_` at line 8: a <= b"),
        "{found:?}"
    );
}

/// A lemma that states a fact and runs nothing.
const A_FACT: &str = "public external grows: function (a: Natural) -> a <= a + 1;\n";

#[test]
fn the_fact_a_statement_leaves_is_a_hypothesis_with_no_name() {
    // `grows(a = a);` is the instance of the lemma in scope, with no name
    // (`lang.md` 2.7), and it is listed by the statement.
    let out = run(&format!(
        "{A_FACT}{LE}
public use_it = function (a: Natural) -> u64 {{
    grows(a = a);
    lemma(a = a, b = a + 1)
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(
        out.hypotheses(0),
        vec!["the fact `grows(a = a)` at line 5: a <= a + 1".to_string()]
    );
}

#[test]
fn a_fact_bound_to_an_underscore_is_a_hypothesis_with_no_name() {
    // `_ = grows(a = a);` is the statement `grows(a = a);` (`lang.md` 2.7).
    let out = run(&format!(
        "{A_FACT}{LE}
public use_it = function (a: Natural) -> u64 {{
    _ = grows(a = a);
    lemma(a = a, b = a + 1)
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(
        out.hypotheses(0),
        vec!["the fact `grows(a = a)` at line 5: a <= a + 1".to_string()]
    );
}

#[test]
fn a_hole_that_fails_lists_a_fact_with_no_name_by_its_origin() {
    // LUS3001 lists what it read by name, and a fact with no name by where it
    // comes from (`lang.md` 3.1).
    let out = run(&format!(
        "{A_DECISION}
public probe = function (a: Natural, b: Natural) -> u64 {{
    .Yes = decide_le(a = a, b = b) else {{ .No {{ 0 }} }};
    lemma(a = b, b = a)
}};
"
    ));
    assert_eq!(out.only().code.to_string(), "LUS3001", "{:#?}", out.shown());
    assert_eq!(
        out.field("hypotheses"),
        "the `proof` that `.Yes` leaves out at line 5"
    );
}

/// With no report asked, a hole that is decided is not written out, and
/// one that is not is written out as a report writes it: the same goal,
/// hypotheses and error.
#[test]
fn a_hole_is_written_out_without_a_report_only_when_it_is_not_decided() {
    let source = format!(
        "{A_DECISION}
public good = function (a: Natural, b: Natural) -> u64 {{
    .Yes = decide_le(a = a, b = b) else {{ .No {{ 0 }} }};
    lemma(a = a, b = b)
}};

public probe = function (a: Natural, b: Natural) -> u64 {{
    .Yes = decide_le(a = a, b = b) else {{ .No {{ 0 }} }};
    lemma(a = b, b = a)
}};
"
    );
    let reported = run_reporting(&source, true);
    let quiet = run_reporting(&source, false);
    assert_eq!(reported.holes.len(), 2, "{:#?}", reported.holes);
    assert_eq!(quiet.holes.len(), 2, "{:#?}", quiet.holes);
    assert_eq!(reported.diagnostics, quiet.diagnostics);
    let (Some(decided), Some(failed)) = (quiet.holes.first(), quiet.holes.get(1)) else {
        panic!("two holes");
    };
    assert!(decided.failed.is_none(), "{decided:#?}");
    assert_eq!(decided.goal, "");
    assert!(decided.hypotheses.is_empty(), "{decided:#?}");
    assert!(failed.failed.is_some(), "{failed:#?}");
    let Some(written) = reported.holes.get(1) else {
        panic!("two holes");
    };
    assert_eq!(failed.goal, written.goal);
    assert_eq!(failed.hypotheses, written.hypotheses);
    assert_eq!(failed.failed, written.failed);
    assert_ne!(
        reported.holes.first().map(|hole| hole.goal.as_str()),
        Some("")
    );
}

#[test]
fn an_equality_hole_that_fails_lists_a_fact_with_no_name_by_its_origin() {
    // LUS3002 lists the facts in scope the same way (`lang.md` 3.1).
    let out = run(&format!(
        "{A_FACT}
public same = function (a: Natural, items: List(u64) = _) -> append(items, .Nil) == items {{
    grows(a = a);
    _
}};
"
    ));
    assert_eq!(out.only().code.to_string(), "LUS3002", "{:#?}", out.shown());
    assert_eq!(out.field("hypotheses"), "the fact `grows(a = a)` at line 4");
}

#[test]
fn a_goal_is_read_under_what_a_match_branch_refines() {
    // The branch says `items` is `.Prepend(head, tail)`, so `length(items)` is
    // `.Successor(length(tail))` there (`lang.md` 2.6).
    let out = run("\
public trim = function (items: List(u64)) -> Natural {
    got: (size: Natural, ok: size <= length(items)) = match items {
        .Nil { (_, size = 0) }
        .Prepend(head, tail) { (_, size = length(tail)) }
    };
    got.size
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals().len(), 2, "{:?}", out.goals());
}

#[test]
fn the_second_hole_of_a_definition_reads_its_own_scope() {
    // The first hole fails, and what the second reads is the scope it stands
    // in and nothing of that failure.
    let out = run(&format!(
        "{LE}
public use_it = function (a: Natural, b: Natural, known: b <= a) -> u64 {{
    first = lemma(a = a, b = b);
    second: b <= b + a = _;
    first
}};
"
    ));
    assert_eq!(out.holes.len(), 2, "{:?}", out.goals());
    // The holes are found by their goals: the order they are listed in is
    // not the order they stand in.
    let at = |goal: &str| {
        out.goals()
            .iter()
            .position(|found| found == goal)
            .unwrap_or_else(|| panic!("no hole of `{goal}` in {:?}", out.goals()))
    };
    let (failed, second) = (at("a <= b"), at("b <= b + a"));
    assert!(!out.holes[failed].is_decided(), "{:?}", out.goals());
    assert!(out.holes[second].is_decided(), "{:?}", out.goals());
    assert_eq!(out.hypotheses(second), vec!["known: b <= a".to_string()]);
    // One error for the definition, and it is the hole that failed.
    assert_eq!(out.only().code.to_string(), "LUS3001");
}

// ---- what a hole that fails says --------------------------------------------

#[test]
fn an_arithmetic_hole_that_fails_shows_a_counterexample() {
    let out = with_goal("b <= a");
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert_eq!(out.field("goal"), "b <= a");
    assert_eq!(out.field("counterexample"), "b = 1, a = 0");
}

#[test]
fn a_goal_outside_the_fragment_is_a_counterexample_over_an_opaque_atom() {
    // `length` is no interpreted head, so `length(xs)` and
    // `length(append(xs, ys))` are two atoms with no tie between them and the
    // goal has an assignment that breaks it (`lang.md` 3.1, "Atoms are
    // opaque"). The missing fact is a lemma.
    let out = run("\
public external lemma: function (
    xs: List(u64),
    ys: List(u64),
    proof: length(xs) <= length(append(xs, ys)),
) -> u64;
public use_it = function (xs: List(u64), ys: List(u64)) -> u64 {
    lemma(xs = xs, ys = ys)
};
");
    assert_eq!(out.only().code.to_string(), "LUS3001");
    let text = out.field("counterexample");
    assert!(text.contains("length("), "{text}");
}

#[test]
fn an_equality_hole_that_fails_shows_the_two_forms_and_the_difference() {
    // No rule about `List` is built in, so `append(items, .Nil)` and `items`
    // differ at their heads (`lang.md` 3.2).
    let out = run("\
public same = function (items: List(u64) = _) -> append(items, .Nil) == items {
    _
};
");
    assert_eq!(out.only().code.to_string(), "LUS3002");
    assert_eq!(out.field("left"), "append(items, [])");
    assert_eq!(out.field("right"), "items");
    let text = out.field("difference");
    assert!(text.contains("at = "), "{text}");
}

#[test]
fn an_equality_hole_at_a_dependent_position_says_so_and_gives_the_lemma() {
    // The type of `in_bounds` mentions `index`, so congruence is not taken
    // there and a lemma covers it (`lang.md` 3.2).
    let out = run("\
public read_twice = function (
    items: List(u64),
    i: Natural = _,
    j: Natural = _,
    same: i == j,
    fi: i < length(items),
    fj: j < length(items),
) -> nth(items, i, fi) == nth(items, j, fj) {
    _
};
");
    assert_eq!(out.only().code.to_string(), "LUS3002");
    assert!(
        out.notes()
            .iter()
            .any(|note| note.contains("something depends on")),
        "{:?}",
        out.notes()
    );
    assert_eq!(out.field("lemma"), "nth(items, i, fi) == nth(items, j, fj)");
}

#[test]
fn no_size_that_fails_names_the_field_that_has_a_size() {
    let out = run("\
public Heavy = type {
    public Heavy(weight: u64),
};

public flat: NoSize(Heavy) = _;
");
    assert_eq!(out.only().code.to_string(), "LUS3003");
    assert!(
        out.field("reason").contains("weight"),
        "{}",
        out.field("reason")
    );
}

#[test]
fn no_size_that_fails_names_the_two_constructors_whose_results_unify() {
    let out = run("public flat: NoSize(Decision(Unit)) = _;\n");
    assert_eq!(out.only().code.to_string(), "LUS3003");
    let reason = out.field("reason");
    assert!(reason.contains("Yes"), "{reason}");
    assert!(reason.contains("No"), "{reason}");
}

// ---- what a decided hole stores (lang.md 3.1) -------------------------------

/// A lemma over lists reached through a function of a `Natural`, so that the
/// closure has to take a congruence step whose argument is a `Natural` and 3.1
/// has to decide it.
const THROUGH_A_FUNCTION: &str = "\
external f: function (n: Natural) -> List(u64);
external lemma: function (xs: List(u64), ys: List(u64), same: xs == ys) -> u64;
";

#[test]
fn the_goal_of_an_arithmetic_leaf_names_the_type_of_every_binder() {
    // The arithmetic leaf of a congruence step is a decided hole of its own
    // (`lang.md` 3.2), and its goal is the `Pi` over the binders of the
    // definition. Each binder carries the type it really has: the `Decided`
    // is applied to those very variables, so a `Pi` that said anything else
    // would not be the type of that application.
    let out = run(&format!(
        "{THROUGH_A_FUNCTION}
public use_it = function (m: Natural, n: Natural, one: m <= n, two: n <= m) -> u64 {{
    lemma(xs = f(m), ys = f(n))
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert!(body_of(&out, "use_it").contains("cong("), "{}", out.dump);
    assert_eq!(
        out.decided,
        vec![
            "function (m: Natural, n: Natural, one: NaturalLessOrEqual(m, n), two: NaturalLessOrEqual(n, m)) -> Equal(m, n)"
        ]
    );
}

#[test]
fn a_no_size_decided_from_a_hypothesis_stores_that_hypothesis() {
    // Conversion knows no class of a type variable, so the hypothesis in
    // scope is what decides the goal (`lang.md` 3.3): it is the proof, and
    // the decision stores no hypothesis beside it.
    let out = run("\
public use_it = function (T: Type = _, known: NoSize(T)) -> Natural {
    flat: NoSize(T) = _;
    0
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals(), vec!["NoSize(T)"]);
    assert_eq!(out.rests_on, vec![0], "{:?}", out.decided);
}

// ---- what a hypothesis says about numbers (lang.md 3.1) ---------------------

#[test]
fn a_refutation_of_an_equality_of_two_u64_says_their_numbers_differ() {
    // The `.No` branch of `==` gives `Not(Equal(a, b))` over `u64`, which a hole
    // reads as "`natural(a)` and `natural(b)` differ" (`lang.md` 3.1). `equal_naturals_give_equal_unsigned` of
    // `machine.lus` is the assumption behind that reading.
    let out = run("\
keep = function (a: u64, b: u64, d: natural(a) != natural(b)) -> u64 { a };
public probe = function (a: u64, b: u64, differ: a != b) -> u64 {
    keep(a, b)
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_loop_ends_because_two_numbers_differ() {
    // Without that reading this loop has nothing to show that it ends: the
    // decrease of `n - 1` holds only because `differ` says `natural(n)` is not
    // zero. The checker finds the measure `natural(n)` (`lang.md` 2.14).
    let out = run("\
public to_zero = function (n: u64) -> u64 {
    loop (n) {
        .No(refutation = differ) = n == 0 else {
            .Yes { n }
        };
        self(n = n - 1)
    }
};
");
    assert!(out.all_decided(), "{:#?}", out.goals());
}

#[test]
fn an_argument_that_is_a_call_is_put_to_arithmetic() {
    // Two `Natural` arguments in the same position count as equal when 3.1
    // decides their `Equal` (`lang.md` 3.2), and an argument that is itself a
    // call is one of them: `natural(x)` and `natural(y)` are a call each, and the two
    // bounds in scope say they are one number.
    let out = run(&format!(
        "{THROUGH_A_FUNCTION}
public use_it = function (
    x: u64,
    y: u64,
    one: natural(x) <= natural(y),
    two: natural(y) <= natural(x),
) -> u64 {{
    lemma(xs = f(x), ys = f(y))
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert!(body_of(&out, "use_it").contains("cong("), "{}", out.dump);
}

// ---- what a limit leaves out (lang.md 3.1) ----------------------------------

#[test]
fn a_hole_reads_every_hypothesis_of_its_scope() {
    // Every hypothesis in scope is read, however many there are
    // (`lang.md` 3.1): the one that decides the goal comes after three
    // hundred that say nothing of it.
    let mut binders = String::new();
    for at in 0..300 {
        binders.push_str(&format!(", h{at}: a <= a"));
    }
    let out = run(&format!(
        "{LE}
public use_it = function (a: Natural, b: Natural{binders}, known: a <= b) -> u64 {{
    lemma(a = a, b = b)
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_with_every_hypothesis_read_has_no_note() {
    // A counterexample over a large scope satisfies every hypothesis of it,
    // so the error has nothing to say of a limit.
    let mut binders = String::new();
    for at in 0..300 {
        binders.push_str(&format!(", h{at}: a <= a"));
    }
    let out = run(&format!(
        "{LE}
public use_it = function (a: Natural, b: Natural{binders}) -> u64 {{
    lemma(a = b, b = a)
}};
"
    ));
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert!(out.notes().is_empty(), "{:?}", out.notes());
}

#[test]
fn a_hole_that_did_not_look_deep_enough_into_a_record_is_not_decided() {
    // A path is read three fields deep (`lang.md` 3.1), so a proof under a
    // fourth field is no hypothesis. The limit may have cut what decides
    // the goal, so the hole is LUS9002 with no counterexample, and the note
    // says which fields were left out.
    let out = run(&format!(
        "{LE}
public Four = type (limit: Natural) {{ public Four(fits: 0 <= limit) }};
public Three = type (limit: Natural) {{ public Three(down: Four(limit)) }};
public Two = type (limit: Natural) {{ public Two(down: Three(limit)) }};
public One = type (limit: Natural) {{ public One(down: Two(limit)) }};

public use_it = function (limit: Natural, box: One(limit)) -> u64 {{
    lemma(a = .Successor(limit), b = limit)
}};
"
    ));
    assert_eq!(out.only().code.to_string(), "LUS9002");
    assert!(
        !out.only()
            .data
            .iter()
            .any(|(name, _)| *name == "counterexample"),
        "{:?}",
        out.only().data
    );
    assert!(
        out.notes().iter().any(|note| note.contains("fields deep")),
        "{:?}",
        out.notes()
    );
}

// ---- the library ------------------------------------------------------------

#[test]
fn every_hole_of_the_binary_search_loop_is_decided() {
    let root = lus_testkit::repo_root();
    let text = std::fs::read_to_string(root.join("examples/binary_search.lus"))
        .unwrap_or_else(|error| panic!("cannot read binary_search.lus: {error}"));
    // The bytes of the loop: from its binding to the result of the search.
    let start = text.find("place: Found(items, key) = loop").unwrap_or(0);
    let end = text.find("(found = place)").unwrap_or(text.len());
    let out = lus_testkit::with_big_stack(move || {
        let library = root.join("std").to_string_lossy().to_string();
        let examples = root.join("examples").to_string_lossy().to_string();
        let file = root
            .join("examples/binary_search.lus")
            .to_string_lossy()
            .to_string();
        let mut session = load(
            &DiskFiles,
            &[
                ("std".to_string(), library),
                ("examples".to_string(), examples),
            ],
            &[file],
        );
        collect(&mut session);
        let wanted = session
            .modules()
            .iter()
            .find(|module| session.path_of(module.id).ends_with("binary_search.lus"))
            .map(|module| module.file);
        let mut elaboration = top::elaborate_with(&session, |ctx| ctx.report_holes());
        let holes = holes::reported(elaboration.ctx_mut());
        holes
            .into_iter()
            .filter(|hole| Some(hole.loc.file) == wanted)
            .filter(|hole| {
                let at = hole.loc.span.start as usize;
                (start..end).contains(&at)
            })
            .collect::<Vec<ReportedHole>>()
    });
    let open: Vec<&String> = out
        .iter()
        .filter(|hole| !hole.is_decided())
        .map(|hole| &hole.goal)
        .collect();
    assert!(open.is_empty(), "these holes are not decided: {open:?}");
    // The loop owes twelve: the bound of the vector at the entry; what the
    // `-`, the `/` and the `+` of the midpoint owe; the length of the
    // content `contents(items)` given for the array of `length(items)`
    // cells, which the printer writes `items` (`lang.md` 2.10); the index
    // and that its cell is filled; on the left the bound of the new `upper`
    // and the decrease of the call; on the right what `mid + 1` owes, the
    // bound and the decrease (`lang.md` 2.14 and 3.1).
    let goals: Vec<&String> = out.iter().map(|hole| &hole.goal).collect();
    assert_eq!(out.len(), 12, "{goals:?}");
}

// ---- what a decided hole stores ---------------------------------------------

#[test]
fn a_hypothesis_bound_to_a_decided_hole_is_stored_with_that_hole_solved() {
    // `fits` is bound to a hole, and the second hole reads it. What a hole
    // stores is a term of the core, which is fully explicit, so no unknown
    // is left in it. The second hole holds the one hypothesis its
    // certificate names (`lang.md` section 3).
    let out = run("\
public external lemma: function (a: Natural, b: Natural, proof: a < b) -> u64;
public use_it = function (a: Natural, b: Natural, known: a < b) -> u64 {
    fits: a <= b = _;
    lemma(a = a, b = b)
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.hypotheses(1), vec!["known: a < b", "fits: a <= b"]);
    let with_meta: Vec<&Stored> = out
        .stored
        .iter()
        .filter(|stored| stored.hypotheses.iter().any(|term| term.contains('?')))
        .collect();
    assert!(with_meta.is_empty(), "{with_meta:#?}");
    let last = out.stored.last().map(|stored| stored.hypotheses.clone());
    assert_eq!(last, Some(vec!["known".to_string()]));
}

#[test]
fn the_proof_that_two_numbers_differ_has_the_type_it_states() {
    // `differ: Not(Equal(n, 0))` over `u64` is read as "natural(n) is not natural(0)",
    // and the fact carries a proof of that through `equal_naturals_give_equal_unsigned` (`lang.md` 3.1).
    // The parameter of that proof stands where the goal's binders do, and its
    // type is an equation at `Natural`.
    let out = run("\
public use_it = function (n: u64, differ: n != 0) -> Natural {
    small: 1 <= natural(n) = _;
    .Zero
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let found: Vec<(String, Option<String>)> = out
        .stored
        .iter()
        .flat_map(|stored| {
            stored
                .hypotheses
                .iter()
                .cloned()
                .zip(stored.types.iter().cloned())
        })
        .filter(|(term, _)| term.contains("equal_naturals_give_equal_unsigned"))
        .collect();
    assert_eq!(
        found,
        vec![(
            "function (_: ghost Equal(natural(n), 0)) { differ(equal_naturals_give_equal_unsigned(_)); }".to_string(),
            Some("function (_: ghost Equal(natural(n), 0)) -> Empty".to_string()),
        )]
    );
}

#[test]
fn a_lex_hole_is_its_constructor_and_each_field_stores_what_it_reads() {
    // A decided `Lexicographic` is `.LexicographicSecond` of a decided hole for each field
    // (`lang.md` 2.8 and 3.1): the equation reads `same`, the order `less`.
    let out = run("\
public use_it = function (a: Natural = _, b: Natural, c: Natural = _, d: Natural, same: a == c, less: b < d) -> Natural {
    goes_down: Lexicographic(NaturalLess, NaturalLess, (first = a, second = b), (first = c, second = d)) = _;
    a
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let stored: Vec<Vec<String>> = out
        .stored
        .iter()
        .map(|stored| stored.hypotheses.clone())
        .collect();
    assert_eq!(
        stored,
        vec![vec!["same".to_string()], vec!["less".to_string()]]
    );
}

#[test]
fn the_fields_of_a_lex_hole_read_different_facts() {
    // The field that says the first measure stays needs `natural(x)` and `natural(y)`
    // to be one, which the closure finds from `same` (`lang.md` 3.2); the
    // field that says the second goes down needs `less` alone.
    let out = run("\
public use_it = function (x: u64 = _, y: u64 = _, a: Natural, b: Natural, same: x == y, less: a < b) -> Natural {
    goes_down: Lexicographic(NaturalLess, NaturalLess, (first = y, second = a), (first = x, second = b)) = _;
    a
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let [equation, order] = out.stored.as_slice() else {
        panic!("not two decided holes: {:#?}", out.stored);
    };
    assert!(
        matches!(equation.hypotheses.as_slice(), [one] if one.contains("same")),
        "{equation:#?}"
    );
    assert_eq!(order.hypotheses, vec!["less".to_string()]);
}

#[test]
fn no_size_over_an_open_index_equation_shows_the_equation_and_fails() {
    // `f(a)` against `.Successor(c)` stays open, since `f` is an extern, so the
    // two constructors may unify and `U(x, y)`, which is in the program, has
    // a tag (`lang.md` 3.3). The equation speaks of the fields of both
    // constructors, and is shown with their names.
    let out = run("\
external f: function (n: Natural) -> Natural;
U = free type (i: Natural, j: Natural) {
    D1(a: Natural): Self(f(a), .Zero),
    D2(c: Natural): Self(.Successor(c), 1),
};
claim = function (x: Natural = _, y: Natural = _) -> NoSize(U(x, y)) {
    _
};
");
    assert_eq!(out.only().code.to_string(), "LUS3003", "{:#?}", out.shown());
    assert_eq!(
        out.notes(),
        vec![
            "the equation `f(a)` = `Successor(c)` was left open, which counts as \"may unify\" \
             (`lang.md` 3.3)"
        ]
    );
}

// ---- the hypotheses of a branch (lang.md 2.6) --------------------------------

#[test]
fn a_later_index_whose_sides_have_two_types_is_no_hypothesis() {
    // `natural_sum(a, b)` against `.Successor(m)` is stuck, and `t: Tag(natural_sum(a, b))`
    // against `.T(m): Tag(.Successor(m))` equates two values of two types: it is
    // dropped, and the branch has the first equation alone (`lang.md` 2.6).
    let out = run("\
public Tag = type (n: Natural) {
    T(k: Natural = _): Self(.Successor(k)),
};
public Pair = type (n: Natural = _, t: Tag(n)) {
    Mk(m: Natural = _): Self(.T(k = m), n = .Successor(m)),
};
public f = function (a: Natural, b: Natural, t: Tag(a + b) = _, x: Pair(t, n = a + b)) -> Natural {
    match x {
        .Mk(m = m) {
            fact: m < a + b = _;
            m
        }
    }
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(
        out.hypotheses(0),
        vec![
            "the hypothesis of the branch `.Mk(m = m)` at line 9: a + b == Successor(m)"
                .to_string()
        ]
    );
}

#[test]
fn a_later_index_of_one_type_after_a_stuck_one_is_a_hypothesis_too() {
    // `c` against `.Zero` comes after the stuck equation and its two sides
    // are two `Natural`: it is kept, in order (`lang.md` 2.6).
    let out = run("\
public Two = type (i: Natural, j: Natural) {
    Mk(k: Natural = _): Self(.Successor(k), .Zero),
};
public f = function (a: Natural, b: Natural, c: Natural = _, x: Two(a + b, c)) -> Natural {
    match x {
        .Mk(k = k) {
            fact: c < a + b = _;
            k
        }
    }
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(
        out.hypotheses(0),
        vec![
            "the hypothesis of the branch `.Mk(k = k)` at line 6: a + b == Successor(k)"
                .to_string(),
            "the hypothesis of the branch `.Mk(k = k)` at line 6: c == 0".to_string(),
        ]
    );
}

#[test]
fn a_type_with_no_constructor_is_no_goal_unless_it_is_the_prelude_s_empty() {
    // `Empty` of the prelude is the goal form of `lang.md` 3.1; a type of the
    // program's own with no constructor is not, and its hole is an unknown
    // like any other.
    let out = run("\
public Void = type { };
public external lemma: function (a: Natural, proof: Void) -> u64;
public use_it = function (a: Natural) -> u64 {
    lemma(a = a)
};
");
    assert!(
        out.holes.iter().all(|hole| !hole.is_decided()),
        "{:?}",
        out.goals()
    );
    assert_eq!(out.only().code.to_string(), "LUS2002", "{:#?}", out.shown());
}

// ---- a hole under a branch that defined a name (lang.md 2.6, 3.1) ------------

#[test]
fn a_hole_in_a_branch_that_defined_a_name_is_closed_over_what_it_reads() {
    // `.VCons` defines `n` as `.Successor(k)`. The closed goal reads `n` as that:
    // `n` is defined, so it is no binder, and `v` is read by nothing.
    let out = run("\
public Vect = type (n: Natural) {
    VNil: Self(.Zero),
    VCons(k: Natural = _, head: Natural, tail: Self(k)): Self(.Successor(k)),
};
public grow = function (n: Natural = _, v: Vect(n)) -> Natural {
    match v {
        .VNil { 0 }
        .VCons(x, t) {
            fact: 0 < n + 1 = _;
            x
        }
    }
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.decided.len(), 1, "{:?}", out.decided);
    let goal = &out.decided[0];
    assert!(
        goal.ends_with("-> NaturalLess(0, natural_sum(Successor(v.k), 1))"),
        "{goal}"
    );
    assert!(
        !goal.contains("n: Natural") && !goal.contains("v: Vect"),
        "{goal}"
    );
}

#[test]
fn the_locals_of_a_closed_goal_stand_where_each_type_reads_only_earlier_ones() {
    // The type of `zero` is `Equal(n, .Zero)` and a branch made `n` be
    // `.Successor(k)`, with `k` a field bound after `zero`. The dead branch reads
    // `zero`, so `k` has to come before `zero` in the closed goal.
    let out = run("\
public Vect = type (n: Natural) {
    VNil: Self(.Zero),
    VCons(k: Natural = _, head: Natural, tail: Self(k)): Self(.Successor(k)),
};
public same = function (n: Natural = _, v: Vect(n), zero: n == .Zero) -> Vect(n) {
    match v {
        .VNil { .VNil }
        .VCons(x, t) { absurd() }
    }
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    let first = out.decided.iter().find(|goal| goal.contains("Empty"));
    let Some(goal) = first else {
        panic!("no goal of `Empty` in {:?}", out.decided);
    };
    let k = goal.find("k: Natural").unwrap_or(usize::MAX);
    let zero = goal.find("zero: ");
    assert!(zero.is_some_and(|zero| k < zero), "{goal}");
}

#[test]
fn a_hole_in_a_branch_that_defined_nothing_is_closed_over_every_local() {
    let out = run("\
public kept = function (n: Natural, m: Natural, small: m < n) -> Natural {
    fact: m <= n = _;
    n
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(
        out.decided,
        vec![
            "function (n: Natural, m: Natural, small: NaturalLess(m, n)) -> NaturalLessOrEqual(m, n)"
        ]
    );
}
