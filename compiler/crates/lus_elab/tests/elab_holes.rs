//! The holes the checker decides (`lang.md` section 3): which goal forms it
//! takes, what it leaves in the core, what it reads out of the scope, and what
//! it says about a goal it cannot decide.
//!
//! Every test runs against the real `std/`, so `Nat`, `add`, `sub`,
//! `half`, `nat`, `Le`, `Lt`, `Eq`, `Lex`, `NoSize` and the lemmas `trans`,
//! `sym` and `cong` are the ones the library defines.

mod elab_lib;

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

/// One source of a test, elaborated against the real library.
fn run(text: &str) -> Out {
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
        let mut elaboration = top::elaborate(&session);
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        let dump = match session.module_by_name("one_hole_of_a_test") {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        let holes = holes::reported(elaboration.ctx_mut());
        let (decided, rests_on) = decided_goals(&elaboration);
        let stored = stored_hypotheses(&mut elaboration);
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

/// The goal of every decided hole the store holds, as a term is written, and
/// how many hypotheses each one rests on.
///
/// A decided hole carries its goal as a closed type: the `Pi` over the
/// binders it stands under (`lang.md` 3.1). What a test reads here is that
/// `Pi`, so that the type of each binder is seen.
fn decided_goals(run: &top::Elaboration) -> (Vec<String>, Vec<usize>) {
    let ctx = run.ctx();
    let cx = ctx.cx();
    let (mut goals, mut rests_on) = (Vec::new(), Vec::new());
    for number in 0.. {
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
fn stored_hypotheses(run: &mut top::Elaboration) -> Vec<Stored> {
    // For each hole: the names of its binders, its hypotheses, their types.
    type Read = (Vec<Name>, Vec<TermId>, Vec<Option<TermId>>);
    let mut found: Vec<Read> = Vec::new();
    {
        let cx = run.ctx_mut().cx_mut();
        let mut levels = LevelGraph::new();
        for number in 0.. {
            let Some(data) = cx.store().decided(DecidedId::new(number)) else {
                break;
            };
            let hypotheses = cx.store().terms(data.hypotheses).to_vec();
            let mut locals = Locals::new();
            let mut names = Vec::new();
            if let Ok(Value::Pi(closure, _)) = eval(cx, &Env::empty(), data.goal) {
                let count = cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..count).map(|at| Value::var(Lvl(at))).collect();
                for binder in open_telescope(cx, &closure, &fresh, 0).unwrap_or_default() {
                    names.push(binder.name);
                    locals.push_bound(binder.ty, binder.mark);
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

/// A lemma that takes a proof of `goal`, and a definition that calls it with
/// a hole. The two numbers are marked `*`, so that every argument is
/// positional whatever the goal mentions.
fn with_goal(goal: &str) -> Out {
    run(&format!(
        "\
pub axiom lemma: function (* a: Nat, * b: Nat, proof: {goal}) -> Nat;
pub use_it = function (* a: Nat, * b: Nat) -> Nat {{
    lemma(a, b, _);
}};
"
    ))
}

// ---- the goal forms of linear arithmetic (lang.md 3.1) ----------------------

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_le_is_decided_and_leaves_a_hole_in_the_core() {
    // `a <= a + b` holds for every pair of natural numbers.
    let out = with_goal("Le(a, add(a, b))");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals(), vec!["Le(a, add(a, b))"]);
    // A decided hole prints as a bare `_` (`lang.md` 3.1).
    assert!(body_of(&out, "use_it").contains("lemma(a, b, _)"));
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_lt_is_decided_although_lt_is_a_definition() {
    let out = with_goal("Lt(a, succ(add(a, b)))");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_an_equality_between_two_nat_terms_is_decided_by_arithmetic() {
    // `Eq(Nat, ..)` is two inequalities and no congruence (`lang.md` 3.1).
    let out = with_goal("Eq(Nat, add(a, b), add(b, a))");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_a_not_of_an_inequality_is_decided() {
    let out = with_goal("Not(Le(succ(a), a))");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_a_not_of_an_equality_between_two_nat_terms_is_decided() {
    let out = with_goal("Not(Eq(Nat, a, succ(a)))");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_that_needs_a_truncated_sub_and_a_half_is_decided() {
    // `sub` is truncated and `half` is two facts (`lang.md` 3.1).
    let out = with_goal("Le(half(sub(a, b)), a)");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

// ---- decided equality (lang.md 3.2) -----------------------------------------

/// A lemma over lists, so that the goal is an `Eq` at a type that is not
/// `Nat` and the closure has to decide it.
const LISTS: &str = "\
pub axiom lemma: function (
    * xs: List(u64),
    * ys: List(u64),
    proof: Eq(List(u64), xs, ys),
) -> Nat;
";

#[test]
#[ignore = "LATER: H1"]
fn an_equality_at_another_type_is_decided_from_a_hypothesis() {
    let out = run(&format!(
        "{LISTS}
pub use_it = function (* xs: List(u64), * ys: List(u64), known: Eq(List(u64), xs, ys)) -> Nat {{
    lemma(xs, ys, _);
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
#[ignore = "LATER: H1"]
fn an_equality_at_another_type_is_decided_by_congruence() {
    // `cons` takes its head at a position nothing depends on, so `cong`
    // closes the goal from an equality between the heads (`lang.md` 3.2).
    let out = run(&format!(
        "{LISTS}
pub use_it = function (* a: u64, * b: u64, * xs: List(u64), known: Eq(u64, a, b)) -> Nat {{
    lemma(cons(a, xs), cons(b, xs), _);
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let body = body_of(&out, "use_it");
    assert!(body.contains("cong("), "{body}");
}

#[test]
#[ignore = "LATER: H1"]
fn a_proof_the_computed_reading_finds_stands_beside_a_value_too_deep() {
    // `big` speaks of `replicate(16384, 0)`, which computes deeper than the
    // checker goes, so the closure leaves it out. The goal holds by
    // computation alone: `append(cons(a, nil), xs)` is `cons(a, xs)`. Read
    // as written, the two sides have different heads and nothing joins them,
    // so the hole is decided only because the proof of the computed reading
    // is kept (`lang.md` 3.2).
    let out = run(&format!(
        "{LISTS}
pub use_it = function (
    * a: u64,
    * xs: List(u64),
    other: List(Nat),
    big: Eq(List(Nat), other, replicate(16384, 0)),
) -> Nat {{
    lemma(append(cons(a, nil), xs), cons(a, xs), _);
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // The two sides are one node of the closure, so the proof is `refl` and
    // reads no hypothesis. `big` stands in the parameters only.
    let body = body_of(&out, "use_it");
    let call = body.split_once(") { ").map_or("", |(_, call)| call);
    assert!(call.contains("refl("), "{body}");
    assert!(!call.contains("big"), "{body}");
}

#[test]
#[ignore = "LATER: H1"]
fn a_goal_the_computed_reading_cannot_decide_is_read_again_folded() {
    // Here the goal itself holds `replicate(16384, 0)`, so the computed
    // reading leaves a side out and proves nothing. Read as written, `big`
    // joins `other` with that call, and `cons(1, _)` of both is congruence:
    // the folded reading decides it, with `big` in the proof.
    let out = run("\
pub deep = function (other: List(Nat), big: Eq(List(Nat), other, replicate(16384, 0)))
    -> Eq(List(Nat), cons(1, other), cons(1, replicate(16384, 0))) {
    _;
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let body = body_of(&out, "deep");
    assert!(body.contains("big"), "{body}");
}

// ---- no size (lang.md 3.3) ---------------------------------------------------

#[test]
#[ignore = "LATER: M1"]
fn a_hole_of_no_size_of_a_type_declared_with_axiom_is_decided() {
    let out = run("\
import memory (Heap);

pub flat: NoSize(Heap) = _;
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals(), vec!["NoSize(Heap)"]);
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_no_size_of_a_record_of_erased_fields_is_decided() {
    let out = run("\
pub Witness = type Witness(n: Nat) {
    pub witness(small: Le(0, n), same: Eq(Nat, n, n));
};

pub flat: NoSize(Witness(3)) = _;
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_a_function_type_to_no_size_is_decided_under_its_parameter() {
    // One proof for every `shares`, decided under the parameter, which stays
    // in the goal a reader sees (`lang.md` section 3).
    let out = run("\
pub Witness = type Witness(n: Nat) {
    pub witness(same: Eq(Nat, n, n));
};

pub flat: function (shares: Nat) -> NoSize(Witness(shares)) = _;
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // A `_` checked against a function type is that function, so the goal
    // stands under the parameter and speaks of it.
    assert_eq!(out.goals(), vec!["NoSize(Witness(shares))"]);
}

// ---- Lex, decided as its two cases (lang.md 2.8) -----------------------------

/// A lemma that takes a `Lex` over two `Nat` measures, both ordered by `Lt`.
const LEX: &str = "\
pub less = function (m: Nat, n: Nat) -> Type { Lt(m, n); };

pub axiom lemma: function (
    * a: Nat,
    * b: Nat,
    proof: Lex(Nat, Nat, less, less, (a, b), (succ(a), succ(b))),
) -> Nat;
";

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_lex_is_decided_when_the_first_measure_goes_down() {
    let out = run(&format!(
        "{LEX}
pub use_it = function (* a: Nat, * b: Nat) -> Nat {{
    lemma(a, b, _);
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_lex_is_decided_when_the_first_stays_and_the_second_goes_down() {
    let out = run("\
pub less = function (m: Nat, n: Nat) -> Type { Lt(m, n); };

pub axiom lemma: function (
    * a: Nat,
    * b: Nat,
    proof: Lex(Nat, Nat, less, less, (a, b), (a, succ(b))),
) -> Nat;

pub use_it = function (* a: Nat, * b: Nat) -> Nat {
    lemma(a, b, _);
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_of_lex_that_neither_case_holds_shows_both_counterexamples() {
    let out = run("\
pub less = function (m: Nat, n: Nat) -> Type { Lt(m, n); };

pub axiom lemma: function (
    * a: Nat,
    * b: Nat,
    proof: Lex(Nat, Nat, less, less, (succ(a), succ(b)), (a, b)),
) -> Nat;

pub use_it = function (* a: Nat, * b: Nat) -> Nat {
    lemma(a, b, _);
};
");
    assert_eq!(out.shown().len(), 1, "{:#?}", out.shown());
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert!(out.only().message.contains("Lex"), "{}", out.only().message);
    assert_eq!(out.notes().len(), 2, "{:?}", out.notes());
}

// ---- what a hole reads out of the scope (lang.md 3.1) ------------------------

#[test]
#[ignore = "LATER: H1"]
fn an_erased_local_of_a_goal_form_is_a_hypothesis() {
    let out = run("\
pub axiom lemma: function (* a: Nat, * b: Nat, proof: Le(a, b)) -> Nat;
pub use_it = function (* a: Nat, * b: Nat, known: Le(a, b), other: Nat) -> Nat {
    lemma(a, b, _);
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // Only what is of a goal form is read; `other: Nat` says nothing.
    assert_eq!(out.hypotheses(0), vec!["known: Le(a, b)".to_string()]);
}

#[test]
#[ignore = "LATER: H1"]
fn an_erased_field_of_a_record_in_scope_is_a_hypothesis_by_path() {
    let out = run("\
pub Bounded = type Bounded(limit: Nat) {
    pub bounded(* value: u64, value_ok: Le(nat(value), limit));
};

pub axiom lemma: function (* n: u64, * limit: Nat, small: Lt(nat(n), succ(limit))) -> u64;

pub use_it = function (* limit: Nat, * box: Bounded(limit)) -> u64 {
    lemma(box.value, limit, _);
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(
        out.hypotheses(0),
        vec!["box.value_ok: Le(nat(box.value), limit)".to_string()]
    );
}

#[test]
#[ignore = "LATER: H1"]
fn a_field_of_a_field_of_a_record_in_scope_is_a_hypothesis_by_path() {
    // Fields of fields are read too, and the path a reader sees is the whole
    // path (`lang.md` 2.10).
    let out = run("\
pub Inner = type Inner(limit: Nat) {
    pub inner(* value: u64, value_ok: Le(nat(value), limit));
};

pub Outer = type Outer(limit: Nat) {
    pub outer(* box: Inner(limit));
};

pub axiom lemma: function (* n: u64, * limit: Nat, small: Lt(nat(n), succ(limit))) -> u64;

pub use_it = function (* limit: Nat, * wrap: Outer(limit)) -> u64 {
    lemma(wrap.box.value, limit, _);
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(
        out.hypotheses(0),
        vec!["wrap.box.value_ok: Le(nat(wrap.box.value), limit)".to_string()]
    );
}

#[test]
#[ignore = "LATER: H1"]
fn the_equation_an_operator_leaves_behind_is_a_hypothesis() {
    // `a + b` is a binding whose second field is the equation
    // (`lang.md` 2.12), which every later hole reads.
    let out = run("\
pub above = function (* a: u64, * b: u64, fits: Lt(add(nat(a), nat(b)), pow2_64)) -> u64 {
    sum = a + b;
    grown: Le(nat(a), nat(sum)) = _;
    sum;
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let last = out.hypotheses(out.holes.len().saturating_sub(1));
    assert!(
        last.iter()
            .any(|text| text.starts_with("eq: Eq(Nat, nat(sum)")),
        "{last:?}"
    );
}

/// A runtime decision that brings a proof into scope, and a lemma that wants
/// one (`lang.md` section 3).
const A_DECISION: &str = "\
pub axiom decide_le: function (* a: Nat, * b: Nat) -> Dec(Le(a, b));
pub axiom lemma: function (* a: Nat, * b: Nat, proof: Le(a, b)) -> Nat;
";

#[test]
#[ignore = "LATER: H1"]
fn a_variable_bound_with_an_underscore_is_no_hypothesis() {
    // The `yes` branch of a decision brings an erased proof into scope. Bound
    // by name it decides the goal; bound with `_` it binds no local, so
    // nothing of it is in scope (`lang.md` 3.1).
    let named = run(&format!(
        "{A_DECISION}
pub probe = function (* a: Nat, * b: Nat) -> Nat {{
    yes(small) = decide_le(a, b) else {{ no(_) => 0, }};
    lemma(a, b, _);
}};
"
    ));
    assert!(named.is_clean(), "{:#?}", named.shown());
    assert!(named.all_decided(), "{:?}", named.goals());
    assert_eq!(named.hypotheses(0), vec!["small: Le(a, b)".to_string()]);

    let nameless = run(&format!(
        "{A_DECISION}
pub probe = function (* a: Nat, * b: Nat) -> Nat {{
    yes(_) = decide_le(a, b) else {{ no(_) => 0, }};
    lemma(a, b, _);
}};
"
    ));
    assert_eq!(nameless.shown().len(), 1, "{:#?}", nameless.shown());
    assert_eq!(nameless.only().code.to_string(), "LUS3001");
    assert_eq!(nameless.field("hypotheses"), "");
}

#[test]
#[ignore = "LATER: H1"]
fn a_goal_is_read_under_what_a_match_branch_refines() {
    // The branch says `items` is `cons(head, tail)`, so `length(items)` is
    // `succ(length(tail))` there (`lang.md` 2.6).
    let out = run("\
pub trim = function (* items: List(u64)) -> Nat {
    got = match items as seen return tuple out (* size: Nat, ok: Le(out.size, length(seen))) {
        nil => (0, _),
        cons(head, tail) => (length(tail), _),
    };
    got.size;
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals().len(), 2, "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: H1"]
fn the_second_hole_of_a_definition_reads_its_own_scope() {
    // The first hole fails, and what the second reads is the scope it stands
    // in and nothing of that failure.
    let out = run("\
pub axiom lemma: function (* a: Nat, * b: Nat, proof: Le(a, b)) -> Nat;
pub use_it = function (* a: Nat, * b: Nat, known: Le(b, a)) -> Nat {
    first = lemma(a, b, _);
    second: Le(b, add(b, a)) = _;
    first;
};
");
    assert_eq!(out.holes.len(), 2, "{:?}", out.goals());
    assert!(!out.holes[0].is_decided(), "{:?}", out.goals());
    assert!(out.holes[1].is_decided(), "{:?}", out.goals());
    assert_eq!(out.hypotheses(1), vec!["known: Le(b, a)".to_string()]);
    // One error for the definition, and it is the hole that failed.
    assert_eq!(out.only().code.to_string(), "LUS3001");
}

// ---- what a hole that fails says --------------------------------------------

#[test]
#[ignore = "LATER: H1"]
fn an_arithmetic_hole_that_fails_shows_a_counterexample() {
    let out = with_goal("Le(b, a)");
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert_eq!(out.field("goal"), "Le(b, a)");
    assert_eq!(out.field("counterexample"), "b = 1, a = 0");
}

#[test]
#[ignore = "LATER: H1"]
fn a_goal_outside_the_fragment_is_a_counterexample_over_an_opaque_atom() {
    // `length` is no interpreted head, so `length(xs)` and
    // `length(append(xs, ys))` are two atoms with no tie between them and the
    // goal has an assignment that breaks it (`lang.md` 3.1, "Atoms are
    // opaque"). The missing fact is a lemma.
    let out = run("\
pub axiom lemma: function (
    * xs: List(u64),
    * ys: List(u64),
    proof: Le(length(xs), length(append(xs, ys))),
) -> Nat;
pub use_it = function (* xs: List(u64), * ys: List(u64)) -> Nat {
    lemma(xs, ys, _);
};
");
    assert_eq!(out.only().code.to_string(), "LUS3001");
    let text = out.field("counterexample");
    assert!(text.contains("length("), "{text}");
}

#[test]
#[ignore = "LATER: H1"]
fn an_equality_hole_that_fails_shows_the_two_forms_and_the_difference() {
    // No rule about `List` is built in, so `append(items, nil)` and `items`
    // differ at their heads (`lang.md` 3.2).
    let out = run("\
pub same = function (* items: List(u64)) -> Eq(List(u64), append(items, nil), items) {
    _;
};
");
    assert_eq!(out.only().code.to_string(), "LUS3002");
    assert_eq!(out.field("left"), "append(items, nil)");
    assert_eq!(out.field("right"), "items");
    let text = out.field("difference");
    assert!(text.contains("at = "), "{text}");
}

#[test]
#[ignore = "LATER: H1"]
fn an_equality_hole_at_a_dependent_position_says_so_and_gives_the_lemma() {
    // The type of `in_bounds` mentions `index`, so congruence is not taken
    // there and a lemma covers it (`lang.md` 3.2).
    let out = run("\
pub read_twice = function (
    * items: List(u64),
    * i: Nat,
    * j: Nat,
    same: Eq(Nat, i, j),
    fi: Lt(i, length(items)),
    fj: Lt(j, length(items)),
) -> Eq(u64, nth(items, i, fi), nth(items, j, fj)) {
    _;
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
    assert_eq!(
        out.field("lemma"),
        "Eq(u64, nth(items, i, fi), nth(items, j, fj))"
    );
}

#[test]
#[ignore = "LATER: H1"]
fn no_size_that_fails_names_the_field_that_has_a_size() {
    let out = run("\
pub Heavy = type Heavy {
    pub heavy(* weight: u64);
};

pub flat: NoSize(Heavy) = _;
");
    assert_eq!(out.only().code.to_string(), "LUS3003");
    assert!(
        out.field("reason").contains("weight"),
        "{}",
        out.field("reason")
    );
}

#[test]
#[ignore = "LATER: H1"]
fn no_size_that_fails_names_the_two_constructors_whose_results_unify() {
    let out = run("pub flat: NoSize(Dec(Unit)) = _;\n");
    assert_eq!(out.only().code.to_string(), "LUS3003");
    let reason = out.field("reason");
    assert!(reason.contains("yes"), "{reason}");
    assert!(reason.contains("no"), "{reason}");
}

// ---- what a decided hole stores (lang.md 3.1) -------------------------------

/// A lemma over lists reached through a function of a `Nat`, so that the
/// closure has to take a congruence step whose argument is a `Nat` and 3.1
/// has to decide it.
const THROUGH_A_FUNCTION: &str = "\
axiom f: function (n: Nat) -> List(u64);
axiom lemma: function (* xs: List(u64), * ys: List(u64), same: Eq(List(u64), xs, ys)) -> Nat;
";

#[test]
#[ignore = "LATER: H1"]
fn the_goal_of_an_arithmetic_leaf_names_the_type_of_every_binder() {
    // The arithmetic leaf of a congruence step is a decided hole of its own
    // (`lang.md` 3.2), and its goal is the `Pi` over the binders of the
    // definition. Each binder carries the type it really has: the `Decided`
    // is applied to those very variables, so a `Pi` that said anything else
    // would not be the type of that application.
    let out = run(&format!(
        "{THROUGH_A_FUNCTION}
pub use_it = function (* m: Nat, * n: Nat, one: Le(m, n), two: Le(n, m)) -> Nat {{
    lemma(f(m), f(n), _);
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert!(body_of(&out, "use_it").contains("cong("), "{}", out.dump);
    assert_eq!(
        out.decided,
        vec![
            "function (* m: Nat, * n: Nat, one: Le(m, n), two: Le(n, m)) \
             -> Eq(Nat, m, n)"
        ]
    );
}

#[test]
#[ignore = "LATER: H1"]
fn a_no_size_decided_from_a_hypothesis_stores_that_hypothesis() {
    // Nothing of 3.3 reads a type variable, so the hypothesis in scope is
    // what decides the goal (`lang.md` 3.3). What the decision rests on is
    // stored with it, as the facts of an arithmetic hole are.
    let out = run("\
pub use_it = function (T: Type, known: NoSize(T)) -> Nat {
    flat: NoSize(T) = _;
    0;
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals(), vec!["NoSize(T)"]);
    assert_eq!(out.rests_on, vec![1], "{:?}", out.decided);
}

// ---- what a hypothesis says about numbers (lang.md 3.1) ---------------------

#[test]
#[ignore = "LATER: H1"]
fn a_refutation_of_an_equality_of_two_u64_says_their_numbers_differ() {
    // The `no` branch of `==` gives `Not(Eq(u64, a, b))`, which a hole reads
    // as "`nat(a)` and `nat(b)` differ" (`lang.md` 3.1). `nat_inj` of
    // `machine.lus` is the assumption behind that reading.
    let out = run("\
keep = function (* a: u64, * b: u64, d: Not(Eq(Nat, nat(a), nat(b)))) -> u64 { a; };
pub probe = function (* a: u64, * b: u64, differ: Not(Eq(u64, a, b))) -> u64 {
    keep(a, b, _);
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: E4"]
fn a_loop_ends_because_two_numbers_differ() {
    // Without that reading this loop has nothing to show that it ends: the
    // decrease of `n - 1` holds only because `differ` says `nat(n)` is not
    // zero.
    let out = run("\
pub to_zero = function (* n: u64) -> u64 {
    loop step(n) decreases nat(n) {
        no(differ) = n == 0 else {
            yes(_) => n,
        };
        step(n - 1);
    };
};
");
    assert!(out.all_decided(), "{:#?}", out.goals());
}

#[test]
#[ignore = "LATER: H1"]
fn an_argument_that_is_a_call_is_put_to_arithmetic() {
    // Two `Nat` arguments in the same position count as equal when 3.1
    // decides `Eq(Nat, x, y)` (`lang.md` 3.2), and an argument that is
    // itself a call is one of them: `nat(x)` and `nat(y)` are a call each,
    // and the two bounds in scope say they are one number.
    let out = run(&format!(
        "{THROUGH_A_FUNCTION}
pub use_it = function (
    * x: u64,
    * y: u64,
    one: Le(nat(x), nat(y)),
    two: Le(nat(y), nat(x)),
) -> Nat {{
    lemma(f(nat(x)), f(nat(y)), _);
}};
"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert!(body_of(&out, "use_it").contains("cong("), "{}", out.dump);
}

// ---- what a limit leaves out (lang.md 3.1) ----------------------------------

#[test]
#[ignore = "LATER: H1"]
fn a_hole_that_read_only_the_first_hypotheses_says_so() {
    // A scope larger than the limit is read up to it. That can only fail to
    // prove a goal, never prove one that does not hold, but the
    // counterexample it leaves may satisfy fewer hypotheses than the scope
    // really has, so the error names the limit.
    let mut binders = String::new();
    for at in 0..140 {
        binders.push_str(&format!(", h{at}: Le(a, a)"));
    }
    let out = run(&format!(
        "\
pub axiom lemma: function (* a: Nat, * b: Nat, proof: Le(a, b)) -> Nat;
pub use_it = function (* a: Nat, * b: Nat{binders}) -> Nat {{
    lemma(b, a, _);
}};
"
    ));
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert!(
        out.notes()
            .iter()
            .any(|note| note.contains("after the 128th were not read")),
        "{:?}",
        out.notes()
    );
}

#[test]
#[ignore = "LATER: H1"]
fn a_hole_that_did_not_look_deep_enough_into_a_record_says_so() {
    // A path is read three fields deep: `lang.md` 2.10 names the paths, and
    // nothing real goes deeper. So a proof under a fourth field is no
    // hypothesis, and the error says which fields were left out.
    let out = run("\
pub Four = type Four(limit: Nat) { pub four(fits: Le(0, limit)); };
pub Three = type Three(limit: Nat) { pub three(* down: Four(limit)); };
pub Two = type Two(limit: Nat) { pub two(* down: Three(limit)); };
pub One = type One(limit: Nat) { pub one(* down: Two(limit)); };

pub axiom lemma: function (* a: Nat, * b: Nat, proof: Le(a, b)) -> Nat;

pub use_it = function (* limit: Nat, * box: One(limit)) -> Nat {
    lemma(succ(limit), limit, _);
};
");
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert!(
        out.notes().iter().any(|note| note.contains("fields deep")),
        "{:?}",
        out.notes()
    );
}

// ---- the library ------------------------------------------------------------

#[test]
#[ignore = "LATER: H1"]
fn every_hole_of_the_binary_search_loop_is_decided() {
    let out = lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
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
        let mut elaboration = top::elaborate(&session);
        let holes = holes::reported(elaboration.ctx_mut());
        holes
            .into_iter()
            .filter(|hole| Some(hole.loc.file) == wanted)
            .collect::<Vec<ReportedHole>>()
    });
    let open: Vec<&String> = out
        .iter()
        .filter(|hole| !hole.is_decided())
        .map(|hole| &hole.goal)
        .collect();
    assert!(open.is_empty(), "these holes are not decided: {open:?}");
    // The loop owes eight: the bound of the vector, what the `-`, the `/` and
    // the `+` of the midpoint owe, the index, and for each branch the bound
    // of its own sum and the decrease of its call (`lang.md` 2.14 and 3.1).
    assert_eq!(out.len(), 8, "{:?}", out.len());
}

// ---- what a decided hole stores ---------------------------------------------

#[test]
#[ignore = "LATER: H1"]
fn a_hypothesis_bound_to_a_decided_hole_is_stored_with_that_hole_solved() {
    // `fits` is bound to a hole, and the second hole reads it. What the
    // second hole stores is a term of the core, which is fully explicit, so
    // the unknown `fits` was made of is written as the decision it became.
    let out = run("\
pub axiom lemma: function (* a: Nat, * b: Nat, proof: Lt(a, b)) -> Nat;
pub use_it = function (* a: Nat, * b: Nat, known: Lt(a, b)) -> Nat {
    fits: Le(a, b) = _;
    lemma(a, b, _);
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.hypotheses(1), vec!["known: Lt(a, b)", "fits: Le(a, b)"]);
    let with_meta: Vec<&Stored> = out
        .stored
        .iter()
        .filter(|stored| stored.hypotheses.iter().any(|term| term.contains('?')))
        .collect();
    assert!(with_meta.is_empty(), "{with_meta:#?}");
    let last = out.stored.last().map(|stored| stored.hypotheses.clone());
    assert_eq!(last, Some(vec!["known".to_string(), "_".to_string()]));
}

#[test]
#[ignore = "LATER: H1"]
fn the_proof_that_two_numbers_differ_has_the_type_it_states() {
    // `differ: Not(Eq(u64, n, 0))` is read as "nat(n) is not nat(0)", and the
    // fact carries a proof of that through `nat_inj` (`lang.md` 3.1). The
    // parameter of that proof stands where the goal's binders do, and its
    // type is an equation at `Nat`.
    let out = run("\
pub use_it = function (n: u64, differ: Not(Eq(u64, n, 0))) -> Nat {
    small: Le(1, nat(n)) = _;
    zero;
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
        .filter(|(term, _)| term.contains("nat_inj"))
        .collect();
    assert_eq!(
        found,
        vec![(
            "function (_: Eq(Nat, nat(n), nat(0))) { differ(nat_inj(_)); }".to_string(),
            Some("function (_: Eq(Nat, nat(n), 0)) -> Empty".to_string()),
        )]
    );
}

#[test]
#[ignore = "LATER: H1"]
fn a_lex_hole_stores_each_hypothesis_once() {
    // Both cases of a `Lex` read the same scope, and the certificate of each
    // numbers the one list the hole stores (`lang.md` 2.8 and 3.1).
    let out = run("\
pub use_it = function (* a: Nat, * b: Nat, * c: Nat, * d: Nat, same: Eq(Nat, a, c), less: Lt(b, d)) -> Nat {
    goes_down: Lex(Nat, Nat, Lt, Lt, (a, b), (c, d)) = _;
    a;
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let last = out.stored.last().map(|stored| stored.hypotheses.clone());
    assert_eq!(last, Some(vec!["same".to_string(), "less".to_string()]));
}

#[test]
#[ignore = "LATER: H1"]
fn a_lex_hole_whose_cases_read_different_facts_stores_them_all_once() {
    // The case that the first measure stays needs `nat(x)` and `nat(y)` to be
    // one, which the closure finds from `same` (`lang.md` 3.2); the case that
    // the second goes down needs `less` alone. Both certificates number the
    // one list the hole stores, which holds each fact once.
    let out = run("\
pub use_it = function (* x: u64, * y: u64, * a: Nat, * b: Nat, same: Eq(u64, x, y), less: Lt(a, b)) -> Nat {
    goes_down: Lex(Nat, Nat, Lt, Lt, (nat(y), a), (nat(x), b)) = _;
    a;
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let Some(last) = out.stored.last() else {
        panic!("no hole was decided");
    };
    let mut unique = last.hypotheses.clone();
    unique.sort();
    unique.dedup();
    assert_eq!(unique.len(), last.hypotheses.len(), "{last:#?}");
    assert_eq!(last.hypotheses.first().map(String::as_str), Some("same"));
    assert!(
        last.hypotheses.iter().any(|term| term == "less"),
        "{last:#?}"
    );
}

#[test]
#[ignore = "LATER: H1"]
fn no_size_over_an_open_index_equation_shows_the_equation_and_fails() {
    // `f(a)` against `succ(c)` stays open, since `f` is an axiom, so the two
    // constructors may unify and `U(x, y)` has a size (`lang.md` 3.3). The
    // equation speaks of the fields of both constructors, and is shown with
    // their names.
    let out = run("\
axiom f: function (n: Nat) -> Nat;
U = type U(i: Nat, j: Nat) {
    d1(a: Nat): U(f(a), zero);
    d2(c: Nat): U(succ(c), 1);
};
claim = function (x: Nat, y: Nat) -> NoSize(U(x, y)) {
    _;
};
");
    assert_eq!(out.only().code.to_string(), "LUS3003", "{:#?}", out.shown());
    assert_eq!(
        out.notes(),
        vec![
            "the equation `f(a)` = `succ(c)` was left open, which counts as \"may unify\" \
             (`lang.md` 3.3)"
        ]
    );
}
