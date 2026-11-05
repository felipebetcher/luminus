//! Holes over parts (`lang.md` 3.1): `PartLessOrEqual`, `PartLess` and an `Equal` between
//! two parts are goal forms, a hypothesis of one of them in scope is read,
//! and a hole that fails shows a part for each atom, as `m/n`.
//!
//! The library of a test is small and written here. `memory` declares `Part`
//! as data, its functions and its orders under the path the checker knows
//! them by, `std.memory`. The functions and the orders have no body: the
//! arithmetic reads each by its name.

use crate::elab_lib;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::{ReportedHole, holes, top};

/// The prelude of these tests: the two types every test library has, and
/// `Equal`, `Empty` and `Not` as the library writes them.
const PRELUDE: &str = "\
public Natural = type {
    public Zero,
    public Successor(predecessor: Self),
};
public external Unit: free Type;
public Empty = type { };
public Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
public Equal = type (T: Type = _, left: T, right: T) {
    public Reflexivity: Self(left, left),
};
";

/// `memory` as far as a goal over parts needs it.
const MEMORY: &str = "\
public Above = ghost type {
    Last(n: Natural),
    More(n: Natural, rest: Self),
};
public Part = ghost type {
    Whole(n: Natural),
    Fraction(whole: Natural, rest: Above),
};
public external part_sum: function (p: Part, q: Part) -> Part;
public external part_half: function (p: Part) -> Part;
public external part_product: function (outer: Part, inner: Part) -> Part;
public external PartLessOrEqual: function (p: Part, q: Part) -> ghost Type;
public external PartLess: function (p: Part, q: Part) -> ghost Type;
";

/// What `main.lus` takes from `memory`.
const NAMES: &str =
    "(Part, part_sum, part_half, part_product, PartLessOrEqual, PartLess) = std.memory;\n";

/// What one run left: the errors, and every hole the checker looked at.
struct Out {
    diagnostics: Vec<Diagnostic>,
    holes: Vec<ReportedHole>,
}

impl Out {
    /// The errors as `code message`, which is what a failing test shows.
    fn shown(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect()
    }

    /// The goal of each hole, in the order they were found.
    fn goals(&self) -> Vec<String> {
        self.holes.iter().map(|hole| hole.goal.clone()).collect()
    }

    /// True when every hole the run met was decided.
    fn all_decided(&self) -> bool {
        !self.holes.is_empty() && self.holes.iter().all(ReportedHole::is_decided)
    }

    /// The only error of the run.
    fn only(&self) -> &Diagnostic {
        assert_eq!(self.diagnostics.len(), 1, "{:?}", self.shown());
        &self.diagnostics[0]
    }

    /// One data field of the only error, as text.
    fn field(&self, key: &str) -> String {
        let Some((_, value)) = self.only().data.iter().find(|(name, _)| *name == key) else {
            return String::new();
        };
        shown(value)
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

/// `main.lus` over that `memory`.
fn run(text: &str) -> Out {
    let main = format!("{NAMES}\n{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/memory.lus", MEMORY),
        ("main.lus", &main),
    ]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| format!("{} {}", diag.code, diag.message))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate_with(&session, |ctx| ctx.report_holes());
    let diagnostics = run.diagnostics().to_vec();
    let holes = holes::reported(run.ctx_mut());
    Out { diagnostics, holes }
}

/// A lemma that takes a proof of `goal` about a part `p`, and a definition
/// that calls it with `PartLessOrEqual(p, 1/2)` in scope and the proof left out,
/// which asks the checker for it (`lang.md` 2.3).
fn with_goal(goal: &str) -> Out {
    run(&format!(
        "\
public external lemma: function (p: Part, proof: {goal}) -> u64;
public use_it = function (p: Part, small: p <= 1/2) -> u64 {{
    lemma(p = p)
}};
"
    ))
}

#[test]
fn a_hole_of_an_order_of_parts_is_filled_from_a_hypothesis_in_scope() {
    // `PartLessOrEqual(p, 1/2)` gives `PartLessOrEqual(p, 1)`.
    let out = with_goal("p <= 1");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals(), vec!["p <= 1"]);
}

#[test]
fn a_hole_of_a_strict_order_and_of_a_difference_of_parts_is_filled() {
    let out = with_goal("part_half(p) < 1");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let out = with_goal("p != 1");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let out = with_goal("part_sum(part_half(p), part_product(1/2, p)) == p");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_over_parts_that_fails_shows_the_part_that_breaks_it() {
    // `PartLessOrEqual(p, 1/2)` does not give `PartLess(p, 1/2)`: `p` is a half.
    let out = with_goal("p < 1/2");
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert_eq!(out.field("goal"), "p < 1/2");
    assert_eq!(out.field("counterexample"), "p = 1/2");
    assert_eq!(out.field("hypotheses"), "small");
}

#[test]
fn a_product_of_two_parts_is_one_unknown_in_either_order() {
    // `part_product(p, q)` and `part_product(q, p)` are one unknown (`lang.md` 3.1).
    let out = run("\
public external lemma: function (p: Part, q: Part, proof: part_product(p, q) <= part_product(q, p)) -> u64;
public use_it = function (p: Part, q: Part) -> u64 {
    lemma(p = p, q = q)
};
");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // Two products of different parts are still two.
    let out = run("\
public external lemma: function (p: Part, q: Part, proof: part_product(p, q) <= part_product(p, p)) -> u64;
public use_it = function (p: Part, q: Part) -> u64 {
    lemma(p = p, q = q)
};
");
    assert_eq!(out.only().code.to_string(), "LUS3001");
}

#[test]
fn a_product_of_two_parts_is_shown_with_the_part_it_is_given() {
    // Nothing ties the product to `p`, so it is above `p` in the
    // counterexample, and it is listed as it is written.
    let out = with_goal("part_product(p, p) <= p");
    assert_eq!(out.only().code.to_string(), "LUS3001");
    let text = out.field("counterexample");
    assert!(text.contains("part_product(p, p) = "), "{text}");
    assert!(text.contains("p = "), "{text}");
}
