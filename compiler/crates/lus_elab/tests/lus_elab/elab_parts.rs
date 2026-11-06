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

/// `main.lus` over the library of this file's programs.
fn run(text: &str) -> Out {
    let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!(), text));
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

/// A program of a lemma that takes a proof of a goal about a part `p`, and
/// a definition that calls it with `PartLessOrEqual(p, 1/2)` in scope and
/// the proof left out, which asks the checker for it (`lang.md` 2.3).
fn with_goal(text: &str) -> Out {
    run(text)
}

#[test]
fn a_hole_of_an_order_of_parts_is_filled_from_a_hypothesis_in_scope() {
    // `PartLessOrEqual(p, 1/2)` gives `PartLessOrEqual(p, 1)`.
    let out = with_goal(&lus_testkit::program!(
        "a_hole_of_an_order_of_parts_is_filled_from_a_hypothesis_in_scope"
    ));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals(), vec!["p <= 1"]);
}

#[test]
fn a_hole_of_a_strict_order_and_of_a_difference_of_parts_is_filled() {
    let out = with_goal(&lus_testkit::program!(
        "a_hole_of_a_strict_order_and_of_a_difference_of_parts_is_filled"
    ));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let out = with_goal(&lus_testkit::program!(
        "a_hole_of_a_strict_order_and_of_a_difference_of_parts_is_filled_2"
    ));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let out = with_goal(&lus_testkit::program!(
        "a_hole_of_a_strict_order_and_of_a_difference_of_parts_is_filled_3"
    ));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_over_parts_that_fails_shows_the_part_that_breaks_it() {
    // `PartLessOrEqual(p, 1/2)` does not give `PartLess(p, 1/2)`: `p` is a half.
    let out = with_goal(&lus_testkit::program!(
        "a_hole_over_parts_that_fails_shows_the_part_that_breaks_it"
    ));
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert_eq!(out.field("goal"), "p < 1/2");
    assert_eq!(out.field("counterexample"), "p = 1/2");
    assert_eq!(out.field("hypotheses"), "small");
}

#[test]
fn a_product_of_two_parts_is_one_unknown_in_either_order() {
    // `part_product(p, q)` and `part_product(q, p)` are one unknown (`lang.md` 3.1).
    let out = run(&lus_testkit::program!(
        "a_product_of_two_parts_is_one_unknown_in_either_order"
    ));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // Two products of different parts are still two.
    let out = run(&lus_testkit::program!(
        "a_product_of_two_parts_is_one_unknown_in_either_order_2"
    ));
    assert_eq!(out.only().code.to_string(), "LUS3001");
}

#[test]
fn a_product_of_two_parts_is_shown_with_the_part_it_is_given() {
    // Nothing ties the product to `p`, so it is above `p` in the
    // counterexample, and it is listed as it is written.
    let out = with_goal(&lus_testkit::program!(
        "a_product_of_two_parts_is_shown_with_the_part_it_is_given"
    ));
    assert_eq!(out.only().code.to_string(), "LUS3001");
    let text = out.field("counterexample");
    assert!(text.contains("part_product(p, p) = "), "{text}");
    assert!(text.contains("p = "), "{text}");
}
