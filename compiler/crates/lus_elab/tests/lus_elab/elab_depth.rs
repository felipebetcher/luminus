//! A hole of type `NaturalLess(depth(P), level)` (`lang.md` 3.6), from source: it
//! is decided as one `NaturalLess(bound, level)` for each bound that `P` reaches, a
//! part that nothing computes is an atom, and LUS3006 names the `Mask` that
//! is reached and where.

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The codes of the errors of one file over the library, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!(), text));
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    let codes = diagnostics
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    let text = diagnostics
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect::<Vec<String>>()
        .join("\n");
    (codes, text)
}

/// One run that has to pass.
fn passes(text: &str) {
    let (codes, shown) = run(text);
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
}

/// One run that gives one error of that code, and its text.
fn fails(code: &str, text: &str) -> String {
    let (codes, shown) = run(text);
    assert_eq!(codes, vec![code.to_string()], "{shown}");
    shown
}

/// A type that reaches no `Mask` has depth `ghost`, a `Mask` reaches its
/// bound, a former reaches what its parameter reaches, and a `type` what
/// its fields reach.
#[test]
fn a_level_above_every_bound_is_decided() {
    passes(&lus_testkit::program!(
        "a_level_above_every_bound_is_decided"
    ));
}

/// A bound that is the level, or above it, fails the hole: the error names
/// what records it and the field it stands in.
#[test]
fn a_bound_at_the_level_fails_the_hole() {
    let text = fails(
        "LUS3006",
        &lus_testkit::program!("a_bound_at_the_level_fails_the_hole"),
    );
    assert!(text.contains("type: Both(t)"), "{text}");
    assert!(text.contains("level: 2"), "{text}");
    assert!(
        text.contains("reaches: std.trade.Trade(Natural, Natural, 2)"),
        "{text}"
    );
    assert!(text.contains("field: trade"), "{text}");
}

/// The level of an invariant is above `ghost` even when its content reaches no
/// `Mask`.
#[test]
fn a_level_of_zero_fails_the_hole() {
    let text = fails(
        "LUS3006",
        &lus_testkit::program!("a_level_of_zero_fails_the_hole"),
    );
    assert!(text.contains("reaches no `Mask`"), "{text}");
}

/// An `Invariant` reaches nothing, whatever its content reaches.
#[test]
fn the_fact_of_an_invariant_reaches_nothing() {
    passes(&lus_testkit::program!(
        "the_fact_of_an_invariant_reaches_nothing"
    ));
}

/// On a type variable `depth(P)` is an atom, so a generic declaration takes
/// the fact, and a former over the variable reaches what the variable does.
#[test]
fn a_type_variable_is_an_atom() {
    fails(
        "LUS3001",
        &lus_testkit::program!("a_type_variable_is_an_atom"),
    );
    let text = fails(
        "LUS3006",
        &lus_testkit::program!("a_type_variable_is_an_atom_2"),
    );
    assert!(text.contains("reaches: P"), "{text}");
    passes(&lus_testkit::program!("a_type_variable_is_an_atom_3"));
}

/// A content that is a family over a name owes it at every name: the hole
/// is decided under the parameter.
#[test]
fn a_family_is_decided_under_its_parameter() {
    passes(&lus_testkit::program!(
        "a_family_is_decided_under_its_parameter"
    ));
    let text = fails(
        "LUS3006",
        &lus_testkit::program!("a_family_is_decided_under_its_parameter_2"),
    );
    assert!(text.contains("reaches: Mask(t, At(n))"), "{text}");
}

/// A `Mask` at `.Top` is above every level, and so is one whose bound is
/// not computed: each reaches `depth` of itself, and no level is decided
/// above it (`lang.md` 3.6).
#[test]
fn a_mask_at_the_top_is_below_no_level() {
    let text = fails(
        "LUS3006",
        &lus_testkit::program!("a_mask_at_the_top_is_below_no_level"),
    );
    assert!(text.contains("reaches: Mask(t, Top)"), "{text}");
    fails(
        "LUS3006",
        &lus_testkit::program!("a_mask_at_the_top_is_below_no_level_2"),
    );
}

/// The codes of one file that declares four `type`s that hold themselves:
/// at the same parameters, at other parameters that come back, at
/// parameters that never do, and one whose `Trade` has the bound a field
/// gives.
fn held(text: &str) -> (Vec<String>, String) {
    run(text)
}

/// `Self` at all the same parameters reaches nothing more than the type
/// already reaches (`lang.md` 3.6): the one bound of `Chain(t, 3)` is 3.
#[test]
fn a_type_that_holds_itself_at_the_same_parameters_reaches_nothing_more() {
    let (codes, shown) = held(&lus_testkit::program!(
        "a_type_that_holds_itself_at_the_same_parameters_reaches_nothing_more"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
    let (codes, shown) = held(&lus_testkit::program!(
        "a_type_that_holds_itself_at_the_same_parameters_reaches_nothing_more_2"
    ));
    assert_eq!(codes, vec!["LUS3006".to_string()], "{shown}");
}

/// The former at other parameters reaches what it reaches there: `Far(t,
/// 3)` holds a `Far(t, 9)`, which holds a `Trade` of bound 9, so its bounds are 3
/// and 9. A level between the two is refused, with the `Trade` and the fields
/// that lead to it.
#[test]
fn a_type_that_holds_itself_at_other_parameters_reaches_what_it_reaches_there() {
    let (codes, shown) = held(&lus_testkit::program!(
        "a_type_that_holds_itself_at_other_parameters_reaches_what_it_reaches_there"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
    for level in [4, 9] {
        let (codes, shown) = held(&lus_testkit::program!(&format!(
            "a_type_that_holds_itself_at_other_parameters_reaches_what_it_reaches_there_{level}"
        )));
        assert_eq!(codes, vec!["LUS3006".to_string()], "{shown}");
        assert!(shown.contains("`Trade(Natural, Natural, 9)`"), "{shown}");
        assert!(shown.contains("`other.m`"), "{shown}");
    }
    let (codes, shown) = held(&lus_testkit::program!(
        "a_type_that_holds_itself_at_other_parameters_reaches_what_it_reaches_there_2"
    ));
    assert_eq!(codes, vec!["LUS3006".to_string()], "{shown}");
    assert!(shown.contains("`Trade(Natural, Natural, 3)`"), "{shown}");
}

/// A reach that does not end stops at a limit, and the hole is not decided
/// (`lang.md` 3.6): no level is above every bound of `Grows(t, 3)`.
#[test]
fn a_reach_that_does_not_end_is_not_decided() {
    let (codes, shown) = held(&lus_testkit::program!(
        "a_reach_that_does_not_end_is_not_decided"
    ));
    assert_eq!(codes, vec!["LUS9002".to_string()], "{shown}");
}

/// A bound that is a binder inside the type is never below a level
/// (`lang.md` 3.6): nothing in the scope of the hole compares it.
#[test]
fn a_bound_that_a_field_gives_is_below_no_level() {
    let (codes, shown) = held(&lus_testkit::program!(
        "a_bound_that_a_field_gives_is_below_no_level"
    ));
    assert_eq!(codes, vec!["LUS3006".to_string()], "{shown}");
    assert!(shown.contains("whose bound a field gives"), "{shown}");
}

// ---- `depth` in any goal of 3.1 ---------------------------------------------

/// `depth(P)` is computed wherever it stands in a goal of 3.1 (`lang.md`
/// 3.6): the largest bound `P` reaches, and `ghost` where it reaches none, from
/// above and from below.
#[test]
fn depth_is_computed_in_any_goal_of_arithmetic() {
    passes(&lus_testkit::program!(
        "depth_is_computed_in_any_goal_of_arithmetic"
    ));
}

/// The larger of two bounds is no more than what the hypotheses say of
/// each: with nothing said of `m`, `depth` of a pair that holds `Mask(t, .At(m))`
/// is not below 4.
#[test]
fn the_depth_of_two_bounds_is_their_larger() {
    fails(
        "LUS3001",
        &lus_testkit::program!("the_depth_of_two_bounds_is_their_larger"),
    );
}

/// On a type variable `depth(P)` is an atom, as it is in `NaturalLess(depth(P),
/// level)`.
#[test]
fn depth_of_a_type_variable_is_an_atom_in_any_goal() {
    fails(
        "LUS3001",
        &lus_testkit::program!("depth_of_a_type_variable_is_an_atom_in_any_goal"),
    );
    passes(&lus_testkit::program!(
        "depth_of_a_type_variable_is_an_atom_in_any_goal_2"
    ));
}
