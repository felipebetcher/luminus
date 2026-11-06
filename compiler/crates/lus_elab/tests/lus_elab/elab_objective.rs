//! A hole of type `Objective(P)` (`lang.md` 3.8), from source: it is
//! decided by looking at `P`, a fact in scope answers for what the rules do
//! not decide, and LUS3007 names the token that is not objective and where
//! it stands.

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

/// A token under a stamp is objective, and so is a `type` whose fields all
/// are: the call leaves `objective` out and the checker decides it.
#[test]
fn a_hole_of_objective_is_decided_by_looking_at_the_type() {
    passes(&lus_testkit::program!(
        "a_hole_of_objective_is_decided_by_looking_at_the_type"
    ));
}

/// A token that is not objective fails the hole, and the error names it.
#[test]
fn a_token_that_is_not_objective_fails_the_hole() {
    let text = fails(
        "LUS3007",
        &lus_testkit::program!("a_token_that_is_not_objective_fails_the_hole"),
    );
    assert!(text.contains("holds: Token"), "{text}");
    assert!(text.contains("put it under `At`"), "{text}");
}

/// The error says where the token stands in the type.
#[test]
fn the_error_says_where_the_token_stands() {
    let text = fails(
        "LUS3007",
        &lus_testkit::program!("the_error_says_where_the_token_stands"),
    );
    assert!(text.contains("type: Holds(v)"), "{text}");
    assert!(text.contains("holds: Token"), "{text}");
    assert!(text.contains("field: inner"), "{text}");
}

/// A fact of one thread is not objective either.
#[test]
fn a_fact_of_one_thread_fails_the_hole() {
    let text = fails(
        "LUS3007",
        &lus_testkit::program!("a_fact_of_one_thread_fails_the_hole"),
    );
    assert!(text.contains("holds: In(v)"), "{text}");
}

/// A type variable is not decided: the fact `Objective(P)` in scope answers
/// for it, where it stands in the type too.
#[test]
fn a_type_variable_needs_the_fact_in_scope() {
    let text = fails(
        "LUS3007",
        &lus_testkit::program!("a_type_variable_needs_the_fact_in_scope"),
    );
    assert!(text.contains("objective: not decided"), "{text}");
    assert!(text.contains("holds: P"), "{text}");
    passes(&lus_testkit::program!(
        "a_type_variable_needs_the_fact_in_scope_2"
    ));
}
