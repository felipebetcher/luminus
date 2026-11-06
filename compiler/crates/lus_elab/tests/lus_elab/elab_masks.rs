//! The two rules of masks (`lang.md` 4.8), from source. A `Mask` and an
//! `Opened` are never stored: LUS4025 stands at a field of a `type`, and at
//! a hole of `NoMask` that fails, which is how the state given to `spawn`,
//! the content of an invariant and the kept part of a `Trade` are held. The
//! `Mask` of the first thread at `.Top` is in scope in `main` from its first
//! statement, with no name, and `main` may leave it (`lang.md` 4.2).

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
fn accepted(text: &str) {
    let (codes, shown) = run(text);
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
}

/// One run that gives one error of this code, and its text.
fn refused(code: &str, text: &str) -> String {
    let (codes, shown) = run(text);
    assert_eq!(codes, vec![code.to_string()], "{shown}");
    shown
}

/// One run that gives LUS4025 once, and its text.
fn stored(text: &str) -> String {
    refused("LUS4025", text)
}

// ---- a field of a `type` ----------------------------------------------------

#[test]
fn a_mask_in_a_field_is_refused() {
    let shown = stored(&lus_testkit::program!("a_mask_in_a_field_is_refused"));
    assert!(shown.contains("Mask(thread, bound)"), "{shown}");
    assert!(shown.contains("a field of a `type`"), "{shown}");
}

#[test]
fn a_mask_at_the_top_in_a_field_is_refused() {
    let shown = stored(&lus_testkit::program!(
        "a_mask_at_the_top_in_a_field_is_refused"
    ));
    assert!(shown.contains("Mask(first, Top)"), "{shown}");
}

#[test]
fn an_opened_in_a_field_is_refused() {
    let shown = stored(&lus_testkit::program!("an_opened_in_a_field_is_refused"));
    assert!(
        shown.contains("Opened(name, Atomic, thread, At(0))"),
        "{shown}"
    );
}

#[test]
fn a_mask_under_a_tuple_in_a_field_is_refused_with_its_path() {
    let shown = stored(&lus_testkit::program!(
        "a_mask_under_a_tuple_in_a_field_is_refused_with_its_path"
    ));
    assert!(shown.contains("Mask(thread, At(0))"), "{shown}");
    assert!(shown.contains("path: mask"), "{shown}");
}

#[test]
fn a_mask_as_a_parameter_of_a_former_in_a_field_is_refused() {
    let shown = stored(&lus_testkit::program!(
        "a_mask_as_a_parameter_of_a_former_in_a_field_is_refused"
    ));
    assert!(shown.contains("Box(Mask(thread, At(0)))"), "{shown}");
    assert!(shown.contains("path: value"), "{shown}");
}

#[test]
fn a_function_over_a_mask_in_a_field_is_accepted() {
    // The binders and the result of a function are where a mask stands.
    accepted(&lus_testkit::program!(
        "a_function_over_a_mask_in_a_field_is_accepted"
    ));
}

// ---- the accepted counterparts ----------------------------------------------

#[test]
fn a_mask_is_a_binder_and_a_result() {
    accepted(&lus_testkit::program!("a_mask_is_a_binder_and_a_result"));
}

#[test]
fn a_mask_at_the_top_is_a_binder_and_a_result() {
    accepted(&lus_testkit::program!(
        "a_mask_at_the_top_is_a_binder_and_a_result"
    ));
}

// ---- the state given to `spawn` ---------------------------------------------

#[test]
fn a_state_with_a_mask_at_the_top_is_refused_at_spawn() {
    let shown = stored(&lus_testkit::program!(
        "a_state_with_a_mask_at_the_top_is_refused_at_spawn"
    ));
    assert!(shown.contains("Mask(first, Top)"), "{shown}");
}

#[test]
fn a_state_with_no_mask_is_accepted_at_spawn() {
    accepted(&lus_testkit::program!(
        "a_state_with_no_mask_is_accepted_at_spawn"
    ));
}

// ---- the content of an invariant --------------------------------------------

#[test]
fn a_content_with_an_opened_is_refused_at_create() {
    let shown = stored(&lus_testkit::program!(
        "a_content_with_an_opened_is_refused_at_create"
    ));
    assert!(
        shown.contains("Opened(name, Atomic, thread, At(0))"),
        "{shown}"
    );
}

#[test]
fn a_content_with_a_mask_is_refused_at_create() {
    let shown = stored(&lus_testkit::program!(
        "a_content_with_a_mask_is_refused_at_create"
    ));
    assert!(shown.contains("Mask(thread, At(0))"), "{shown}");
}

#[test]
fn a_content_with_no_mask_is_accepted_at_create() {
    accepted(&lus_testkit::program!(
        "a_content_with_no_mask_is_accepted_at_create"
    ));
}

// ---- the kept part of a `Trade` ---------------------------------------------

// ---- the `Mask` of `main` -------------------------------------------------

#[test]
fn main_passes_its_mask_on_and_leaves_it() {
    accepted(&lus_testkit::program!(
        "main_passes_its_mask_on_and_leaves_it"
    ));
}

#[test]
fn main_leaves_its_mask() {
    accepted(&lus_testkit::program!("main_leaves_its_mask"));
}

#[test]
fn main_does_not_leave_a_mask_below_the_top() {
    // An invariant is open where the `Mask` is below `.Top`: it is closed
    // before `main` ends.
    let (codes, shown) = run(&lus_testkit::program!(
        "main_does_not_leave_a_mask_below_the_top"
    ));
    assert_eq!(codes, vec!["LUS4001".to_string()], "{shown}");
}

#[test]
fn main_lowers_its_mask_once() {
    // A thread holds one `Mask`: once lowered, no `Mask` at `.Top` is left.
    let (codes, shown) = run(&lus_testkit::program!("main_lowers_its_mask_once"));
    assert!(!codes.is_empty(), "{shown}");
    assert!(shown.contains("Mask"), "{shown}");
}

#[test]
fn a_function_that_is_not_main_has_no_mask() {
    let (codes, shown) = run(&lus_testkit::program!(
        "a_function_that_is_not_main_has_no_mask"
    ));
    assert!(!codes.is_empty(), "{shown}");
    assert!(shown.contains("Mask"), "{shown}");
}

#[test]
fn a_function_that_is_not_main_does_not_leave_a_mask() {
    refused(
        "LUS4001",
        &lus_testkit::program!("a_function_that_is_not_main_does_not_leave_a_mask"),
    );
}

#[test]
fn a_lambda_of_main_does_not_leave_a_mask() {
    refused(
        "LUS4001",
        &lus_testkit::program!("a_lambda_of_main_does_not_leave_a_mask"),
    );
}

// ---- a hole of `NoMask` -----------------------------------------------------

#[test]
fn a_hole_of_no_mask_over_a_mask_is_refused() {
    let shown = stored(&lus_testkit::program!(
        "a_hole_of_no_mask_over_a_mask_is_refused"
    ));
    assert!(shown.contains("`Mask(t, At(1))` is a mask"), "{shown}");
}

#[test]
fn a_hole_of_no_mask_over_a_tuple_that_holds_an_opened_is_refused_with_its_path() {
    let shown = stored(&lus_testkit::program!(
        "a_hole_of_no_mask_over_a_tuple_that_holds_an_opened_is_refused_with_its_path"
    ));
    assert!(shown.contains("Opened(n, Atomic, t, Top)"), "{shown}");
    assert!(shown.contains("path: m"), "{shown}");
}

#[test]
fn a_hole_of_no_mask_over_a_function_type_is_decided() {
    // The binders and the result of a function are where a mask stands.
    accepted(&lus_testkit::program!(
        "a_hole_of_no_mask_over_a_function_type_is_decided"
    ));
}

#[test]
fn a_hole_of_no_mask_over_a_trade_is_decided() {
    // `Give` and `Get` are the binder and the result of the step.
    accepted(&lus_testkit::program!(
        "a_hole_of_no_mask_over_a_trade_is_decided"
    ));
}

#[test]
fn a_hole_of_no_mask_over_a_type_variable_reads_the_fact_in_scope() {
    accepted(&lus_testkit::program!(
        "a_hole_of_no_mask_over_a_type_variable_reads_the_fact_in_scope"
    ));
}

#[test]
fn a_hole_of_no_mask_over_a_type_variable_with_no_fact_is_refused() {
    let shown = stored(&lus_testkit::program!(
        "a_hole_of_no_mask_over_a_type_variable_with_no_fact_is_refused"
    ));
    assert!(shown.contains("a fact `NoMask(S)`"), "{shown}");
}
