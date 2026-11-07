//! A mark on a type of a class not known, read at each instance (`lang.md`
//! 1.2), a binder whose type is `Unit` at a call, and a default on an
//! implicit binder (`lang.md` 2.3), from source.
//!
//! Every test runs over one small library, the module `std.tokens`, whose
//! `fence` takes and gives what its order says: each of its four binders
//! and fields is a `match` on the order whose branches differ, so each
//! writes `tracked`.

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The codes of the errors of one file over the library, the ones of the
/// elaborator and then the ones of the passes over the core, and their text.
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

// ---- a binder whose type is `Unit` at the call ---------------------------------

/// `fence(.Left)` takes a `Pending(P)` and gives a `P`. `held` is `Unit`
/// there, so the call leaves it out and the checker builds it; `released`
/// is `Unit` there, so the pattern leaves it out and nothing comes into
/// scope (`lang.md` 2.3).
#[test]
fn a_binder_and_a_field_of_type_unit_at_the_call_are_left_out() {
    passes(&lus_testkit::program!(
        "a_binder_and_a_field_of_type_unit_at_the_call_are_left_out"
    ));
}

/// The field that is no `Unit` there is a token: left in scope with no
/// use, it is the usage error of `lang.md` 1.1.
#[test]
fn the_field_that_is_a_token_at_the_call_is_counted() {
    let text = fails(
        "LUS4001",
        &lus_testkit::program!("the_field_that_is_a_token_at_the_call_is_counted"),
    );
    assert!(text.contains("out"), "{text}");
}

/// Where the type at the instance is of class `ghost`, the binder holds a fact
/// and nothing is counted (`lang.md` 1.2): the `got` of a `Pending(Fact)`
/// is a `Fact`, which nothing has to use, and a `Fact` given for `held` is
/// only mentioned.
#[test]
fn a_tracked_binder_holds_a_fact_where_its_type_is_of_class_zero() {
    passes(&lus_testkit::program!(
        "a_tracked_binder_holds_a_fact_where_its_type_is_of_class_zero"
    ));
}

/// In a generic body the type counts as `linear`, and the binder is held as its
/// mark says: a `Q` given for `held` is used by the call.
#[test]
fn a_tracked_binder_counts_in_a_generic_body() {
    passes(&lus_testkit::program!(
        "a_tracked_binder_counts_in_a_generic_body"
    ));
    let text = fails(
        "LUS4001",
        &lus_testkit::program!("a_tracked_binder_counts_in_a_generic_body_2"),
    );
    assert!(text.contains("mine"), "{text}");
}

// ---- the marks on a type of a class not known -----------------------------------

/// `tracked` and `linear` are accepted on a type whose class a sort only says
/// what it counts as, and are errors on a type whose class is known
/// (`lang.md` 1.2).
#[test]
fn a_mark_is_accepted_on_a_type_that_only_counts_as_its_class() {
    passes(&lus_testkit::program!(
        "a_mark_is_accepted_on_a_type_that_only_counts_as_its_class"
    ));
    fails(
        "LUS2018",
        &lus_testkit::program!("a_mark_is_accepted_on_a_type_that_only_counts_as_its_class_2"),
    );
    fails(
        "LUS2018",
        &lus_testkit::program!("a_mark_is_accepted_on_a_type_that_only_counts_as_its_class_3"),
    );
}

// ---- a default on an implicit binder ------------------------------------------

/// Unification comes first (`lang.md` 2.3): the `Pending` that is given
/// fixes `P`, whose default is not put in, and no type of the call mentions
/// `Q`, which takes its default.
#[test]
fn a_default_is_what_the_call_gets_where_nothing_fixes_the_binder() {
    passes(&lus_testkit::program!(
        "a_default_is_what_the_call_gets_where_nothing_fixes_the_binder"
    ));
}

/// A token the search finds fixes the binder too: the default comes after
/// the search.
#[test]
fn a_token_found_fixes_a_binder_before_its_default() {
    passes(&lus_testkit::program!(
        "a_token_found_fixes_a_binder_before_its_default"
    ));
}

/// Of an erased callee too: the expected type fixes `k`, and its default is
/// not put in. Where nothing fixes it, the call gets the default.
#[test]
fn the_expected_type_fixes_a_binder_of_an_erased_callee_before_its_default() {
    passes(&lus_testkit::program!(
        "the_expected_type_fixes_a_binder_of_an_erased_callee_before_its_default"
    ));
    passes(&lus_testkit::program!(
        "the_expected_type_fixes_a_binder_of_an_erased_callee_before_its_default_2"
    ));
}

/// A binder of an erased callee with a default is implicit (`lang.md` 2.3):
/// a call leaves it out, and the argument written in the place of the next
/// binder fixes it before its default is looked at.
#[test]
fn an_implicit_binder_with_a_default_is_left_out_and_found() {
    passes(&lus_testkit::program!(
        "an_implicit_binder_with_a_default_is_left_out_and_found"
    ));
}

/// The same of an erased function: `n` is left out, and `x` fixes it at one
/// before its default, zero, is looked at, so the call computes to one.
#[test]
fn an_implicit_binder_with_a_default_of_an_erased_function_is_found() {
    passes(&lus_testkit::program!(
        "an_implicit_binder_with_a_default_of_an_erased_function_is_found"
    ));
}

/// A binder of an erased callee with a default is never positional, even
/// where a later binder names it only under a defined function, `n` in
/// `Held(n)` (`lang.md` 2.3). A call leaves it out or writes it by name after
/// the positional entries, so leaving it out shifts no position. `Held(n)`
/// is `Box(double(n))`, which fixes no `n`, so the call that wants another
/// value than the default writes it.
#[test]
fn a_binder_with_a_default_is_never_positional() {
    passes(&lus_testkit::program!(
        "a_binder_with_a_default_is_never_positional"
    ));
    fails(
        "LUS2020",
        &lus_testkit::program!("a_binder_with_a_default_is_never_positional_2"),
    );
    fails(
        "LUS2020",
        &lus_testkit::program!("a_binder_with_a_default_is_never_positional_3"),
    );
    fails(
        "LUS2008",
        &lus_testkit::program!("a_binder_with_a_default_is_never_positional_4"),
    );
}

/// Where nothing fixes the binder the call gets the default: `fresh()` gives
/// a `Mask(.Zero)`.
#[test]
fn a_binder_that_nothing_fixes_takes_its_default() {
    passes(&lus_testkit::program!(
        "a_binder_that_nothing_fixes_takes_its_default"
    ));
    fails(
        "LUS4018",
        &lus_testkit::program!("a_binder_that_nothing_fixes_takes_its_default_2"),
    );
}
