//! An erased definition and where it may be mentioned (`lang.md` 1.2, 1.3
//! and 2.2), what a runtime `match` on an erased value may take apart, and
//! what a lambda may capture (`lang.md` 2.5): what the passes over the core
//! report, from source.

use crate::elab_lib;
/// A lemma whose result is of class `ghost` is erased by its type. A pattern
/// binding of its result reads nothing at runtime (`lang.md` 1.3, rule 5):
/// the call stands in an erased position, like the same call bound to a
/// name.
#[test]
fn a_binding_of_a_lemma_result_is_no_runtime_use_of_the_lemma() {
    let out = elab_lib::main(&lus_testkit::program!(
        "a_binding_of_a_lemma_result_is_no_runtime_use_of_the_lemma"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), Vec::<String>::new());
}

/// A definition whose result has a runtime field runs, so a `match` in it
/// on an erased value of two constructors is reported where it stands, and
/// the definition is not erased without a word (`lang.md` 1.2).
#[test]
fn a_definition_whose_result_runs_reports_its_match_on_an_erased_value() {
    let out = elab_lib::main(&lus_testkit::program!(
        "a_definition_whose_result_runs_reports_its_match_on_an_erased_value"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), vec!["LUS4003".to_string()]);
}

/// `x: ghost Box1` has one constructor, so a runtime `match` on it binds `n` as a
/// ghost, though a `u64` is of class `free` (`lang.md` 1.3, rule 5). A runtime
/// use of `n` is then the use of a ghost at runtime.
#[test]
fn a_runtime_match_on_an_erased_value_of_one_constructor_binds_ghosts() {
    let good = elab_lib::main(&lus_testkit::program!(
        "a_runtime_match_on_an_erased_value_of_one_constructor_binds_ghosts"
    ));
    assert_eq!(good.codes(), Vec::<String>::new(), "{:?}", good.messages());
    assert_eq!(good.pass_codes(), Vec::<String>::new());
    let bad = elab_lib::main(&lus_testkit::program!(
        "a_runtime_match_on_an_erased_value_of_one_constructor_binds_ghosts_2"
    ));
    assert_eq!(bad.codes(), Vec::<String>::new(), "{:?}", bad.messages());
    assert_eq!(bad.pass_codes(), vec!["LUS4001".to_string()]);
}

/// A lambda captures erased variables only (`lang.md` 2.5): `k` has bits,
/// so its mention in the body is LUS4004, and nothing else is reported.
#[test]
fn a_lambda_that_mentions_a_runtime_variable_outside_it_is_refused() {
    let out = elab_lib::main(&lus_testkit::program!(
        "a_lambda_that_mentions_a_runtime_variable_outside_it_is_refused"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), vec!["LUS4004".to_string()]);
}

/// A function whose result is a type is erased whatever its binders are
/// (`lang.md` 1.2): `Read` only mentions `state`, of a type used once, and
/// its call stands in a type.
#[test]
fn a_function_to_a_type_with_a_binder_used_once_is_erased() {
    let out = elab_lib::main(&lus_testkit::program!(
        "a_function_to_a_type_with_a_binder_used_once_is_erased"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), Vec::<String>::new());
}

/// The same binder with a result of class `ghost` makes the function run, so a
/// body that never uses it is LUS4001 (`lang.md` 1.2).
#[test]
fn a_function_to_a_fact_with_a_binder_used_once_runs() {
    let out = elab_lib::main(&lus_testkit::program!(
        "a_function_to_a_fact_with_a_binder_used_once_runs"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), vec!["LUS4001".to_string()]);
}

/// Only the result of the function itself is read: a function that takes a
/// value used once and gives a function to `Type` has a result of class
/// `ghost`, and runs (`lang.md` 1.2).
#[test]
fn a_function_that_gives_a_function_to_a_type_runs_with_a_binder_used_once() {
    let out = elab_lib::main(&lus_testkit::program!(
        "a_function_that_gives_a_function_to_a_type_runs_with_a_binder_used_once"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), vec!["LUS4001".to_string()]);
}

/// `ghost function` counts nothing, so a binder of a type used once writes its
/// `ghost` there, on a function to `Type` too (`lang.md` 1.2).
#[test]
fn a_zero_function_to_a_type_with_a_binder_used_once_writes_its_zero() {
    let out = elab_lib::main(&lus_testkit::program!(
        "a_zero_function_to_a_type_with_a_binder_used_once_writes_its_zero"
    ));
    let mut codes = out.codes();
    codes.extend(out.pass_codes());
    assert_eq!(codes, vec!["LUS2018".to_string()], "{:?}", out.messages());
}

/// `ghost function` on a function that its result erases already says nothing
/// (`lang.md` 1.2): a result of class `ghost` with no binder declared used once.
#[test]
fn a_zero_function_that_its_result_erases_already_is_refused() {
    let out = elab_lib::main(&lus_testkit::program!(
        "a_zero_function_that_its_result_erases_already_is_refused"
    ));
    let mut codes = out.codes();
    codes.extend(out.pass_codes());
    assert_eq!(codes, vec!["LUS2018".to_string()], "{:?}", out.messages());
}
