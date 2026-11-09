//! What a lambda mentions of the enclosing scope (`lang.md` 2.5), from
//! source: a lambda that runs captures erased variables only, a lambda
//! where an erased value is expected only mentions the variables of the
//! scope, and no lambda captures a fact that is not objective (`lang.md`
//! 3.8).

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

// ---- a lambda where an erased value is expected -------------------------------

/// A lambda that is a family of types only mentions the variables of the
/// enclosing scope, of any class: `x` runs, and it is mentioned as it is in
/// any type.
#[test]
fn a_lambda_that_is_a_family_mentions_a_variable_that_runs() {
    passes(&lus_testkit::program!(
        "a_lambda_that_is_a_family_mentions_a_variable_that_runs"
    ));
}

/// A lambda given for a binder held at `ghost` whose type is a function type
/// that runs is erased too, and LUS4004 is not for it.
#[test]
fn a_lambda_for_a_binder_held_at_zero_mentions_a_variable_that_runs() {
    passes(&lus_testkit::program!(
        "a_lambda_for_a_binder_held_at_zero_mentions_a_variable_that_runs"
    ));
}

/// The same lambda where it runs captures `x`: LUS4004.
#[test]
fn a_lambda_that_runs_captures_no_variable_that_runs() {
    let text = fails(
        "LUS4004",
        &lus_testkit::program!("a_lambda_that_runs_captures_no_variable_that_runs"),
    );
    assert!(text.contains("variable: x"), "{text}");
}

// ---- what no lambda captures ----------------------------------------------------

/// `step` of `at_step` runs under the view of its stamp, which need not be
/// above `v`: with `seen: In(v)` captured it would give an `At(Token, w)`
/// that says nothing of the writes of `v`.
#[test]
fn a_lambda_for_a_tracked_function_type_captures_no_fact_of_its_thread() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!(
            "a_lambda_for_a_tracked_function_type_captures_no_fact_of_its_thread"
        ),
    );
    assert!(text.contains("variable: seen"), "{text}");
    assert!(text.contains("main.lus:8:"), "{text}");
}

/// A mention in a type position is no capture (`lang.md` 2.5): a lambda
/// that runs and names `seen` in the type of its binder alone carries no
/// proof of it.
#[test]
fn a_lambda_that_names_a_fact_in_a_type_alone_captures_nothing() {
    passes(&lus_testkit::program!(
        "a_lambda_that_names_a_fact_in_a_type_alone_captures_nothing"
    ));
}

/// An erased lambda captures none either.
#[test]
fn an_erased_lambda_captures_no_fact_of_its_thread() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("an_erased_lambda_captures_no_fact_of_its_thread"),
    );
    assert!(text.contains("variable: seen"), "{text}");
    assert!(text.contains("part: In"), "{text}");
}

/// A lambda that runs captures by the rules for the rest even where it gives
/// a proposition (`lang.md` 2.5): it acts at the view of the thread that
/// calls it. `elsewhere` runs `f` on another thread, as `spawn` runs its
/// function, and with `seen` captured `f` would take the token out of `kept`
/// there, on a thread that has not seen `v`.
#[test]
fn a_lambda_that_runs_and_gives_a_proposition_captures_no_fact_of_its_thread() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!(
            "a_lambda_that_runs_and_gives_a_proposition_captures_no_fact_of_its_thread"
        ),
    );
    assert!(text.contains("variable: seen"), "{text}");
}

/// A lambda is erased by the class of its type, written `ghost function` or
/// not: `function (n: Natural) -> Fact` is of class `ghost`, and its result
/// is objective, so it captures `seen` (`lang.md` 2.5).
#[test]
fn an_erased_lambda_not_written_ghost_captures_by_its_result() {
    passes(&lus_testkit::program!(
        "an_erased_lambda_not_written_ghost_captures_by_its_result"
    ));
}

/// A local function is a function value too, and captures none.
#[test]
fn a_local_function_captures_no_fact_of_its_thread() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("a_local_function_captures_no_fact_of_its_thread"),
    );
    assert!(text.contains("variable: seen"), "{text}");
}

/// The error shows the part of the type that is not objective, and the
/// field it stands in.
#[test]
fn the_error_shows_the_part_that_is_not_objective() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("the_error_shows_the_part_that_is_not_objective"),
    );
    assert!(text.contains("variable: both"), "{text}");
    assert!(text.contains("part: In"), "{text}");
    assert!(text.contains("field: saw"), "{text}");
}

/// A fact that is objective is captured: a `ViewLessOrEqual` and any other declared
/// type of class `ghost` are the same for every thread.
#[test]
fn a_lambda_captures_a_fact_that_is_objective() {
    passes(&lus_testkit::program!(
        "a_lambda_captures_a_fact_that_is_objective"
    ));
}

/// Where `Objective` is not decided for the type of the variable, a type
/// variable of sort `ghost Type`, the capture needs the fact `Objective(P)` in
/// scope.
#[test]
fn a_capture_of_a_type_that_is_not_decided_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("a_capture_of_a_type_that_is_not_decided_needs_the_fact_in_scope"),
    );
    assert!(text.contains("variable: p"), "{text}");
    assert!(text.contains("objective: not decided"), "{text}");
    passes(&lus_testkit::program!(
        "a_capture_of_a_type_that_is_not_decided_needs_the_fact_in_scope_2"
    ));
}

/// A fact `Objective(P)` that a record in scope holds in a field is in
/// scope, as one a variable holds is (`lang.md` 3.8): a generic record
/// carries the fact of its own parameter, and a lambda captures a value of
/// that type wherever the record is.
#[test]
fn a_fact_in_a_field_of_a_record_in_scope_allows_the_capture() {
    passes(&lus_testkit::program!(
        "a_fact_in_a_field_of_a_record_in_scope_allows_the_capture"
    ));
    passes(&lus_testkit::program!(
        "a_fact_in_a_field_of_a_record_in_scope_allows_the_capture_2"
    ));
}

/// The field says it of one type: a record that holds the fact of another
/// type, or no fact, leaves the capture not decided.
#[test]
fn a_field_of_another_type_does_not_allow_the_capture() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("a_field_of_another_type_does_not_allow_the_capture"),
    );
    assert!(text.contains("variable: p"), "{text}");
    assert!(text.contains("objective: not decided"), "{text}");
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("a_field_of_another_type_does_not_allow_the_capture_2"),
    );
    assert!(text.contains("variable: p"), "{text}");
}

/// A fact is read through the field of a record only where the constructor
/// of the record is visible, by the path rule of `lang.md` 2.10: `Sealed` of
/// another module keeps its `plain` to itself, and `Open` gives it.
#[test]
fn a_fact_in_a_field_is_read_only_where_its_constructor_is_visible() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("a_fact_in_a_field_is_read_only_where_its_constructor_is_visible"),
    );
    assert!(text.contains("variable: p"), "{text}");
    passes(&lus_testkit::program!(
        "a_fact_in_a_field_is_read_only_where_its_constructor_is_visible_2"
    ));
}

// ---- what a hole inside a lambda mentions ---------------------------------------

/// A hole that the checker decides inside a lambda mentions what its goal
/// and the hypotheses it read mention, and nothing else of the scope
/// (`lang.md` 2.5): `seen` is in scope where the hole stands, the hole does
/// not read it, and the lambda does not capture it.
#[test]
fn a_decided_hole_inside_a_lambda_does_not_capture_the_scope() {
    passes(&lus_testkit::program!(
        "a_decided_hole_inside_a_lambda_does_not_capture_the_scope"
    ));
}

/// A path names its field and not all of the variable (`lang.md` 2.10): a
/// lambda that names `pair.n` captures a `Natural`, and one that names
/// `pair.seen` captures the `In`.
#[test]
fn a_lambda_that_names_a_field_of_a_local_captures_that_field() {
    passes(&lus_testkit::program!(
        "a_lambda_that_names_a_field_of_a_local_captures_that_field"
    ));
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("a_lambda_that_names_a_field_of_a_local_captures_that_field_2"),
    );
    assert!(text.contains("variable: pair"), "{text}");
    assert!(text.contains("field: seen"), "{text}");
}

/// A hole whose goal names `pair.n` mentions that field, as the path
/// written in the lambda does, and not all of `pair`, which holds an `In`.
#[test]
fn a_hole_in_a_lambda_that_names_a_field_of_a_local_mentions_that_field() {
    passes(&lus_testkit::program!(
        "a_hole_in_a_lambda_that_names_a_field_of_a_local_mentions_that_field"
    ));
}

// ---- a lambda whose binders a token of the call fixes ---------------------------

/// A lambda for a tracked function type whose type still holds an unknown
/// is checked after the tokens of its call are found (`lang.md` 2.3): the
/// call leaves `kept` out, the token found fixes `P`, and the body builds
/// its result from the fields of the binder it did not name.
#[test]
fn a_lambda_is_checked_after_the_token_that_fixes_its_binders() {
    passes(&lus_testkit::program!(
        "a_lambda_is_checked_after_the_token_that_fixes_its_binders"
    ));
}

// ---- a variable of a type that 3.8 does not decide, or not objective -----------

/// A call may give `T: Type` an `In`, so a variable of type `T` is read as a
/// fact (`lang.md` 2.5): its capture needs `Objective(T)` in scope.
#[test]
fn a_capture_of_a_variable_of_a_class_not_known_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!(
            "a_capture_of_a_variable_of_a_class_not_known_needs_the_fact_in_scope"
        ),
    );
    assert!(text.contains("variable: head"), "{text}");
    assert!(text.contains("objective: not decided"), "{text}");
    passes(&lus_testkit::program!(
        "a_capture_of_a_variable_of_a_class_not_known_needs_the_fact_in_scope_2"
    ));
}

/// A type of any class is read by `Objective` (`lang.md` 2.5): a variable
/// of `T: free Type` may be `(n: u64, seen: In(v))` at a call, so its capture
/// needs `Objective(T)` in scope.
#[test]
fn a_capture_of_a_variable_of_a_type_that_runs_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!(
            "a_capture_of_a_variable_of_a_type_that_runs_needs_the_fact_in_scope"
        ),
    );
    assert!(text.contains("variable: head"), "{text}");
    passes(&lus_testkit::program!(
        "a_capture_of_a_variable_of_a_type_that_runs_needs_the_fact_in_scope_2"
    ));
}

/// A tuple of class `free` that holds an `In`, and a tuple of a token and an
/// `In`, are not objective, whatever their class (`lang.md` 2.5).
#[test]
fn a_tuple_that_holds_a_fact_of_its_thread_is_not_captured_whatever_its_class() {
    for case in 1..=2 {
        let text = fails(
            "LUS4028",
            &lus_testkit::program!(&format!(
                "a_tuple_that_holds_a_fact_of_its_thread_is_not_captured_whatever_its_class_case_{case}"
            )),
        );
        assert!(text.contains("variable: both"), "{text}");
        assert!(text.contains("objective: no"), "{text}");
    }
}

/// A call at a known type decides the fact as a hole: the caller of a
/// generic definition that owes `Objective(T)` writes nothing.
#[test]
fn a_call_at_a_known_type_writes_no_fact_of_objective() {
    passes(&lus_testkit::program!(
        "a_call_at_a_known_type_writes_no_fact_of_objective"
    ));
}

/// `tracked Type` holds the types of class `ghost` too, so a variable of
/// `T: tracked Type` may be a fact (`lang.md` 2.5): its capture needs
/// `Objective(T)` in scope.
#[test]
fn a_capture_of_a_variable_of_a_tracked_sort_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("a_capture_of_a_variable_of_a_tracked_sort_needs_the_fact_in_scope"),
    );
    assert!(text.contains("variable: head"), "{text}");
    passes(&lus_testkit::program!(
        "a_capture_of_a_variable_of_a_tracked_sort_needs_the_fact_in_scope_2"
    ));
}

/// The same for `T: linear Type`: no sort exempts a type variable.
#[test]
fn a_capture_of_a_variable_of_a_sort_in_the_program_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!(
            "a_capture_of_a_variable_of_a_sort_in_the_program_needs_the_fact_in_scope"
        ),
    );
    assert!(text.contains("variable: head"), "{text}");
}

// ---- a lambda in an erased function ---------------------------------------------

/// An erased function may give a function value, so a lambda in it captures
/// no fact that is not objective (`lang.md` 2.5): `leak` would give `In(v)`
/// to any thread that holds its result.
#[test]
fn a_lambda_in_an_erased_function_captures_no_fact_of_its_thread() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!("a_lambda_in_an_erased_function_captures_no_fact_of_its_thread"),
    );
    assert!(text.contains("variable: seen"), "{text}");
}

/// A field that a branch of an erased function binds is in scope as a
/// binder of the function is: its capture is read by its type.
#[test]
fn a_lambda_in_an_erased_function_captures_no_field_of_a_class_not_known() {
    let text = fails(
        "LUS4028",
        &lus_testkit::program!(
            "a_lambda_in_an_erased_function_captures_no_field_of_a_class_not_known"
        ),
    );
    assert!(text.contains("variable: item"), "{text}");
    passes(&lus_testkit::program!(
        "a_lambda_in_an_erased_function_captures_no_field_of_a_class_not_known_2"
    ));
}

// ---- a binder the type calls through ---------------------------------------------

/// A lambda takes the type it is checked against, so a binder that type
/// calls through is a function value whose calls are terms in its body
/// (rule 6 of `lang.md` 1.3): `value = k(x)` gives `same`, as the result of
/// a function and as the value of a binding.
#[test]
fn a_lambda_takes_the_binders_its_type_calls_through() {
    passes(&lus_testkit::program!(
        "a_lambda_takes_the_binders_its_type_calls_through"
    ));
    // A type that relates two calls through `k` names no call through it:
    // `k` may be an action, and its two calls two values.
    fails(
        "LUS3002",
        &lus_testkit::program!("a_lambda_takes_the_binders_its_type_calls_through_2"),
    );
}

// ---- a mention in the type of a binder ------------------------------------------

/// A mention in a type position is no capture (`lang.md` 2.5): the type of
/// a binder of the lambda mentions `seen`, and the lambda carries no proof
/// of it.
#[test]
fn a_lambda_whose_binder_type_mentions_a_fact_of_its_thread_captures_nothing() {
    passes(&lus_testkit::program!(
        "a_lambda_whose_binder_type_mentions_a_fact_of_its_thread_captures_nothing"
    ));
}

/// A local function is read the same way.
#[test]
fn a_local_function_whose_binder_type_mentions_a_fact_of_its_thread_captures_nothing() {
    passes(&lus_testkit::program!(
        "a_local_function_whose_binder_type_mentions_a_fact_of_its_thread_captures_nothing"
    ));
}

/// A binder type over a variable whose type 3.8 does not decide is no
/// capture either, so it needs no fact in scope.
#[test]
fn a_binder_type_over_a_type_variable_needs_no_fact_in_scope() {
    passes(&lus_testkit::program!(
        "a_binder_type_over_a_type_variable_needs_no_fact_in_scope"
    ));
    passes(&lus_testkit::program!(
        "a_binder_type_over_a_type_variable_needs_no_fact_in_scope_2"
    ));
}

// ---- a tuple type over a type variable ------------------------------------------

/// Two tuple types are the same when their fields have the same types in
/// the same order (`lang.md` 2.13). A field of a type variable is read at
/// each instance (`lang.md` 1.2): where `Q` is a fact, `(left: P, right: Q)`
/// is the tuple type that writes the fact, whose field is left out.
#[test]
fn a_tuple_type_over_a_type_variable_is_the_tuple_type_of_its_instance() {
    passes(&lus_testkit::program!(
        "a_tuple_type_over_a_type_variable_is_the_tuple_type_of_its_instance"
    ));
}

// ---- a token held at `ghost` ----------------------------------------------------------

/// What a lambda captures is held at `ghost`, and a token held at `ghost` is no
/// resource and gives no fact (`lang.md` 2.5): a record that holds a token
/// is captured, and one that holds a fact beside it is not.
#[test]
fn a_captured_token_is_held_at_zero_and_a_captured_fact_is_not_objective() {
    passes(&lus_testkit::program!(
        "a_captured_token_is_held_at_zero_and_a_captured_fact_is_not_objective"
    ));
    let text = fails(
        "LUS4028",
        &lus_testkit::program!(
            "a_captured_token_is_held_at_zero_and_a_captured_fact_is_not_objective_2"
        ),
    );
    assert!(text.contains("variable: m"), "{text}");
}
