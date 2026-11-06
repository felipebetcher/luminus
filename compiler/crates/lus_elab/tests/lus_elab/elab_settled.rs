//! Programs at the edges of the moves of the checker, of marks and
//! defaults, of local functions and of the paths of control, each run from
//! source over the library, through the passes over the core and the
//! kernel, with what `lang.md` makes of it.

use crate::std_lib;
use std_lib::{Out, run};

/// A run with no error, which the kernel accepts too.
fn clean(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The codes of a run, in order.
fn codes(text: &str) -> Out {
    run(text)
}

// ---- the moves of the checker (`lang.md` 2.10 and 4.6) ---------------------------

/// A cell of an array whose length is not closed, written and then
/// forgotten before the free, at a literal index and at one that runs.
#[test]
fn a_cell_of_an_array_of_a_length_not_closed_is_forgotten_before_the_free() {
    clean(&lus_testkit::program!(
        "a_cell_of_an_array_of_a_length_not_closed_is_forgotten_before_the_free"
    ));
}

/// Half of an `Allocation` asked of a whole one is split off, and joined back
/// before the free.
#[test]
fn half_of_an_alloc_is_split_and_joined_before_the_free() {
    clean(&lus_testkit::program!(
        "half_of_an_alloc_is_split_and_joined_before_the_free"
    ));
}

/// Three requests of one access in one call split it into three, and two
/// requests of an access at a part that is a variable halve it: each is
/// joined back where the whole is asked.
#[test]
fn requests_of_one_access_in_one_call_split_it_and_join_it() {
    clean(&lus_testkit::program!(
        "requests_of_one_access_in_one_call_split_it_and_join_it"
    ));
}

/// A read through a `Frozen`, of the cell and of a field of it.
#[test]
fn a_cell_and_a_field_are_read_through_a_frozen() {
    clean(&lus_testkit::program!(
        "a_cell_and_a_field_are_read_through_a_frozen"
    ));
}

// ---- marks and defaults (`lang.md` 1.2 and 2.3) ------------------------------------

/// A request that waits for the end of its statement is answered before the
/// default of a binder its type names is put in, and a binder whose type
/// becomes `Unit` only when the request is answered is built.
#[test]
fn a_request_that_waits_is_answered_before_a_default_and_a_unit_is_built() {
    clean(&lus_testkit::program!(
        "a_request_that_waits_is_answered_before_a_default_and_a_unit_is_built"
    ));
}

/// A request whose type holds an open argument of its own call is answered
/// at the call, by the token it finds: with two tokens that answer, it is
/// LUS4020 even where the rest of the statement would fix the argument
/// (`lang.md` 4.6).
#[test]
fn a_request_with_an_open_argument_of_its_call_is_answered_at_the_call() {
    let out = codes(&lus_testkit::program!(
        "a_request_with_an_open_argument_of_its_call_is_answered_at_the_call"
    ));
    assert_eq!(out.codes, vec!["LUS4020"], "{}", out.text);
}

/// A request that waits for the end of its statement finds a token that is
/// a field of a value held `tracked`, which the search opens.
#[test]
fn a_request_that_waits_finds_a_token_the_search_opens() {
    clean(&lus_testkit::program!(
        "a_request_that_waits_finds_a_token_the_search_opens"
    ));
}

// ---- functions in a body (`lang.md` 2.5 and 2.8) ---------------------------------

/// A local erased function and a local tracked function that call
/// themselves are each of the kind their mark says.
#[test]
fn local_functions_that_call_themselves_keep_their_mark() {
    clean(&lus_testkit::program!(
        "local_functions_that_call_themselves_keep_their_mark"
    ));
}

/// A call through a function value that is not known, inside an
/// expression, is bound in front of its statement: one that takes a token,
/// and one that is given a code address that is not closed.
#[test]
fn a_call_through_a_function_value_inside_an_expression_is_bound_in_front() {
    clean(&lus_testkit::program!(
        "a_call_through_a_function_value_inside_an_expression_is_bound_in_front"
    ));
}

/// A function whose only action is a call through a field of a key, and
/// whose type shows no value used once, is an action: a call of it inside
/// an argument is bound in front of its statement, and two calls of it are
/// two values (rule 6 of `lang.md` 1.3). A plain block statement that uses
/// a token leaves it to the statement after.
#[test]
fn a_call_through_a_field_of_a_key_makes_an_action() {
    clean(&lus_testkit::program!(
        "a_call_through_a_field_of_a_key_makes_an_action"
    ));
}

/// A `free` field of a value held `tracked` is held at `ghost` where a pattern
/// binds it (`lang.md` 2.4): it is not in the program.
#[test]
fn a_copyable_field_of_a_tracked_value_is_not_in_the_program() {
    let out = codes(&lus_testkit::program!(
        "a_copyable_field_of_a_tracked_value_is_not_in_the_program"
    ));
    assert_eq!(out.codes, vec!["LUS4001"], "{}", out.text);
}

// ---- goals and constants (`lang.md` 3.1 and 2.15) --------------------------------

/// A local whose type holds an unknown does not stop a goal after it from
/// being decided where it stands.
#[test]
fn a_local_whose_type_holds_an_unknown_leaves_later_goals_decided() {
    clean(&lus_testkit::program!(
        "a_local_whose_type_holds_an_unknown_leaves_later_goals_decided"
    ));
}

/// A binding of type `constant T` given a term that is no value form: one that
/// mentions a variable of the program is LUS2030, and a closed one that is
/// stuck is LUS2029.
#[test]
fn a_constant_given_what_the_checker_cannot_compute_says_why() {
    let out = codes(&lus_testkit::program!(
        "a_constant_given_what_the_checker_cannot_compute_says_why"
    ));
    assert_eq!(out.codes, vec!["LUS2030", "LUS2029"], "{}", out.text);
}

/// A proof taken apart that says a list is written out gives its length to
/// the arithmetic.
#[test]
fn the_length_of_a_list_a_proof_writes_out_is_decided() {
    clean(&lus_testkit::program!(
        "the_length_of_a_list_a_proof_writes_out_is_decided"
    ));
}

// ---- paths of control (`lang.md` 2.6 and 4.6) -------------------------------------

/// A pattern binding over a `match` whose other branch never returns, and
/// the same `match` bound to a name: the token the branch did not take is
/// there after it.
#[test]
fn a_binding_over_a_match_with_a_branch_that_never_returns_keeps_the_token() {
    clean(&lus_testkit::program!(
        "a_binding_over_a_match_with_a_branch_that_never_returns_keeps_the_token"
    ));
}

/// A `match` whose every branch never returns, as the last expression of a
/// body, a branch that ends in a call that gives `Empty`, and a token that
/// only a branch that never returns used: the token is in hand after the
/// last two.
#[test]
fn branches_that_never_return_leave_the_tokens_after_the_match() {
    clean(&lus_testkit::program!(
        "branches_that_never_return_leave_the_tokens_after_the_match"
    ));
}

/// A `match` whose every branch never returns never returns itself, as a
/// `match` with no branch does: the tokens its branches took are owed to no
/// one, and none is in hand after it (`lang.md` 2.6). So a call after it that
/// asks the `Host` both branches took finds none (LUS4018), as after a bare
/// `match halt() { }`.
#[test]
fn no_token_a_match_that_never_returns_took_is_in_hand_after_it() {
    let out = codes(&lus_testkit::program!(
        "no_token_a_match_that_never_returns_took_is_in_hand_after_it"
    ));
    assert_eq!(out.codes, vec!["LUS4018", "LUS4018"], "{}", out.text);
}

/// A `tracked` field left out of a pattern under `as` stays in the value
/// the name holds (`lang.md` 2.6): the search finds it there, and not a
/// second time by the path of the value taken apart; used through the name
/// and by itself it is used twice.
#[test]
fn a_tracked_field_left_out_under_as_is_in_the_value_the_name_holds() {
    clean(&lus_testkit::program!(
        "a_tracked_field_left_out_under_as_is_in_the_value_the_name_holds"
    ));
    let out = codes(&lus_testkit::program!(
        "a_tracked_field_left_out_under_as_is_in_the_value_the_name_holds_2"
    ));
    assert_eq!(out.codes, vec!["LUS4001"], "{}", out.text);
}

/// Two branches of which one uses a token and the other leaves it are one
/// error whatever their order (LUS4023).
#[test]
fn branches_that_leave_different_tokens_are_one_error_in_either_order() {
    for case in 1..=2 {
        let out = codes(&lus_testkit::program!(&format!(
            "branches_that_leave_different_tokens_are_one_error_in_either_order_case_{case}"
        )));
        assert_eq!(out.codes, vec!["LUS4023"], "{}", out.text);
    }
}
