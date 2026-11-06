//! The hypothesis of a branch, `Equal(e, .C(fields))` (`lang.md` 2.6), is
//! checked in the scope of the `match` with the fields of the branch, before
//! the branch refines the scrutinee, and read in the body through the
//! refinement. Where the value of the scrutinee has a term of its own, the
//! hypothesis is written on that term, which no refinement reaches, so the
//! fact holds in the body. Where it has none, it names the scrutinee.
//!
//! Each program runs through the elaborator, the passes over the core and
//! the kernel, and every one of them accepts it.

use crate::std_lib;
use std_lib::run;

fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The value of `d` holds a function whose body binds a call through its
/// own parameter, a call that is no term (rule 6 of `lang.md` 1.3). Written
/// again from that value, the body would bind the call a second time, which
/// is another value, and would stand in the type of the hypothesis, where
/// no code runs. The value has no term of its own, so the hypothesis names
/// `d`.
#[test]
fn a_hypothesis_names_a_binding_whose_value_holds_a_call_that_is_no_term() {
    accepted(&lus_testkit::program!(
        "a_hypothesis_names_a_binding_whose_value_holds_a_call_that_is_no_term"
    ));
}

/// The scrutinee is a call, which has a term of its own: in the branch the
/// hypothesis still says what the call is, and a hole of the body is
/// decided by it.
#[test]
fn a_hypothesis_on_a_call_decides_a_goal_on_that_call_in_the_body() {
    accepted(&lus_testkit::program!(
        "a_hypothesis_on_a_call_decides_a_goal_on_that_call_in_the_body"
    ));
}
