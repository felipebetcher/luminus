//! A lemma over a list of any type does not capture its head in a lambda
//! (`lang.md` 2.5): a call may give the type an `In`. `congruence` over
//! `function (rest) { .Prepend(head, rest) }` is refused, and `prepend_same` of
//! the prelude says the same with the head as a binder. Each program is
//! written over `std/` as it is.

use crate::std_lib;
use std_lib::run;

#[test]
fn a_cong_that_captures_the_head_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_cong_that_captures_the_head_is_refused"
    ));
    assert_eq!(out.codes, vec!["LUS4028".to_string()], "{}", out.text);
    assert!(out.text.contains("variable: head"), "{}", out.text);
}

#[test]
fn cons_same_takes_the_head_as_a_binder() {
    let out = run(&lus_testkit::program!(
        "cons_same_takes_the_head_as_a_binder"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

#[test]
fn a_cong_over_a_head_whose_type_is_objective_is_accepted() {
    let out = run(&lus_testkit::program!(
        "a_cong_over_a_head_whose_type_is_objective_is_accepted"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
