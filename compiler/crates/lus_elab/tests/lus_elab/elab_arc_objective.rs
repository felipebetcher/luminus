//! An `Arc` shares its value with every thread that holds a handle, so
//! `arc.new` owes `Objective(T)` (`lang.md` 3.8). A call at a known `T`
//! leaves it to the checker; a generic caller takes it as a parameter.
//! Each program is written over `std/` as it is.

use crate::std_lib;
use std_lib::run;

#[test]
fn a_generic_caller_with_no_fact_of_objective_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_generic_caller_with_no_fact_of_objective_is_refused"
    ));
    assert_eq!(out.codes, vec!["LUS3007".to_string()], "{}", out.text);
    assert!(out.text.contains("a fact `Objective(T)`"), "{}", out.text);
}

#[test]
fn a_generic_caller_that_takes_the_fact_is_accepted() {
    let out = run(&lus_testkit::program!(
        "a_generic_caller_that_takes_the_fact_is_accepted"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

#[test]
fn a_call_at_a_known_type_writes_no_fact() {
    let out = run(&lus_testkit::program!(
        "a_call_at_a_known_type_writes_no_fact"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
