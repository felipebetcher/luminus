//! The state given to `spawn` mentions no `Mask` or `Opened`, and `spawn`
//! owes it as `plain: NoMask(S)` (`lang.md` 4.8). A hole of it is decided at
//! a type the checker looks at; a generic caller takes the fact as a
//! parameter. Each program is written over `std/` as it
//! is, so `spawn` is the one of `std/threads.lus`.

use crate::std_lib;
use std_lib::{Out, run};

/// The program is refused with LUS4025, and the error says each of `said`.
fn stored(out: &Out, said: &[&str]) {
    assert_eq!(out.codes, vec!["LUS4025".to_string()], "{}", out.text);
    for one in said {
        assert!(out.text.contains(one), "`{one}` in\n{}", out.text);
    }
}

#[test]
fn a_generic_state_with_no_fact_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_generic_state_with_no_fact_is_refused"
    ));
    stored(&out, &["a fact `NoMask(S)`"]);
}

#[test]
fn a_generic_state_with_its_fact_is_accepted() {
    let out = run(&lus_testkit::program!(
        "a_generic_state_with_its_fact_is_accepted"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

#[test]
fn a_state_that_holds_a_mask_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_state_that_holds_a_mask_is_refused"
    ));
    stored(&out, &["Mask(thread, At(0))"]);
}
