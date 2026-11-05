//! A lemma over a list of any type does not capture its head in a lambda
//! (`lang.md` 2.5): a call may give the type an `In`. `congruence` over
//! `function (rest) { .Prepend(head, rest) }` is refused, and `prepend_same` of
//! the prelude says the same with the head as a binder. Each program is
//! written over `std/` as it is.

use crate::std_lib;
use std_lib::run;

/// Two equal lists stay equal under the same head, by `with`.
fn lemma(with: &str) -> String {
    format!(
        "again = function (T: Type = _, head: T = _, a: List(T) = _, b: List(T) = _, same: a == b)\n\
         \x20   -> List.Prepend(head, a) == List.Prepend(head, b) {{\n\
         \x20   {with}\n\
         }};\n"
    )
}

#[test]
fn a_cong_that_captures_the_head_is_refused() {
    let out = run(&lemma(
        "cong(function (rest) { .Prepend(head, rest) }, same)",
    ));
    assert_eq!(out.codes, vec!["LUS4028".to_string()], "{}", out.text);
    assert!(out.text.contains("variable: head"), "{}", out.text);
}

#[test]
fn cons_same_takes_the_head_as_a_binder() {
    let out = run(&lemma("prepend_same(same, head = head)"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

#[test]
fn a_cong_over_a_head_whose_type_is_objective_is_accepted() {
    let out = run(
        &lemma("cong(function (rest) { .Prepend(head, rest) }, same)").replace(
            "T: Type = _, head: T = _,",
            "T: Type = _, objective: Objective(T) = _, head: T = _,",
        ),
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
