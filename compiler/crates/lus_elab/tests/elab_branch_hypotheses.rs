//! The hypothesis of a branch, `Eq(e, .C(fields))` (`lang.md` 2.6), is
//! read in the scope of the `match` with the fields of the branch, before
//! the branch refines the scrutinee. So it names the scrutinee by the name
//! the `match` takes apart, which stands there for the value it had.
//!
//! Each program runs through the elaborator, the passes over the core and
//! the kernel, and every one of them accepts it.

mod std_lib;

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
/// no code runs. The hypothesis names `d`.
#[test]
fn a_hypothesis_names_a_binding_whose_value_holds_a_call_that_is_no_term() {
    accepted(
        "pub f = function (n: u64) -> u64 {\n\
         \x20   d: Option(function (g: function () -> u64) -> u64) =\n\
         \x20       .Some(value = function (g) { x = g(); x });\n\
         \x20   match d { .Some(value) { n } .None { 0 } }\n\
         };\n",
    );
}
