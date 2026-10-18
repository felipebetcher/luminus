//! Small programs over the library of `std/`, each about one rule of
//! `lang.md`, run through the elaborator, the passes over the core and the
//! kernel.

mod std_lib;

use std_lib::run;

/// The program has these errors, in order.
fn refused(codes: &[&str], text: &str) -> String {
    let out = run(text);
    assert_eq!(out.codes, codes.to_vec(), "{}", out.text);
    out.text
}

// ---- what an error shows ---------------------------------------------------

/// A term an error shows is written under the names of the binders around
/// it, wherever it stands: inside a list literal too (`lang.md` 2.9).
#[test]
fn a_term_inside_a_list_is_shown_under_the_names_around_it() {
    let text = refused(
        &["LUS5001"],
        "Flag = type { On, Off };\n\
         ping: function (f: Flag) -> Nat;\n\
         pong = function (f: Flag) -> Nat { ping(f) };\n\
         ping = function (f: Flag) -> Nat { xs: List(Nat) = [pong(f)]; .Zero };\n",
    );
    assert!(text.contains("= argument: f\n"), "{text}");
}
