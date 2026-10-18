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

// ---- `main` ------------------------------------------------------------------

/// Nothing calls `main`, itself included: a call would hold the tokens `main`
/// starts with a second time (`lang.md` 4.2).
#[test]
fn a_call_of_main_is_refused() {
    let text = refused(
        &["LUS2041"],
        "main: function (host: Host) -> (host);\n\
         again = function (host: Host) -> (host) { main(); };\n\
         main = function (host: Host) -> (host) { };\n",
    );
    assert!(text.contains("nothing calls `main`"), "{text}");
    refused(
        &["LUS2041"],
        "main = function (host: Host) -> (host) { self(); };\n",
    );
}

/// A name of `main` as a value could be called by what it is given to, so
/// nothing names it but its definition (`lang.md` 4.2).
#[test]
fn main_named_as_a_value_is_refused() {
    refused(
        &["LUS2041"],
        "main = function (host: Host) -> (host) { };\n\
         start: function (host: Host) -> (host) = main;\n",
    );
}
