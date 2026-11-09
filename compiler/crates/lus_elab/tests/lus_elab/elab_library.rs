//! Small programs over the library of `std/`, each about one rule of
//! `lang.md`, run through the elaborator, the passes over the core and the
//! kernel.

use crate::std_lib;
use std_lib::run;

/// Every pass and the kernel accept the program.
fn accepted(text: &str) -> String {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(
        out.kernel,
        Vec::<String>::new(),
        "{:?}\n{}",
        out.kernel,
        out.dump
    );
    out.dump
}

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
        &lus_testkit::program!("a_term_inside_a_list_is_shown_under_the_names_around_it"),
    );
    assert!(text.contains("= argument: f\n"), "{text}");
}

// ---- a `type` in a block ----------------------------------------------------------

/// A `type` in a body that mentions a parameter of the function takes it as a
/// parameter of its former, and the binding is the former at that parameter:
/// a value of it is built, checked and read, and the kernel agrees
/// (`lang.md` 2.4).
#[test]
fn a_type_in_a_body_over_a_parameter_is_built_and_used() {
    let dump = accepted(&lus_testkit::program!(
        "a_type_in_a_body_over_a_parameter_is_built_and_used"
    ));
    assert!(dump.contains("Box: Type = Box(x)"), "{dump}");
}

// ---- the top level ---------------------------------------------------------------

/// What `open` gives is a token, so a call of it is no term, and nothing of
/// the value of a top-level definition runs: the call is LUS4021 there,
/// nested in a call or bound by a statement of a block (`lang.md` 2.2).
#[test]
fn a_call_that_is_no_term_at_the_top_level_is_refused() {
    for case in 1..=2 {
        let text = refused(
            &["LUS4021"],
            &lus_testkit::program!(&format!(
                "a_call_that_is_no_term_at_the_top_level_is_refused_case_{case}"
            )),
        );
        assert!(
            text.contains("= where: the value of a top-level definition"),
            "{text}"
        );
    }
    // The same calls in a function run, and pass.
    accepted(&lus_testkit::program!(
        "a_call_that_is_no_term_at_the_top_level_is_refused"
    ));
}

// ---- termination ---------------------------------------------------------------

/// A measure is inferred across a cycle of forward declarations too: one
/// for each function, in an order that goes down at every call of the cycle
/// (`lang.md` 2.14). A written fuel and the same recursion through `self`
/// pass as well. A cycle where no measure goes down writes its fuel, and the
/// note says how.
#[test]
fn a_cycle_of_forward_declarations_finds_its_measure() {
    accepted(&lus_testkit::program!(
        "a_cycle_of_forward_declarations_finds_its_measure"
    ));
    accepted(&lus_testkit::program!(
        "a_cycle_of_forward_declarations_finds_its_measure_2"
    ));
    accepted(&lus_testkit::program!(
        "a_cycle_of_forward_declarations_finds_its_measure_3"
    ));
    let text = refused(
        &["LUS5001"],
        &lus_testkit::program!("a_cycle_of_forward_declarations_finds_its_measure_4"),
    );
    assert!(
        text.contains(
            "no order of the measures of lang.md 2.14 goes down at every call of this cycle"
        ),
        "{text}"
    );
}

// ---- `as` --------------------------------------------------------------------

/// A path on the name of an `as` reads that field of the value the name
/// holds, on a tuple pattern and on a constructor pattern (`lang.md` 2.6).
#[test]
fn a_path_on_the_name_of_an_as_reads_the_field() {
    let dump = accepted(&lus_testkit::program!(
        "a_path_on_the_name_of_an_as_reads_the_field"
    ));
    assert!(dump.contains("=> x, }"), "{dump}");
    let dump = accepted(&lus_testkit::program!(
        "a_path_on_the_name_of_an_as_reads_the_field_2"
    ));
    assert!(dump.contains("=> y, }"), "{dump}");
}

// ---- `main` ------------------------------------------------------------------

/// Nothing calls `main`, itself included: a call would hold the tokens `main`
/// starts with a second time (`lang.md` 4.2).
#[test]
fn a_call_of_main_is_refused() {
    let text = refused(
        &["LUS2041"],
        &lus_testkit::program!("a_call_of_main_is_refused"),
    );
    assert!(text.contains("nothing calls `main`"), "{text}");
    refused(
        &["LUS2041"],
        &lus_testkit::program!("a_call_of_main_is_refused_2"),
    );
}

/// A name of `main` as a value could be called by what it is given to, so
/// nothing names it but its definition (`lang.md` 4.2).
#[test]
fn main_named_as_a_value_is_refused() {
    refused(
        &["LUS2041"],
        &lus_testkit::program!("main_named_as_a_value_is_refused"),
    );
}
