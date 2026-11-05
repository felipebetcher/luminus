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
        "Flag = type { On, Off };\n\
         ping: function (f: Flag) -> Natural;\n\
         pong = function (f: Flag) -> Natural { ping(f) };\n\
         ping = function (f: Flag) -> Natural { xs: List(Natural) = [pong(f)]; .Zero };\n",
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
    let dump = accepted(
        "public h = function (x: u64) -> u64 {\n\
         \x20   Box = type { Box(inner: u64, same: inner == x) };\n\
         \x20   b: Box = .Box(inner = x, same = .Reflexivity);\n\
         \x20   b.inner\n\
         };\n",
    );
    assert!(dump.contains("Box: Type = Box(x)"), "{dump}");
}

// ---- the top level ---------------------------------------------------------------

/// What `open` gives is a token, so a call of it is no term, and nothing of
/// the value of a top-level definition runs: the call is LUS4021 there,
/// nested in a call or bound by a statement of a block (`lang.md` 2.2).
#[test]
fn a_call_that_is_no_term_at_the_top_level_is_refused() {
    const HANDLES: &str = "public external Handle: tracked Type;\n\
                           public external open: function (x: u64) -> Handle;\n\
                           public external close: function (h: Handle) -> u64;\n";
    for value in ["close(h = open(x = 1))", "{ h = open(x = 1); close(h) }"] {
        let text = refused(
            &["LUS4021"],
            &format!("{HANDLES}public top: u64 = {value};\n"),
        );
        assert!(
            text.contains("= where: the value of a top-level definition"),
            "{text}"
        );
    }
    // The same calls in a function run, and pass.
    accepted(&format!(
        "{HANDLES}public f = function (y: u64) -> u64 {{ close(h = open(x = y)) }};\n"
    ));
}

// ---- termination ---------------------------------------------------------------

/// A measure is inferred for one function or one loop, and not across a
/// cycle of forward declarations: the cycle writes its fuel, and the note
/// says how (`lang.md` 2.14). The same recursion through `self` infers it.
#[test]
fn a_cycle_of_forward_declarations_writes_its_fuel() {
    let text = refused(
        &["LUS5001"],
        "down: function (n: u64) -> u64;\n\
         up = function (n: u64) -> u64 {\n\
         \x20   match n == 0 { .Yes { 0 } .No { down(n = n - 1) } }\n\
         };\n\
         down = function (n: u64) -> u64 {\n\
         \x20   match n == 0 { .Yes { 0 } .No { up(n = n - 1) } }\n\
         };\n",
    );
    assert!(
        text.contains("a cycle of forward declarations writes its fuel"),
        "{text}"
    );
    accepted(
        "down: function (n: u64, fuel: Acc(NaturalLess, n) = wf_nat()) -> u64;\n\
         up = function (n: u64, fuel: Acc(NaturalLess, n) = wf_nat()) -> u64 {\n\
         \x20   match n == 0 { .Yes { 0 } .No { down(n = n - 1, fuel = fuel.below(_)) } }\n\
         };\n\
         down = function (n: u64, fuel: Acc(NaturalLess, n) = wf_nat()) -> u64 {\n\
         \x20   match n == 0 { .Yes { 0 } .No { up(n = n - 1, fuel = fuel.below(_)) } }\n\
         };\n\
         start = function (n: u64) -> u64 { up(n) };\n",
    );
    accepted(
        "up = function (n: u64) -> u64 {\n\
         \x20   match n == 0 { .Yes { 0 } .No { self(n = n - 1) } }\n\
         };\n",
    );
}

// ---- `as` --------------------------------------------------------------------

/// A path on the name of an `as` reads that field of the value the name
/// holds, on a tuple pattern and on a constructor pattern (`lang.md` 2.6).
#[test]
fn a_path_on_the_name_of_an_as_reads_the_field() {
    let dump = accepted(
        "g = function (p: (a: u64, b: u64)) -> u64 {\n\
         \x20   (a = x, b = y) as whole = p;\n\
         \x20   whole.a\n\
         };\n",
    );
    assert!(dump.contains("=> x, }"), "{dump}");
    let dump = accepted(
        "P = type { P(a: u64, b: u64) };\n\
         g = function (p: P) -> u64 { .P(a = x, b = y) as whole = p; whole.b };\n",
    );
    assert!(dump.contains("=> y, }"), "{dump}");
}

// ---- `main` ------------------------------------------------------------------

/// Nothing calls `main`, itself included: a call would hold the tokens `main`
/// starts with a second time (`lang.md` 4.2).
#[test]
fn a_call_of_main_is_refused() {
    let text = refused(
        &["LUS2041"],
        "main: function (host: Host(.Nil)) -> (host: Host(_));\n\
         again = function (host: Host(.Nil)) -> (host: Host(_)) { main(); };\n\
         main = function (host: Host(.Nil)) -> (host: Host(_)) { };\n",
    );
    assert!(text.contains("nothing calls `main`"), "{text}");
    refused(
        &["LUS2041"],
        "main = function (host: Host(.Nil)) -> (host: Host(_)) { self(); };\n",
    );
}

/// A name of `main` as a value could be called by what it is given to, so
/// nothing names it but its definition (`lang.md` 4.2).
#[test]
fn main_named_as_a_value_is_refused() {
    refused(
        &["LUS2041"],
        "main = function (host: Host(.Nil)) -> (host: Host(_)) { };\n\
         start: function (host: Host(.Nil)) -> (host: Host(_)) = main;\n",
    );
}
