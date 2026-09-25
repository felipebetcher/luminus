//! The grammar of `lang.md` 2.1 on the elaborator: the forms it reads as the
//! grammar before them did, and the forms it does not elaborate yet, each of
//! which is LUS9001 with the name of what it waits for and never a panic.

mod elab_lib;

use elab_lib::main;

/// The code and the `owed_by` of every error of a run, in order.
fn owed(text: &str) -> Vec<(String, String)> {
    let out = main(text);
    out.diagnostics
        .iter()
        .map(|diag| {
            let by = elab_lib::field(diag, "owed_by").join(",");
            (diag.code.to_string(), by)
        })
        .collect()
}

fn one(code: &str, by: &str) -> Vec<(String, String)> {
    vec![(code.to_string(), by.to_string())]
}

#[test]
fn a_lend_is_not_elaborated_yet() {
    assert_eq!(
        owed("pub f = function (x: Nat) -> Nat { ref x };\n"),
        one("LUS9001", "ME1b")
    );
}

#[test]
fn a_mark_that_is_not_the_prefix_of_a_binder_is_not_elaborated_yet() {
    assert_eq!(owed("pub T = * type { pub A };\n"), one("LUS9001", "E1a"));
}

#[test]
fn a_mark_at_the_head_of_a_binder_is_its_mark() {
    assert_eq!(
        owed("pub f = function (k: 0 Nat, m: Nat) -> Nat { m };\n"),
        Vec::new()
    );
}

#[test]
fn a_key_and_a_default_are_not_elaborated_yet() {
    assert_eq!(
        owed("pub f = function (n: const Nat) -> Nat { n };\n"),
        one("LUS9001", "E1a")
    );
    assert_eq!(
        owed("pub f = function (n: Nat = zero) -> Nat { n };\n"),
        one("LUS9001", "E1a")
    );
}

#[test]
fn const_as_an_expression_is_not_elaborated_yet() {
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { const n };\n"),
        one("LUS9001", "E5")
    );
}

#[test]
fn an_index_a_list_and_an_array_are_not_elaborated_yet() {
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { n[n] };\n"),
        one("LUS9001", "ME1a")
    );
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { [n; n] };\n"),
        one("LUS9001", "ME1a")
    );
}

#[test]
fn as_on_a_pattern_is_not_elaborated_yet() {
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { match n { .succ(p) as m { m } _ { n } } };\n"),
        one("LUS9001", "E3a")
    );
}

#[test]
fn a_field_that_names_an_earlier_field_is_not_elaborated_yet() {
    assert_eq!(owed("pub P = (a: Type, b: a);\n"), one("LUS9001", "E1b"));
}

#[test]
fn a_loop_that_is_not_unbounded_waits_for_its_measure() {
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { loop (i: Nat = n) { i } };\n"),
        one("LUS9001", "E4")
    );
}

#[test]
fn a_constructor_is_found_in_the_type_the_place_asks_for() {
    assert_eq!(owed("pub two: Nat = .succ(.succ(.zero));\n"), Vec::new());
}

#[test]
fn a_constructor_the_type_does_not_have_is_a_mismatch() {
    assert_eq!(owed("pub two: Nat = .none;\n"), one("LUS2001", ""));
}

#[test]
fn self_is_the_function_it_is_written_in() {
    assert_eq!(
        owed(
            "pub f = function (n: Nat) -> Nat {\n    match n { .zero { n } .succ(p) { self(p) } }\n};\n"
        ),
        Vec::new()
    );
}

#[test]
fn self_outside_a_function_is_an_unknown_name() {
    assert_eq!(owed("pub n: Nat = self;\n"), one("LUS1004", ""));
}

#[test]
fn a_path_whose_head_is_a_root_reaches_a_name_of_that_module() {
    let out = elab_lib::files(&[
        ("main.lus", "pub n: Nat = std.extra.one;\n"),
        ("lib/extra.lus", "pub one: Nat = .zero;\n"),
    ]);
    assert!(out.diagnostics.is_empty(), "{:?}", out.codes());
}

#[test]
fn a_path_that_names_a_whole_module_waits_for_modules_as_values() {
    let out = elab_lib::files(&[
        ("main.lus", "pub n: Nat = { m = std.extra; .zero };\n"),
        ("lib/extra.lus", "pub one: Nat = .zero;\n"),
    ]);
    let found: Vec<Vec<String>> = out
        .diagnostics
        .iter()
        .map(|diag| elab_lib::field(diag, "owed_by"))
        .collect();
    assert_eq!(out.codes(), vec!["LUS9001"]);
    assert_eq!(found, vec![vec!["M1".to_string()]]);
}

#[test]
fn a_bare_name_in_a_pattern_is_a_variable() {
    // `zero` is a constructor of `Nat`, and a bare name still binds.
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { match n { zero { zero } } };\n"),
        Vec::new()
    );
}
