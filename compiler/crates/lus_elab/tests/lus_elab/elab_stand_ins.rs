//! The grammar of `lang.md` 2.1 on the elaborator: the forms it reads as the
//! grammar before them did, each with its error and never a panic.

use crate::elab_lib;
use elab_lib::main;

/// The code and the `what` of every error of a run, in order.
fn owed(text: &str) -> Vec<(String, String)> {
    let out = main(text);
    out.diagnostics
        .iter()
        .map(|diag| {
            let by = elab_lib::field(diag, "what").join(",");
            (diag.code.to_string(), by)
        })
        .collect()
}

fn one(code: &str, by: &str) -> Vec<(String, String)> {
    vec![(code.to_string(), by.to_string())]
}

#[test]
fn a_constant_type_away_from_the_head_of_a_binder_is_a_prefix_out_of_place() {
    // `constant T` stands at the head of a binder's type or of a result
    // (`lang.md` 2.15).
    assert_eq!(
        owed("public Fixed = constant Natural;\n"),
        one("LUS2018", "")
    );
}

#[test]
fn a_deref_is_a_field_that_no_type_has_yet() {
    assert_eq!(
        owed("public f = function (x: Natural) -> Natural { x.dereference };\n"),
        one("LUS2011", "")
    );
}

#[test]
fn a_write_to_a_local_is_read_as_a_binding_of_the_name() {
    assert_eq!(
        owed("public f = function (x: Natural) -> Natural { mutable x = x; x };\n"),
        Vec::new()
    );
}

#[test]
fn a_key_and_a_default_are_elaborated() {
    assert_eq!(
        owed("public f = function (n: constant Natural) -> Natural { n };\n"),
        Vec::new()
    );
    assert_eq!(
        owed("public f = function (n: Natural = .zero) -> Natural { n };\n"),
        Vec::new()
    );
}

#[test]
fn an_index_of_what_is_no_array_is_refused() {
    let index = owed("public f = function (n: Natural) -> Natural { n[n] };\n");
    assert_eq!(index.len(), 1);
    assert_eq!(index[0].0, "LUS2011");
}

#[test]
fn self_outside_a_function_is_an_unknown_name() {
    assert_eq!(owed("public n: Natural = self;\n"), one("LUS1004", ""));
}

#[test]
fn a_path_whose_head_is_a_root_reaches_a_name_of_that_module() {
    let out = elab_lib::files(&[
        ("main.lus", "public n: Natural = std.extra.one;\n"),
        ("lib/extra.lus", "public one: Natural = .zero;\n"),
    ]);
    assert!(out.diagnostics.is_empty(), "{:?}", out.codes());
}

#[test]
fn a_module_bound_in_a_block_is_for_the_names_only() {
    // A binding of a module makes no term (`lang.md` 2.9).
    let out = elab_lib::files(&[
        (
            "main.lus",
            "public n: Natural = { m = std.extra; m.one };\n",
        ),
        ("lib/extra.lus", "public one: Natural = .zero;\n"),
    ]);
    assert!(out.diagnostics.is_empty(), "{:?}", out.messages());
}

#[test]
fn a_definition_named_like_a_root_hides_the_root() {
    // `std.first` is a field path on the definition `std`, not a module.
    assert_eq!(
        owed(
            "P = type { public Mk(first: Natural) };\nstd: P = .Mk(.zero);\nf = function (n: Natural) -> Natural { std.first };\n"
        ),
        Vec::new()
    );
}

#[test]
fn a_parameter_named_like_a_root_hides_the_root() {
    // The file is checked, and the path is a field path on the parameter.
    let out = main("f = function (std: Natural) -> Natural { std.foo };\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(
        out.messages(),
        vec!["this value has no field `foo`: its type is `Natural`"]
    );
}

#[test]
fn a_path_from_a_root_that_reaches_no_file_is_an_error_of_the_graph() {
    let session = elab_lib::session(&[("main.lus", "x = std.vecc.push;\n")]);
    let found: Vec<(String, String)> = session
        .diagnostics()
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect();
    assert_eq!(
        found,
        vec![("LUS1002".to_string(), "`std` has no `vecc`".to_string())]
    );
}

#[test]
fn a_mark_before_type_is_the_class_of_the_sort_and_the_binder_is_erased() {
    // `T` is erased whatever class it selects, so `x: linear T` is the one use.
    for text in [
        "public f = function (T: free Type, x: linear T) -> T { x };\n",
        "public f = function (T: free Type, x: T) -> T { x };\n",
    ] {
        let out = main(text);
        assert!(out.diagnostics.is_empty(), "{text}: {:?}", out.messages());
        assert!(out.passes.is_empty(), "{text}: {:?}", out.pass_codes());
    }
    let out = main("public f = function (T: free Type, x: linear T) -> T { x };\n");
    assert!(
        out.dump.contains("T: free Type, x: linear T) -> T"),
        "{}",
        out.dump
    );
}

/// `x: T` with `T: ghost Type` is of class `ghost`, and so is the result: the
/// definition is erased by the class of its result (`lang.md` 1.2).
#[test]
fn a_function_of_a_zero_type_is_erased_by_its_result() {
    let text = "public f = function (T: ghost Type = _, x: T) -> T { x };\n";
    let out = main(text);
    assert!(out.diagnostics.is_empty(), "{text}: {:?}", out.messages());
    assert!(out.passes.is_empty(), "{text}: {:?}", out.pass_codes());
}

#[test]
fn star_on_a_type_that_is_not_type_is_a_prefix_that_does_not_fit() {
    assert_eq!(
        owed("public f = function (x: free u64) -> u64 { x };\n"),
        one("LUS2018", "")
    );
    assert_eq!(
        owed("public f = function (T: Type, x: free T) -> T { x };\n"),
        one("LUS2018", "")
    );
    assert_eq!(
        owed("public T = type { public A(x: free Natural) };\n"),
        one("LUS2018", "")
    );
}

/// The errors of a run whose prelude declares `Unit` as a `type`, so that a
/// block or a function with no value has the `Unit` of the prelude.
fn with_unit(text: &str) -> Vec<(String, String)> {
    let session = elab_lib::session(&[
        ("lib/prelude.lus", "public Unit = type { public unit };\n"),
        ("main.lus", text),
    ]);
    assert!(session.diagnostics().is_empty());
    let run = lus_elab::top::elaborate(&session);
    run.diagnostics()
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect()
}

#[test]
fn a_block_with_a_tail_has_its_value() {
    assert_eq!(
        with_unit("f = function (u: Unit) -> Unit { v = u; v };\n"),
        Vec::new()
    );
}

#[test]
fn a_block_with_no_tail_is_unit() {
    assert_eq!(
        with_unit("f = function (u: Unit) -> Unit { v = u; };\n"),
        Vec::new()
    );
    assert_eq!(
        with_unit("P = type { public p };\nf = function (u: Unit) -> P { v = u; };\n"),
        vec![(
            "LUS2012".to_string(),
            "`P` is expected here: natural_sum an expression after the binding".to_string()
        )]
    );
}

#[test]
fn a_function_with_no_arrow_returns_unit() {
    assert_eq!(
        with_unit("f = function (u: Unit) { v = u; };\ng: Unit = f(.unit);\n"),
        Vec::new()
    );
    assert_eq!(
        with_unit("f = function (u: Unit) { };\ng: Unit = f(.unit);\n"),
        Vec::new()
    );
    assert_eq!(
        with_unit("P = type { public p };\nf = function (x: P) { x };\n"),
        vec![(
            "LUS2027".to_string(),
            "this is a `P`: natural_sum a `;`, or write `-> T` on the function".to_string()
        )]
    );
}

#[test]
fn a_block_with_no_value_needs_the_unit_of_the_prelude() {
    assert_eq!(
        owed("public f = function (n: Natural) { m = n; };\n"),
        one("LUS1004", "")
    );
}

#[test]
fn self_in_a_type_is_the_type_and_a_label_names_it() {
    assert_eq!(
        owed("public L = type (T: Type) { public nil, public cons(h: T, t: Self(T)) };\n"),
        Vec::new()
    );
    assert_eq!(
        owed("public L = type Lst (T: Type) { public nil, public cons(h: T, t: Lst(T)) };\n"),
        Vec::new()
    );
}

#[test]
fn self_type_outside_a_type_is_an_unknown_name() {
    let out = main("public f = function (n: Natural) -> Natural { Self };\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.messages(), vec!["`Self` is written outside a `type`"]);
}

#[test]
fn an_extern_is_read_by_its_type() {
    // Every declaration is an `external`: what exists at runtime is the class
    // of its type (`lang.md` 2.2).
    let out = main(
        "external a: free Type;\nexternal b: ghost Type;\nexternal c: linear Type;\nexternal e: Natural;\nexternal f: function (x: u64) -> u64;\nexternal g: ghost function (x: u64) -> u64;\n",
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.messages());
    let heads: Vec<&str> = out
        .dump
        .lines()
        .filter_map(|line| line.split_once(" : ").map(|(head, _)| head))
        .collect();
    assert_eq!(
        heads,
        vec![
            "external a",
            "external b",
            "external c",
            "external e",
            "external f",
            "external g"
        ]
    );
}

#[test]
fn a_module_bound_by_a_pattern_at_the_top_level_binds_its_names() {
    let out = elab_lib::files(&[
        (
            "main.lus",
            "(one, two = other) = std.extra;\npublic n: Natural = other;\n",
        ),
        (
            "lib/extra.lus",
            "public one: Natural = .zero;\npublic two: Natural = .zero;\n",
        ),
    ]);
    assert!(out.diagnostics.is_empty(), "{:?}", out.messages());
}
