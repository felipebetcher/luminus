//! The grammar of `lang.md` 2.1 on the elaborator: the forms it reads as the
//! grammar before them did, and the forms it does not elaborate yet, each of
//! which is LUS9001 with the name of what it waits for and never a panic.

mod elab_lib;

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
fn a_lend_is_no_value_of_its_content() {
    // `ref x` is a reader of the cell of `x`, never a `Nat` (`lang.md` 4.6).
    assert_eq!(
        owed("pub f = function (x: Nat) -> Nat { ref x };\n"),
        one("LUS2001", "")
    );
}

#[test]
fn a_lend_type_of_a_type_is_the_lend_a_parameter_takes() {
    assert_eq!(
        owed("pub f = function (x: Ref Nat) -> Nat { .zero };\n"),
        one("LUS9001", "a lend in a library with no `Place`")
    );
    assert_eq!(
        owed("pub f = function (x: Mut Nat -> Nat) -> Nat { .zero };\n"),
        one("LUS9001", "a lend in a library with no `Place`")
    );
}

#[test]
fn a_constant_type_away_from_the_head_of_a_binder_is_a_prefix_out_of_place() {
    // `const T` stands at the head of a binder's type or of a result
    // (`lang.md` 2.15).
    assert_eq!(owed("pub Fixed = Const Nat;\n"), one("LUS2018", ""));
    assert_eq!(owed("pub Fixed = const Nat;\n"), one("LUS2018", ""));
}

#[test]
fn a_deref_is_a_field_that_no_type_has_yet() {
    assert_eq!(
        owed("pub f = function (x: Nat) -> Nat { x.deref };\n"),
        one("LUS2011", "")
    );
}

#[test]
fn a_write_to_a_local_is_read_as_a_binding_of_the_name() {
    assert_eq!(
        owed("pub f = function (x: Nat) -> Nat { mut x = x; x };\n"),
        Vec::new()
    );
}

#[test]
fn a_mark_before_type_declares_its_class() {
    assert_eq!(owed("pub T = * type { pub A };\n"), Vec::new());
}

#[test]
fn a_mark_at_the_head_of_a_binder_is_its_mark() {
    assert_eq!(
        owed("pub f = function (k: 0 Nat, m: Nat) -> Nat { m };\n"),
        Vec::new()
    );
}

#[test]
fn a_key_and_a_default_are_elaborated() {
    assert_eq!(
        owed("pub f = function (n: Const Nat) -> Nat { n };\n"),
        Vec::new()
    );
    assert_eq!(
        owed("pub f = function (n: Nat = .zero) -> Nat { n };\n"),
        Vec::new()
    );
}

#[test]
fn const_as_an_expression_is_elaborated() {
    // A `Nat` is the checker's already, so the `const` says nothing
    // (`lang.md` 2.15).
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { const n };\n"),
        one("LUS2018", "")
    );
}

#[test]
fn an_index_of_what_is_no_array_is_refused_and_a_list_is_not_elaborated_yet() {
    let index = owed("pub f = function (n: Nat) -> Nat { n[n] };\n");
    assert_eq!(index.len(), 1);
    assert_eq!(index[0].0, "LUS2011");
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { [n; n] };\n"),
        one("LUS9001", "a list or an array")
    );
}

#[test]
fn as_on_a_pattern_names_the_whole_value() {
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { match n { .succ(p) as m { m } .zero { n } } };\n"),
        Vec::new()
    );
}

#[test]
fn a_field_that_names_an_earlier_field_is_elaborated() {
    assert_eq!(owed("pub P = (a: Type, b: a);\n"), Vec::new());
}

#[test]
fn a_loop_that_is_not_unbounded_is_elaborated() {
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { loop (i: Nat = n) { i } };\n"),
        Vec::new()
    );
}

#[test]
fn a_constructor_is_found_in_the_type_the_place_asks_for() {
    assert_eq!(owed("pub two: Nat = .succ(.succ(.zero));\n"), Vec::new());
}

#[test]
fn a_constructor_the_type_does_not_have_is_unknown() {
    assert_eq!(owed("pub two: Nat = .none;\n"), one("LUS2024", ""));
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
fn a_module_bound_in_a_block_is_for_the_names_only() {
    // A binding of a module makes no term (`lang.md` 2.9).
    let out = elab_lib::files(&[
        ("main.lus", "pub n: Nat = { m = std.extra; m.one };\n"),
        ("lib/extra.lus", "pub one: Nat = .zero;\n"),
    ]);
    assert!(out.diagnostics.is_empty(), "{:?}", out.messages());
}

#[test]
fn a_definition_named_like_a_root_hides_the_root() {
    // `std.first` is a field path on the definition `std`, not a module.
    assert_eq!(
        owed(
            "P = type { pub Mk(first: Nat) };\nstd: P = .Mk(.zero);\nf = function (n: Nat) -> Nat { std.first };\n"
        ),
        Vec::new()
    );
}

#[test]
fn a_parameter_named_like_a_root_hides_the_root() {
    // The file is checked, and the path is a field path on the parameter.
    let out = main("f = function (std: Nat) -> Nat { std.foo };\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(
        out.messages(),
        vec!["this value has no field `foo`: its type is `Nat`"]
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
    // `T` is erased whatever class it selects, so `x: 1 T` is the one use.
    for text in [
        "pub f = function (T: * Type, x: 1 T) -> T { x };\n",
        "pub f = function (T: * Type, x: T) -> T { x };\n",
    ] {
        let out = main(text);
        assert!(out.diagnostics.is_empty(), "{text}: {:?}", out.messages());
        assert!(out.passes.is_empty(), "{text}: {:?}", out.pass_codes());
    }
    let out = main("pub f = function (T: * Type, x: 1 T) -> T { x };\n");
    assert!(out.dump.contains("T: * Type, x: 1 T) -> T"), "{}", out.dump);
}

/// `x: T` with `T: 0 Type` is of class `0`, and so is the result: the
/// definition is erased by the class of its result (`lang.md` 1.2).
#[test]
fn a_function_of_a_zero_type_is_erased_by_its_result() {
    let text = "pub f = function (T: 0 Type, x: T) -> T { x };\n";
    let out = main(text);
    assert!(out.diagnostics.is_empty(), "{text}: {:?}", out.messages());
    assert!(out.passes.is_empty(), "{text}: {:?}", out.pass_codes());
}

#[test]
fn star_on_a_type_that_is_not_type_is_a_prefix_that_does_not_fit() {
    assert_eq!(
        owed("pub f = function (x: * u64) -> u64 { x };\n"),
        one("LUS2018", "")
    );
    assert_eq!(
        owed("pub f = function (T: Type, x: * T) -> T { x };\n"),
        one("LUS2018", "")
    );
    assert_eq!(
        owed("pub T = type { pub A(x: * Nat) };\n"),
        one("LUS2018", "")
    );
}

#[test]
fn a_not_implemented_error_says_what_it_is_once() {
    let out = main("pub f = function (x: Ref Nat) -> Nat { .zero };\n");
    assert_eq!(out.messages(), vec!["a lend in a library with no `Place`"]);
}

/// The errors of a run whose prelude declares `Unit` as a `type`, so that a
/// block or a function with no value has the `Unit` of the prelude.
fn with_unit(text: &str) -> Vec<(String, String)> {
    let session = elab_lib::session(&[
        ("lib/prelude.lus", "pub Unit = type { pub unit };\n"),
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
        with_unit("P = type { pub p };\nf = function (u: Unit) -> P { v = u; };\n"),
        vec![(
            "LUS2012".to_string(),
            "`P` is expected here: add an expression after the binding".to_string()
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
        with_unit("P = type { pub p };\nf = function (x: P) { x };\n"),
        vec![(
            "LUS2027".to_string(),
            "this is a `P`: add a `;`, or write `-> T` on the function".to_string()
        )]
    );
}

#[test]
fn a_block_with_no_value_needs_the_unit_of_the_prelude() {
    assert_eq!(
        owed("pub f = function (n: Nat) { m = n; };\n"),
        one("LUS1004", "")
    );
}

#[test]
fn self_in_a_type_is_the_type_and_a_label_names_it() {
    assert_eq!(
        owed("pub L = type (T: Type) { pub nil, pub cons(h: T, t: Self(T)) };\n"),
        Vec::new()
    );
    assert_eq!(
        owed("pub L = type Lst (T: Type) { pub nil, pub cons(h: T, t: Lst(T)) };\n"),
        Vec::new()
    );
}

#[test]
fn self_type_outside_a_type_is_an_unknown_name() {
    let out = main("pub f = function (n: Nat) -> Nat { Self };\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.messages(), vec!["`Self` is written outside a `type`"]);
}

#[test]
fn an_extern_is_read_by_its_type() {
    // Every declaration is an `extern`: what exists at runtime is the class
    // of its type (`lang.md` 2.2).
    let out = main(
        "extern a: * Type;\nextern b: 0 Type;\nextern c: 1 Type;\nextern e: u64;\nextern f: function (x: u64) -> u64;\nextern g: 0 function (x: u64) -> u64;\n",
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
            "extern a", "extern b", "extern c", "extern e", "extern f", "extern g"
        ]
    );
}

#[test]
fn a_module_bound_by_a_pattern_at_the_top_level_binds_its_names() {
    let out = elab_lib::files(&[
        (
            "main.lus",
            "(one, two = other) = std.extra;\npub n: Nat = other;\n",
        ),
        (
            "lib/extra.lus",
            "pub one: Nat = .zero;\npub two: Nat = .zero;\n",
        ),
    ]);
    assert!(out.diagnostics.is_empty(), "{:?}", out.messages());
}

#[test]
fn a_constructor_with_no_expected_type_has_nothing_to_give_its_type() {
    let out = main("pub a = .zero;\n");
    assert_eq!(out.codes(), vec!["LUS2025"]);
}

#[test]
fn a_bare_name_in_a_pattern_is_a_variable() {
    // `zero` is a constructor of `Nat`, and a bare name still binds.
    assert_eq!(
        owed("pub f = function (n: Nat) -> Nat { match n { zero { zero } } };\n"),
        Vec::new()
    );
}
