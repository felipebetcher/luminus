//! Rebinding by path and the record it opens (`lang.md` 2.10).
//!
//! The prelude is written as the source writes it, so that the `type`
//! definitions and the tuple types the tests need are the ones a program
//! would declare. `Vec` is the smallest record with a field that depends on
//! another: `ok` ties `len` to the parameter `n`, so replacing `len` alone
//! makes a whole read fail and replacing both makes the whole come back at
//! another parameter.

mod elab_lib;

use lus_diag::diagnostic::Diagnostic;
use lus_elab::{dump, top};

/// The prelude every test of this file reads. `Nat` is declared `*`, so that
/// the fields of the records are runtime values, as the scalars of a program
/// are (`lang.md` 2.4).
const PRELUDE: &str = "\
pub Nat = * type { pub Zero, pub Succ(pred: Self) };

pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };

pub Option = type (T: * Type) { pub None, pub Some(value: T) };

pub Bag = type (T: * Type) { pub Bag(size: Nat) };

pub Vec = type (T: * Type, n: Nat) {
    pub Vec(len: Nat, items: Bag(T), ok: Eq(len, n)),
};

pub Box = type (T: * Type, n: Nat) { pub Box(inner: Vec(T, n), tag: Nat) };

pub Two = * type { pub One, pub Two };

pub Pair = type (A: * Type, B: * Type) { pub Both(left: A, right: B) };

pub Outer = type { pub Outer(inner: Pair(Two, Two), tail: Two) };

pub Holder = type { pub Holder(inner: (first: Nat, second: Nat), tag: Nat) };

pub extern four: Nat;
pub extern five: Nat;
pub extern four_is_four: Eq(four, four);
pub extern a_bag: Bag(Nat);
pub extern pair: function () -> (first: Nat, second: Nat);
pub extern maybe: function () -> Option(Nat);
";

/// What one run left: the errors and the dump of `main.lus`.
struct Out {
    /// The errors, in the order the run reports them.
    diagnostics: Vec<Diagnostic>,
    /// What `lus dump core` writes for `main.lus`.
    dump: String,
}

impl Out {
    /// The code of each error, in order.
    fn codes(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect()
    }

    /// The only error of the run.
    fn only(&self) -> &Diagnostic {
        assert_eq!(
            self.diagnostics.len(),
            1,
            "expected one error, found {:?}",
            self.codes()
        );
        match self.diagnostics.first() {
            Some(diagnostic) => diagnostic,
            // The assertion above is what fails first.
            None => unreachable!(),
        }
    }

    /// One data field of the only error, as text.
    fn field(&self, key: &str) -> Vec<String> {
        elab_lib::field(self.only(), key)
    }

    /// The body of the one definition of `main.lus`, without its declared
    /// type and its roles, so that a test reads only the term it is about.
    fn body(&self) -> String {
        self.dump
            .lines()
            .filter(|line| line.contains(" = "))
            .collect::<Vec<_>>()
            .join("\n")
    }
}

/// `main.lus` with the prelude of this file.
fn main(text: &str) -> Out {
    let session = elab_lib::session(&[("lib/prelude.lus", PRELUDE), ("main.lus", text)]);
    let phase_one: Vec<(String, String)> = session
        .diagnostics()
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    Out {
        diagnostics: run.diagnostics().to_vec(),
        dump,
    }
}

/// A function of one `Vec(Nat, 3)` whose body is the given statements.
fn over_vec(result: &str, body: &str) -> Out {
    main(&format!(
        "go = function (v: Vec(Nat, 3)) -> {result} {{\n{body}\n}};\n"
    ))
}

/// A function of one tuple whose body is the given statements.
fn over_tuple(result: &str, body: &str) -> Out {
    main(&format!(
        "go = function (p: (first: Nat, second: Nat)) -> {result} {{\n{body}\n}};\n"
    ))
}

/// A function of one `Box(Nat, 3)` whose body is the given statements.
fn over_box(result: &str, body: &str) -> Out {
    main(&format!(
        "go = function (b: Box(Nat, 3)) -> {result} {{\n{body}\n}};\n"
    ))
}

// ---- the statement ----------------------------------------------------------

#[test]
#[ignore = "waits for its program respelled"]
fn a_rebind_binds_the_value_and_the_field_reads_it() {
    let out = over_vec("Nat", "    v.len = four;\n    v.len");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: Vec(Nat, 3)) { { _: Nat = four; _; }; }"
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_field_that_was_not_rebound_is_still_the_projection() {
    let out = over_vec("Bag(Nat)", "    v.len = four;\n    v.items");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: Vec(Nat, 3)) { { _: Nat = four; v.items; }; }"
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_second_rebind_of_one_field_hides_the_first() {
    let out = over_vec("Nat", "    v.len = four;\n    v.len = five;\n    v.len");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: Vec(Nat, 3)) { { _: Nat = four; { _'1: Nat = five; _'1; }; }; }"
    );
}

// ---- reading the record whole -----------------------------------------------

#[test]
#[ignore = "waits for its program respelled"]
fn two_fields_that_depend_on_each_other_are_replaced_one_after_the_other() {
    // `ok` ties `len` to the parameter, so the whole comes back at the
    // parameter the new `ok` names (`lang.md` 2.10).
    let out = over_vec(
        "Vec(Nat, four)",
        "    v.len = four;\n    v.ok = four_is_four;\n    v",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: Vec(Nat, 3)) { { _: Nat = four; { _'1: Eq(Nat, four, four) = four_is_four; Vec(Nat, four, _, v.items, _'1); }; }; }"
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn one_field_of_a_pair_that_depends_on_the_other_does_not_fit() {
    let out = over_vec("Vec(Nat, 3)", "    v.len = four;\n    v");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
    assert_eq!(out.field("path"), vec!["v.ok".to_string()]);
}

#[test]
fn a_whole_read_with_nothing_rebound_is_the_variable() {
    let out = over_vec("Vec(Nat, 3)", "    v");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.body(), "go = function (v: Vec(Nat, 3)) { v; }");
}

// ---- a tuple ----------------------------------------------------------------

#[test]
#[ignore = "waits for its program respelled"]
fn a_tuple_read_whole_in_check_is_the_tuple_of_its_fields_now() {
    let out = over_tuple("(first: Nat, second: Nat)", "    p.first = four;\n    p");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (p: (first: Nat, second: Nat)) { { _: Nat = four; (_, p.second); }; }"
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_tuple_read_whole_in_infer_takes_its_type_from_nowhere() {
    // A binding with no declared type infers its value, and a tuple has no
    // type of its own (`lang.md` 2.13).
    let out = over_tuple(
        "(first: Nat, second: Nat)",
        "    p.first = four;\n    q = p;\n    q",
    );
    assert_eq!(out.codes(), vec!["LUS2002".to_string()]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used".to_string()]
    );
}

// ---- a path as the pattern of a binding -------------------------------------

#[test]
#[ignore = "waits for its program respelled"]
fn a_path_that_is_the_whole_pattern_of_a_binding_with_an_else_is_a_catch_all() {
    // A catch-all leaves no constructor for the `else`, which is what a name
    // there gives too (`lang.md` 2.6).
    let path = over_vec(
        "Nat",
        "    v.len = four else {\n        .Zero { four }\n    };\n    v.len",
    );
    let name = over_vec(
        "Nat",
        "    x = four else {\n        .Zero { four }\n    };\n    x",
    );
    assert_eq!(path.codes(), name.codes());
    assert_eq!(path.codes(), vec!["LUS2003".to_string()]);
}

// ---- what a scope keeps -----------------------------------------------------

#[test]
#[ignore = "waits for its program respelled"]
fn a_rebind_inside_a_branch_is_gone_after_the_match() {
    let out = over_vec(
        "Nat",
        "    n = match four {\n        .Zero { four }\n        .Succ(pred = k) {\n            v.len = k;\n            v.len\n        }\n    };\n    v.len",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // Outside the branch the field is the projection it always was.
    assert!(out.body().ends_with("v.len; }; }"), "{}", out.body());
}

// ---- a nested path ----------------------------------------------------------

#[test]
#[ignore = "waits for its program respelled"]
fn a_nested_rebind_is_read_at_each_depth() {
    let out = over_box("Nat", "    b.inner.len = four;\n    b.inner.len");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (b: Box(Nat, 3)) { { _: Nat = four; _; }; }"
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_field_beside_a_nested_rebind_is_the_projection_of_the_projection() {
    let out = over_box("Bag(Nat)", "    b.inner.len = four;\n    b.inner.items");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (b: Box(Nat, 3)) { { _: Nat = four; b.inner.items; }; }"
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_nested_record_read_whole_is_put_together_again() {
    let out = over_box(
        "Vec(Nat, four)",
        "    b.inner.len = four;\n    b.inner.ok = four_is_four;\n    b.inner",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body()
            .contains("Vec(Nat, four, _, b.inner.items, _'1);"),
        "{}",
        out.body()
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn the_record_around_a_nested_rebind_is_put_together_again_too() {
    let out = over_box(
        "Box(Nat, four)",
        "    b.inner.len = four;\n    b.inner.ok = four_is_four;\n    b",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body()
            .contains("Box(Nat, four, Vec(Nat, four, _, b.inner.items, _'1), b.tag);"),
        "{}",
        out.body()
    );
}

// ---- the errors -------------------------------------------------------------

#[test]
#[ignore = "waits for its program respelled"]
fn a_field_that_does_not_exist_is_no_field() {
    let out = over_vec("Nat", "    v.width = four;\n    v.len");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("name"), vec!["width".to_string()]);
    assert_eq!(
        out.field("fields"),
        vec!["len".to_string(), "items".to_string(), "ok".to_string()]
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_local_that_is_no_record_has_no_field_to_rebind() {
    let out = main("go = function (n: Nat) -> Nat {\n    n.len = four;\n    n\n};\n");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("type"), vec!["Nat".to_string()]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_type_with_two_constructors_has_no_field_to_rebind() {
    let out =
        main("go = function (o: Option(Nat)) -> Option(Nat) {\n    o.value = four;\n    o\n};\n");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("name"), vec!["value".to_string()]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
#[ignore = "waits for its program respelled"]
fn the_head_of_a_path_has_to_be_a_variable_in_scope() {
    let out = over_vec("Nat", "    w.len = four;\n    v.len");
    assert_eq!(out.codes(), vec!["LUS1004".to_string()]);
    assert_eq!(out.field("name"), vec!["w".to_string()]);
    assert_eq!(out.field("closest"), vec!["v".to_string()]);
}

#[test]
fn a_path_is_the_pattern_of_a_binding_only() {
    // A branch and a field of a pattern take no path: a write through a path
    // is a binding of its own (`lang.md` 2.1).
    for body in [
        "    match four {\n        v.len { four }\n    }",
        "    (first = v.len) = pair();\n    v.len",
    ] {
        let session = elab_lib::session(&[
            ("lib/prelude.lus", PRELUDE),
            (
                "main.lus",
                &format!("go = function (v: Vec(Nat, 3)) -> Nat {{\n{body}\n}};\n"),
            ),
        ]);
        let messages: Vec<String> = session
            .diagnostics()
            .iter()
            .map(|diag| diag.message.clone())
            .collect();
        assert_eq!(messages.len(), 1, "{messages:?}");
        assert!(
            messages
                .iter()
                .all(|message| message.contains("a path is not a pattern")),
            "{messages:?}"
        );
    }
}

// ---- a scope that opens right after a rebind --------------------------------

/// A function of a `Pair(Two, Two)` and a `Two` whose body is the given
/// statements.
fn over_pair(result: &str, body: &str) -> Out {
    main(&format!(
        "go = function (p: Pair(Two, Two), t: Two) -> {result} {{\n{body}\n}};\n"
    ))
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_block_right_after_a_rebind_does_not_take_the_record_with_it() {
    // The record was opened at the depth this block starts at, so it belongs
    // to the scope the block stands in and not to the block.
    let out = over_pair("Two", "    p.left = t;\n    q = { t };\n    p.left");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().contains("p.left"), "{}", out.body());
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_match_right_after_a_rebind_does_not_take_the_record_with_it() {
    let out = over_pair(
        "Two",
        "    p.left = t;\n    q = match t {\n        .One { t }\n        .Two { t }\n    };\n    p.left",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().contains("p.left"), "{}", out.body());
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_whole_read_after_a_match_right_after_a_rebind_still_sees_the_rebind() {
    let out = over_pair(
        "Pair(Two, Two)",
        "    p.left = t;\n    q = match t {\n        .One { t }\n        .Two { t }\n    };\n    p",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("Both(Two, Two, _, p.right);"),
        "{}",
        out.body()
    );
}

// ---- a rebind inside a field that was replaced whole ------------------------

/// A function of an `Outer`, a `Pair(Two, Two)` and a `Two`.
fn over_outer(result: &str, body: &str) -> Out {
    main(&format!(
        "go = function (v: Outer, w: Pair(Two, Two), t: Two) -> {result} {{\n{body}\n}};\n"
    ))
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_rebind_inside_a_field_that_was_replaced_whole_is_read_at_that_field() {
    let out = over_outer(
        "Two",
        "    v.inner = w;\n    v.inner.left = t;\n    v.inner.left",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.body().ends_with("_'1; }; }; }"), "{}", out.body());
}

#[test]
#[ignore = "waits for its program respelled"]
fn that_field_read_whole_holds_the_rebind_of_the_field_inside_it() {
    let out = over_outer(
        "Pair(Two, Two)",
        "    v.inner = w;\n    v.inner.left = t;\n    v.inner",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("Both(Two, Two, _'1, _.right);"),
        "{}",
        out.body()
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn the_record_around_it_holds_the_rebind_of_the_field_inside_it_too() {
    let out = over_outer("Outer", "    v.inner = w;\n    v.inner.left = t;\n    v");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body()
            .contains("Outer(Both(Two, Two, _'1, _.right), v.tail);"),
        "{}",
        out.body()
    );
}

// ---- a tuple field read whole through a path --------------------------------

#[test]
#[ignore = "waits for its program respelled"]
fn a_tuple_field_read_whole_in_check_takes_the_type_of_its_place() {
    let out = main(
        "go = function (h: Holder) -> (first: Nat, second: Nat) {\n\
         \x20   h.inner.first = four;\n    h.inner\n};\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("(_, h.inner.second);"),
        "{}",
        out.body()
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_tuple_field_read_whole_in_infer_still_takes_its_type_from_nowhere() {
    let out = main(
        "go = function (h: Holder) -> (first: Nat, second: Nat) {\n\
         \x20   h.inner.first = four;\n    q = h.inner;\n    q\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS2002".to_string()]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used".to_string()]
    );
}

// ---- what an unreachable branch names ---------------------------------------

#[test]
#[ignore = "waits for its program respelled"]
fn an_unreachable_branch_after_a_path_names_the_whole_path() {
    let out = main(
        "go = function (p: Pair(Two, Two), o: Two) -> Two {\n\
         \x20   p.right = o else {\n        .One { o }\n    };\n    p.right\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS2003".to_string()]);
    assert_eq!(out.field("covered_by"), vec!["p.right".to_string()]);
}

#[test]
fn a_path_on_a_name_of_a_module_is_still_a_name_and_a_field() {
    // The head of the path is a module, so `std.prelude.a_bag` is a name and
    // the field is read off it.
    let out = main("size: Nat = std.prelude.a_bag.size;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.body(), "size = a_bag.size");
}
