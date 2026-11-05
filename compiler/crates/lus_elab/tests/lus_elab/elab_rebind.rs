//! Rebinding by path and the record it opens (`lang.md` 2.10).
//!
//! The prelude is written as the source writes it, so that the `type`
//! definitions and the tuple types the tests need are the ones a program
//! would declare. `ArrayList` is the smallest record with a field that depends on
//! another: `ok` ties `count` to the parameter `n`, so replacing `count` alone
//! makes a whole read fail and replacing both makes the whole come back at
//! another parameter.

use crate::elab_lib;
use lus_diag::diagnostic::Diagnostic;
use lus_elab::{dump, top};

/// The prelude every test of this file reads. `Natural` is declared `free`, so that
/// the fields of the records are runtime values, as the scalars of a program
/// are (`lang.md` 2.4).
const PRELUDE: &str = "\
public Natural = free type { public Zero, public Successor(predecessor: Self) };

public Equal = type (T: Type = _, left: T, right: T) { public Reflexivity: Self(left, left) };

public Option = type (T: free Type) { public None, public Some(value: T) };

public Bag = type (T: free Type) { public Bag(size: Natural) };

public ArrayList = type (T: free Type, n: Natural) {
    public ArrayList(count: Natural, items: Bag(T), ok: count == n),
};

public Box = type (T: free Type, n: Natural) { public Box(inner: ArrayList(T, n), tag: Natural) };

public Two = free type { public One, public Two };

public Pair = type (A: free Type, B: free Type) { public Both(left: A, right: B) };

public Outer = type { public Outer(inner: Pair(Two, Two), tail: Two) };

public Holder = type { public Holder(inner: (first: Natural, second: Natural), tag: Natural) };

public four: Natural = .Successor(predecessor = .Zero);
public five: Natural = .Successor(predecessor = four);
public external four_is_four: four == four;
public a_bag: Bag(Natural) = .Bag(size = four);
public external pair: function () -> (first: Natural, second: Natural);
public external maybe: function () -> Option(Natural);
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

/// A function of one `ArrayList(Natural, 3)` whose body is the given statements.
fn over_vec(result: &str, body: &str) -> Out {
    main(&format!(
        "go = function (v: ArrayList(Natural, 3)) -> {result} {{\n{body}\n}};\n"
    ))
}

/// A function of one tuple whose body is the given statements.
fn over_tuple(result: &str, body: &str) -> Out {
    main(&format!(
        "go = function (p: (first: Natural, second: Natural)) -> {result} {{\n{body}\n}};\n"
    ))
}

/// A function of one `Box(Natural, 3)` whose body is the given statements.
fn over_box(result: &str, body: &str) -> Out {
    main(&format!(
        "go = function (b: Box(Natural, 3)) -> {result} {{\n{body}\n}};\n"
    ))
}

// ---- the statement ----------------------------------------------------------

#[test]
fn a_rebind_binds_the_value_and_the_field_reads_it() {
    let out = over_vec("Natural", "    mutable v.count = four;\n    v.count");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: ArrayList(Natural, 3)) { { _: Natural = four; _; }; }"
    );
}

#[test]
fn a_field_that_was_not_rebound_is_still_the_projection() {
    let out = over_vec("Bag(Natural)", "    mutable v.count = four;\n    v.items");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: ArrayList(Natural, 3)) { { _: Natural = four; v.items; }; }"
    );
}

#[test]
fn a_second_rebind_of_one_field_hides_the_first() {
    let out = over_vec(
        "Natural",
        "    mutable v.count = four;\n    mutable v.count = five;\n    v.count",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: ArrayList(Natural, 3)) { { _: Natural = four; { _'1: Natural = five; _'1; }; }; }"
    );
}

// ---- reading the record whole -----------------------------------------------

#[test]
fn two_fields_that_depend_on_each_other_are_replaced_one_after_the_other() {
    // `ok` ties `count` to the parameter, so the whole comes back at the
    // parameter the new `ok` names (`lang.md` 2.10).
    let out = over_vec(
        "ArrayList(Natural, four)",
        "    mutable v.count = four;\n    mutable v.ok = four_is_four;\n    v",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: ArrayList(Natural, 3)) { { _: Natural = four; { _'1: Equal(Natural, four, four) = four_is_four; ArrayList(Natural, four, _, v.items, _'1); }; }; }"
    );
}

#[test]
fn one_field_of_a_pair_that_depends_on_the_other_does_not_fit() {
    let out = over_vec(
        "ArrayList(Natural, 3)",
        "    mutable v.count = four;\n    v",
    );
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
    assert_eq!(out.field("path"), vec!["v.ok".to_string()]);
}

#[test]
fn a_whole_read_with_nothing_rebound_is_the_variable() {
    let out = over_vec("ArrayList(Natural, 3)", "    v");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: ArrayList(Natural, 3)) { v; }"
    );
}

// ---- a tuple ----------------------------------------------------------------

#[test]
fn a_tuple_read_whole_in_check_is_the_tuple_of_its_fields_now() {
    let out = over_tuple(
        "(first: Natural, second: Natural)",
        "    mutable p.first = four;\n    p",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (p: (first: Natural, second: Natural)) { { _: Natural = four; (_, p.second); }; }"
    );
}

#[test]
fn a_tuple_read_whole_in_infer_takes_its_type_from_nowhere() {
    // A binding with no declared type infers its value, and a tuple has no
    // type of its own (`lang.md` 2.13).
    let out = over_tuple(
        "(first: Natural, second: Natural)",
        "    mutable p.first = four;\n    q = p;\n    q",
    );
    assert_eq!(out.codes(), vec!["LUS2002".to_string()]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used".to_string()]
    );
}

// ---- what a scope keeps -----------------------------------------------------

/// A write in a branch reaches the block after the `match` (`lang.md` 2.7):
/// after it the field holds what the branch that ran left, a field of the
/// tuple the `match` gives, and no longer the field of the parameter.
#[test]
fn a_write_inside_a_branch_reaches_the_block_after_the_match() {
    let out = over_box(
        "Natural",
        "    n = match four {\n        .Zero { four }\n        .Successor(predecessor = k) {\n            mutable b.tag = k;\n            b.tag\n        }\n    };\n    b.tag",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().ends_with("b.tag; }; }"), "{}", out.body());
}

// ---- a nested path ----------------------------------------------------------

#[test]
fn a_nested_rebind_is_read_at_each_depth() {
    let out = over_box(
        "Natural",
        "    mutable b.inner.count = four;\n    b.inner.count",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (b: Box(Natural, 3)) { { _: Natural = four; _; }; }"
    );
}

#[test]
fn a_field_beside_a_nested_rebind_is_the_projection_of_the_projection() {
    let out = over_box(
        "Bag(Natural)",
        "    mutable b.inner.count = four;\n    b.inner.items",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (b: Box(Natural, 3)) { { _: Natural = four; b.inner.items; }; }"
    );
}

#[test]
fn a_nested_record_read_whole_is_put_together_again() {
    let out = over_box(
        "ArrayList(Natural, four)",
        "    mutable b.inner.count = four;\n    mutable b.inner.ok = four_is_four;\n    b.inner",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body()
            .contains("ArrayList(Natural, four, _, b.inner.items, _'1);"),
        "{}",
        out.body()
    );
}

#[test]
fn the_record_around_a_nested_rebind_is_put_together_again_too() {
    let out = over_box(
        "Box(Natural, four)",
        "    mutable b.inner.count = four;\n    mutable b.inner.ok = four_is_four;\n    b",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains(
            "Box(Natural, four, ArrayList(Natural, four, _, b.inner.items, _'1), b.tag);"
        ),
        "{}",
        out.body()
    );
}

// ---- the errors -------------------------------------------------------------

#[test]
fn a_field_that_does_not_exist_is_no_field() {
    let out = over_vec("Natural", "    mutable v.width = four;\n    v.count");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("name"), vec!["width".to_string()]);
    assert_eq!(
        out.field("fields"),
        vec!["count".to_string(), "items".to_string(), "ok".to_string()]
    );
}

#[test]
fn a_local_that_is_no_record_has_no_field_to_rebind() {
    let out =
        main("go = function (n: Natural) -> Natural {\n    mutable n.count = four;\n    n\n};\n");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("type"), vec!["Natural".to_string()]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
fn a_type_with_two_constructors_has_no_field_to_rebind() {
    let out = main(
        "go = function (o: Option(Natural)) -> Option(Natural) {\n    mutable o.value = four;\n    o\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("name"), vec!["value".to_string()]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
fn the_head_of_a_path_has_to_be_a_variable_in_scope() {
    let out = over_vec("Natural", "    mutable w.count = four;\n    v.count");
    assert_eq!(out.codes(), vec!["LUS1004".to_string()]);
    assert_eq!(out.field("name"), vec!["w".to_string()]);
    assert_eq!(out.field("closest"), vec!["v".to_string()]);
}

#[test]
fn a_path_is_the_pattern_of_a_binding_only() {
    // A branch and a field of a pattern take no path: a write through a path
    // is a binding of its own (`lang.md` 2.1).
    for body in [
        "    match four {\n        v.count { four }\n    }",
        "    (first = v.count) = pair();\n    v.count",
    ] {
        let session = elab_lib::session(&[
            ("lib/prelude.lus", PRELUDE),
            (
                "main.lus",
                &format!("go = function (v: ArrayList(Natural, 3)) -> Natural {{\n{body}\n}};\n"),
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
fn a_block_right_after_a_rebind_does_not_take_the_record_with_it() {
    // The record was opened at the depth this block starts at, so it belongs
    // to the scope the block stands in and not to the block.
    let out = over_pair("Two", "    mutable p.left = t;\n    q = { t };\n    p.left");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().contains("p.left"), "{}", out.body());
}

#[test]
fn a_match_right_after_a_rebind_does_not_take_the_record_with_it() {
    let out = over_pair(
        "Two",
        "    mutable p.left = t;\n    q = match t {\n        .One { t }\n        .Two { t }\n    };\n    p.left",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().contains("p.left"), "{}", out.body());
}

#[test]
fn a_whole_read_after_a_match_right_after_a_rebind_still_sees_the_rebind() {
    let out = over_pair(
        "Pair(Two, Two)",
        "    mutable p.left = t;\n    q = match t {\n        .One { t }\n        .Two { t }\n    };\n    p",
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
fn a_rebind_inside_a_field_that_was_replaced_whole_is_read_at_that_field() {
    let out = over_outer(
        "Two",
        "    mutable v.inner = w;\n    mutable v.inner.left = t;\n    v.inner.left",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.body().ends_with("_'1; }; }; }"), "{}", out.body());
}

#[test]
fn that_field_read_whole_holds_the_rebind_of_the_field_inside_it() {
    let out = over_outer(
        "Pair(Two, Two)",
        "    mutable v.inner = w;\n    mutable v.inner.left = t;\n    v.inner",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("Both(Two, Two, _'1, _.right);"),
        "{}",
        out.body()
    );
}

#[test]
fn the_record_around_it_holds_the_rebind_of_the_field_inside_it_too() {
    let out = over_outer(
        "Outer",
        "    mutable v.inner = w;\n    mutable v.inner.left = t;\n    v",
    );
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
fn a_tuple_field_read_whole_in_check_takes_the_type_of_its_place() {
    let out = main(
        "go = function (h: Holder) -> (first: Natural, second: Natural) {\n\
         \x20   mutable h.inner.first = four;\n    h.inner\n};\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("(_, h.inner.second);"),
        "{}",
        out.body()
    );
}

#[test]
fn a_tuple_field_read_whole_in_infer_still_takes_its_type_from_nowhere() {
    let out = main(
        "go = function (h: Holder) -> (first: Natural, second: Natural) {\n\
         \x20   mutable h.inner.first = four;\n    q = h.inner;\n    q\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS2002".to_string()]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used".to_string()]
    );
}

// ---- what an unreachable branch names ---------------------------------------

#[test]
fn a_path_on_a_name_of_a_module_is_still_a_name_and_a_field() {
    // The head of the path is a module, so `std.prelude.a_bag` is a name and
    // the field is read off it.
    let out = main("size: Natural = std.prelude.a_bag.size;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.body(), "size = a_bag.size");
}
