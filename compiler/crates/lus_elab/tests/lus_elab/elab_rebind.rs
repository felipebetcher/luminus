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

/// `main.lus` over the prelude of this file's programs.
fn main(text: &str) -> Out {
    let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!(), text));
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

/// A program of a function `go` of one `ArrayList(Natural, 3)`.
fn over_vec(text: &str) -> Out {
    main(text)
}

/// A program of a function `go` of one tuple.
fn over_tuple(text: &str) -> Out {
    main(text)
}

/// A program of a function `go` of one `Box(Natural, 3)`.
fn over_box(text: &str) -> Out {
    main(text)
}

// ---- the statement ----------------------------------------------------------

#[test]
fn a_rebind_binds_the_value_and_the_field_reads_it() {
    let out = over_vec(&lus_testkit::program!(
        "a_rebind_binds_the_value_and_the_field_reads_it"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: ArrayList(Natural, 3)) { { _: Natural = four; _; }; }"
    );
}

#[test]
fn a_field_that_was_not_rebound_is_still_the_projection() {
    let out = over_vec(&lus_testkit::program!(
        "a_field_that_was_not_rebound_is_still_the_projection"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: ArrayList(Natural, 3)) { { _: Natural = four; v.items; }; }"
    );
}

#[test]
fn a_second_rebind_of_one_field_hides_the_first() {
    let out = over_vec(&lus_testkit::program!(
        "a_second_rebind_of_one_field_hides_the_first"
    ));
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
    let out = over_vec(&lus_testkit::program!(
        "two_fields_that_depend_on_each_other_are_replaced_one_after_the_other"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: ArrayList(Natural, 3)) { { _: Natural = four; { _'1: Equal(Natural, four, four) = four_is_four; ArrayList(Natural, four, _, v.items, _'1); }; }; }"
    );
}

#[test]
fn one_field_of_a_pair_that_depends_on_the_other_does_not_fit() {
    let out = over_vec(&lus_testkit::program!(
        "one_field_of_a_pair_that_depends_on_the_other_does_not_fit"
    ));
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
    assert_eq!(out.field("path"), vec!["v.ok".to_string()]);
}

#[test]
fn a_whole_read_with_nothing_rebound_is_the_variable() {
    let out = over_vec(&lus_testkit::program!(
        "a_whole_read_with_nothing_rebound_is_the_variable"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (v: ArrayList(Natural, 3)) { v; }"
    );
}

// ---- a tuple ----------------------------------------------------------------

#[test]
fn a_tuple_read_whole_in_check_is_the_tuple_of_its_fields_now() {
    let out = over_tuple(&lus_testkit::program!(
        "a_tuple_read_whole_in_check_is_the_tuple_of_its_fields_now"
    ));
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
    let out = over_tuple(&lus_testkit::program!(
        "a_tuple_read_whole_in_infer_takes_its_type_from_nowhere"
    ));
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
    let out = over_box(&lus_testkit::program!(
        "a_write_inside_a_branch_reaches_the_block_after_the_match"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().ends_with("b.tag; }; }"), "{}", out.body());
}

// ---- a nested path ----------------------------------------------------------

#[test]
fn a_nested_rebind_is_read_at_each_depth() {
    let out = over_box(&lus_testkit::program!(
        "a_nested_rebind_is_read_at_each_depth"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (b: Box(Natural, 3)) { { _: Natural = four; _; }; }"
    );
}

#[test]
fn a_field_beside_a_nested_rebind_is_the_projection_of_the_projection() {
    let out = over_box(&lus_testkit::program!(
        "a_field_beside_a_nested_rebind_is_the_projection_of_the_projection"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (b: Box(Natural, 3)) { { _: Natural = four; b.inner.items; }; }"
    );
}

#[test]
fn a_nested_record_read_whole_is_put_together_again() {
    let out = over_box(&lus_testkit::program!(
        "a_nested_record_read_whole_is_put_together_again"
    ));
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
    let out = over_box(&lus_testkit::program!(
        "the_record_around_a_nested_rebind_is_put_together_again_too"
    ));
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
    let out = over_vec(&lus_testkit::program!(
        "a_field_that_does_not_exist_is_no_field"
    ));
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("name"), vec!["width".to_string()]);
    assert_eq!(
        out.field("fields"),
        vec!["count".to_string(), "items".to_string(), "ok".to_string()]
    );
}

#[test]
fn a_local_that_is_no_record_has_no_field_to_rebind() {
    let out = main(&lus_testkit::program!(
        "a_local_that_is_no_record_has_no_field_to_rebind"
    ));
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("type"), vec!["Natural".to_string()]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
fn a_type_with_two_constructors_has_no_field_to_rebind() {
    let out = main(&lus_testkit::program!(
        "a_type_with_two_constructors_has_no_field_to_rebind"
    ));
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("name"), vec!["value".to_string()]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
fn the_head_of_a_path_has_to_be_a_variable_in_scope() {
    let out = over_vec(&lus_testkit::program!(
        "the_head_of_a_path_has_to_be_a_variable_in_scope"
    ));
    assert_eq!(out.codes(), vec!["LUS1004".to_string()]);
    assert_eq!(out.field("name"), vec!["w".to_string()]);
    assert_eq!(out.field("closest"), vec!["v".to_string()]);
}

#[test]
fn a_path_is_the_pattern_of_a_binding_only() {
    // A branch and a field of a pattern take no path: a write through a path
    // is a binding of its own (`lang.md` 2.1).
    for case in 1..=2 {
        let text = lus_testkit::program!(&format!(
            "a_path_is_the_pattern_of_a_binding_only_case_{case}"
        ));
        let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!(), &text));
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

/// A program of a function `go` of a `Pair(Two, Two)` and a `Two`.
fn over_pair(text: &str) -> Out {
    main(text)
}

#[test]
fn a_block_right_after_a_rebind_does_not_take_the_record_with_it() {
    // The record was opened at the depth this block starts at, so it belongs
    // to the scope the block stands in and not to the block.
    let out = over_pair(&lus_testkit::program!(
        "a_block_right_after_a_rebind_does_not_take_the_record_with_it"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().contains("p.left"), "{}", out.body());
}

#[test]
fn a_match_right_after_a_rebind_does_not_take_the_record_with_it() {
    let out = over_pair(&lus_testkit::program!(
        "a_match_right_after_a_rebind_does_not_take_the_record_with_it"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().contains("p.left"), "{}", out.body());
}

#[test]
fn a_whole_read_after_a_match_right_after_a_rebind_still_sees_the_rebind() {
    let out = over_pair(&lus_testkit::program!(
        "a_whole_read_after_a_match_right_after_a_rebind_still_sees_the_rebind"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("Both(Two, Two, _, p.right);"),
        "{}",
        out.body()
    );
}

// ---- a rebind inside a field that was replaced whole ------------------------

/// A program of a function `go` of an `Outer`, a `Pair(Two, Two)` and a `Two`.
fn over_outer(text: &str) -> Out {
    main(text)
}

#[test]
fn a_rebind_inside_a_field_that_was_replaced_whole_is_read_at_that_field() {
    let out = over_outer(&lus_testkit::program!(
        "a_rebind_inside_a_field_that_was_replaced_whole_is_read_at_that_field"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.body().ends_with("_'1; }; }; }"), "{}", out.body());
}

#[test]
fn that_field_read_whole_holds_the_rebind_of_the_field_inside_it() {
    let out = over_outer(&lus_testkit::program!(
        "that_field_read_whole_holds_the_rebind_of_the_field_inside_it"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("Both(Two, Two, _'1, _.right);"),
        "{}",
        out.body()
    );
}

#[test]
fn the_record_around_it_holds_the_rebind_of_the_field_inside_it_too() {
    let out = over_outer(&lus_testkit::program!(
        "the_record_around_it_holds_the_rebind_of_the_field_inside_it_too"
    ));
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
    let out = main(&lus_testkit::program!(
        "a_tuple_field_read_whole_in_check_takes_the_type_of_its_place"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("(_, h.inner.second);"),
        "{}",
        out.body()
    );
}

#[test]
fn a_tuple_field_read_whole_in_infer_still_takes_its_type_from_nowhere() {
    let out = main(&lus_testkit::program!(
        "a_tuple_field_read_whole_in_infer_still_takes_its_type_from_nowhere"
    ));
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
    let out = main(&lus_testkit::program!(
        "a_path_on_a_name_of_a_module_is_still_a_name_and_a_field"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.body(), "size = a_bag.size");
}
