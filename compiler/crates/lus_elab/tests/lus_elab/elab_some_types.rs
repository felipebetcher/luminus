//! The type of some value of a type former (`lang.md` 2.3, 2.4 and 2.13),
//! from source: a former written with its erased value parameters left out,
//! a value packed where one is expected, and a path, a pattern and a
//! constructor that go through to the value. With it, the class of a
//! projection to a field whose type is a marked sort (rule 2 of `lang.md`
//! 1.3), an erased function that names an address in a type, and a state of
//! a loop and a parameter of a function that calls itself as locals with an
//! address (`lang.md` 2.10).
//!
//! Every test runs over one small library, written here under the paths the
//! checker knows its names by: `std.prelude`, `std.fixed_integers`, `std.memory`
//! and `std.shelf`, a module of types with parameters to leave out.
//!
//! A program that passes leaves the dump of its core beside this file, and
//! a program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

use crate::elab_lib;
use std::path::PathBuf;

use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_testkit::snapshot;

/// What one run left.
struct Out {
    /// The code of each error, the ones of the elaborator and then the ones
    /// of the passes over the core.
    codes: Vec<String>,
    /// The errors as a reader sees them, in the same order.
    text: String,
    /// The dump of the core of `main.lus`.
    dump: String,
}

/// Elaborates one file over the library and runs the passes over its core.
fn run(text: &str) -> Out {
    let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!(), text));
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    Out {
        codes: diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect(),
        text: diagnostics
            .iter()
            .map(|diag| render_text(diag, &session.sources))
            .collect::<Vec<String>>()
            .join("\n"),
        dump,
    }
}

/// Where the snapshots of this file live: beside its programs.
fn snapshot_path(name: &str) -> PathBuf {
    lus_testkit::suite_dir!().join(name)
}

/// A program that elaborates and that every pass accepts. Its core is the
/// snapshot `name.core`.
fn accepted(name: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.core")), &out.dump);
    out
}

/// A program with one error, of that code. What the error prints is the
/// snapshot `name.txt`.
fn refused(name: &str, code: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.txt")), &out.text);
    out
}

// ---- what passes ----------------------------------------------------------------

/// `Shelf(T = T)` is the type of some `Shelf` of `T`: the tuple type of its
/// `items`, written `ghost`, and of the value. A `Shelf(items)` given where it
/// is expected is packed, with `items` read off its type.
#[test]
fn a_value_of_the_full_type_is_packed_where_the_some_type_is_expected() {
    let out = accepted(
        "a_value_of_the_full_type_is_packed_where_the_some_type_is_expected",
        &lus_testkit::program!(
            "a_value_of_the_full_type_is_packed_where_the_some_type_is_expected"
        ),
    );
    assert!(
        out.dump
            .contains("held: ghost (items: ghost List(T), self: Shelf(T, items, heap))"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("count(u64, (items, shelf))"),
        "{}",
        out.dump
    );
}

/// A parameter left out is reached by its name, as a field is: `held.items`
/// is the first field of the tuple.
#[test]
fn a_parameter_left_out_is_reached_by_its_name() {
    let out = accepted(
        "a_parameter_left_out_is_reached_by_its_name",
        &lus_testkit::program!("a_parameter_left_out_is_reached_by_its_name"),
    );
    assert!(out.dump.contains("length(T, held.items)"), "{}", out.dump);
}

/// A path on a some-type goes through to the value: `held.count` is the `count`
/// of the `Shelf`.
#[test]
fn a_path_goes_through_a_some_type_to_the_value() {
    let out = accepted(
        "a_path_goes_through_a_some_type_to_the_value",
        &lus_testkit::program!("a_path_goes_through_a_some_type_to_the_value"),
    );
    assert!(out.dump.contains("{ held.self.count; }"), "{}", out.dump);
}

/// A constructor pattern on a some-type takes the value apart.
#[test]
fn a_pattern_goes_through_a_some_type_to_the_value() {
    let out = accepted(
        "a_pattern_goes_through_a_some_type_to_the_value",
        &lus_testkit::program!("a_pattern_goes_through_a_some_type_to_the_value"),
    );
    assert!(out.dump.contains("match held.self as"), "{}", out.dump);
}

/// A constructor where a some-type is expected builds the value and packs
/// it: `seen` says which `items` the value is of, and that is what the
/// tuple holds for the parameter left out.
#[test]
fn a_constructor_goes_through_a_some_type_and_is_packed() {
    let out = accepted(
        "a_constructor_goes_through_a_some_type_and_is_packed",
        &lus_testkit::program!("a_constructor_goes_through_a_some_type_and_is_packed"),
    );
    assert!(
        out.dump
            .contains("{ (items, Tagged(u64, items, 1, seen)); }"),
        "{}",
        out.dump
    );
}

/// A parameter with a default takes it: in `Shelf(T = u64)`, `id` is
/// `heap`. Written by name, it is what is written.
#[test]
fn a_parameter_with_a_default_takes_it() {
    let out = accepted(
        "a_parameter_with_a_default_takes_it",
        &lus_testkit::program!("a_parameter_with_a_default_takes_it"),
    );
    assert!(
        out.dump
            .contains("held: ghost (items: ghost List(u64), self: Shelf(u64, items, heap))"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("held: ghost (items: ghost List(u64), self: Shelf(u64, items, r))"),
        "{}",
        out.dump
    );
}

/// An implicit parameter that a written one fixes is found, as in any call,
/// and is not packed: in `Rack(T = u64, K = odd)`, `id` is `other`, read
/// off the type of `odd`, and the tuple leaves `items` out and nothing
/// else.
#[test]
fn an_implicit_parameter_that_a_written_one_fixes_is_not_packed() {
    let out = accepted(
        "an_implicit_parameter_that_a_written_one_fixes_is_not_packed",
        &lus_testkit::program!("an_implicit_parameter_that_a_written_one_fixes_is_not_packed"),
    );
    assert!(
        out.dump
            .contains("held: ghost (items: ghost List(u64), self: Rack(u64, items, other, odd))"),
        "{}",
        out.dump
    );
}

/// A some-type is a type like any other, so one stands as the argument of
/// another: a `Shelf` of `Shelf`.
#[test]
fn a_some_type_of_a_some_type() {
    let out = accepted(
        "a_some_type_of_a_some_type",
        &lus_testkit::program!("a_some_type_of_a_some_type"),
    );
    assert!(
        out.dump.contains(
            "self: Shelf((items'1: ghost List(u64), self: Shelf(u64, items'1, heap)), items, heap)"
        ),
        "{}",
        out.dump
    );
}

/// `v.pointer` has the type `Pointer` of the type of `v` with its erased value
/// parameters left out (`lang.md` 2.10): the cell of `shelf` is a cell of
/// `Shelf(T = u64)`, written with `shelf` packed, and its address is given
/// where a `Pointer(Shelf(T = u64))` is asked. The access found says which
/// `Shelf` the cell holds.
#[test]
fn the_address_of_a_local_is_a_ref_of_its_some_type() {
    let out = accepted(
        "the_address_of_a_local_is_a_ref_of_its_some_type",
        &lus_testkit::program!("the_address_of_a_local_is_a_ref_of_its_some_type"),
    );
    assert!(
        out.dump
            .contains("= cell((items'1: ghost List(u64), self: Shelf(u64, items'1, heap)));"),
        "{}",
        out.dump
    );
}

/// A local with an address read by its name is the value its cell holds
/// (`lang.md` 2.10): the cell of `shelf` holds a value of `Shelf(T = u64)`,
/// and the read gives the `Shelf` of it, at the `items` the cell has then.
/// Given where the some-type is asked, it is packed again.
#[test]
fn a_local_read_by_its_name_is_the_value_its_cell_holds() {
    let out = accepted(
        "a_local_read_by_its_name_is_the_value_its_cell_holds",
        &lus_testkit::program!("a_local_read_by_its_name_is_the_value_its_cell_holds"),
    );
    assert!(out.dump.contains("= shelf.got.self;"), "{}", out.dump);
}

/// A bare former where a type is expected is the type of some value of it:
/// `Stack` is a `Stack` of any `items`. With no parameter to leave out it
/// is the type itself: `Pool` is `Pool(heap)`.
#[test]
fn a_bare_former_is_a_type() {
    let out = accepted(
        "a_bare_former_is_a_type",
        &lus_testkit::program!("a_bare_former_is_a_type"),
    );
    assert!(
        out.dump
            .contains("stack: (items: ghost List(u64), self: Stack(items, heap))"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("pool: Pool(heap)"), "{}", out.dump);
}

/// A projection to a field whose type is a marked sort has the class that
/// sort says (rule 2 of `lang.md` 1.3): `K.State`, with `State: tracked
/// Type` a field of the key `K`, is a token type. So `state`, declared `=
/// _`, is found at a call that leaves it out, and comes back with no name
/// (`lang.md` 2.3).
#[test]
fn a_state_of_a_key_is_found_at_a_call() {
    let out = accepted(
        "a_state_of_a_key_is_found_at_a_call",
        &lus_testkit::program!("a_state_of_a_key_is_found_at_a_call"),
    );
    assert!(
        out.dump
            .contains("roles twice(id implicit, K written, state found, x named)"),
        "{}",
        out.dump
    );
}

/// A token whose type is a field of a key is of no former: it is no
/// candidate for a request for an `Access`, whatever the request leaves
/// open, so the read finds the one access in scope.
#[test]
fn a_state_of_a_key_answers_no_request_for_an_access() {
    let out = accepted(
        "a_state_of_a_key_answers_no_request_for_an_access",
        &lus_testkit::program!("a_state_of_a_key_answers_no_request_for_an_access"),
    );
    assert!(
        out.dump
            .contains("= read(u64, at, Initialized(u64, old), 1,"),
        "{}",
        out.dump
    );
}

/// An erased function that takes an address and gives one is no error
/// where an address is a value: it names an address in a type, and is
/// mentioned in erased positions only (`lang.md` 1.2 and 2.10).
#[test]
fn an_erased_function_gives_an_address() {
    let out = accepted(
        "an_erased_function_gives_an_address",
        &lus_testkit::program!("an_erased_function_gives_an_address"),
    );
    assert!(out.dump.contains("at_cell(u64, at, 0)"), "{}", out.dump);
}

/// A state of a loop whose address the body takes is a cell from the start
/// of each turn, as a parameter is (`lang.md` 2.10): its access is in scope
/// with no name, and the cell ends before the turn gives its value.
#[test]
fn a_state_of_a_loop_is_a_local_with_an_address() {
    let out = accepted(
        "a_state_of_a_loop_is_a_local_with_an_address",
        &lus_testkit::program!("a_state_of_a_loop_is_a_local_with_an_address"),
    );
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
    assert!(out.dump.contains("end(accessible"), "{}", out.dump);
}

/// A parameter of a function that calls itself is a cell too, in each
/// call: the cell ends before the call in tail position is made.
#[test]
fn a_parameter_of_a_function_that_calls_itself_is_a_local_with_an_address() {
    let out = accepted(
        "a_parameter_of_a_function_that_calls_itself_is_a_local_with_an_address",
        &lus_testkit::program!(
            "a_parameter_of_a_function_that_calls_itself_is_a_local_with_an_address"
        ),
    );
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
}

// ---- what is refused ----------------------------------------------------------------

/// A parameter left out is reached by its name, as a field is, so a `type`
/// whose parameter and field share a name is refused where it is declared.
#[test]
fn a_parameter_and_a_field_of_one_name_are_refused() {
    let out = refused(
        "a_parameter_and_a_field_of_one_name_are_refused",
        "LUS2037",
        &lus_testkit::program!("a_parameter_and_a_field_of_one_name_are_refused"),
    );
    assert!(
        out.text
            .contains("`count` is a parameter of `Clash` and a field of `.Clash`"),
        "{}",
        out.text
    );
}

/// Only a `type` leaves parameters out: a declared former keeps its
/// arguments (`lang.md` 2.3), so one written with fewer is a wrong count.
#[test]
fn a_declared_former_keeps_its_arguments() {
    let out = refused(
        "a_declared_former_keeps_its_arguments",
        "LUS2008",
        &lus_testkit::program!("a_declared_former_keeps_its_arguments"),
    );
    assert!(
        out.text.contains("this call takes 2 arguments and got 1"),
        "{}",
        out.text
    );
}

/// A name that is neither a parameter left out nor a field of the value is
/// no field, and the error lists both.
#[test]
fn a_field_that_a_some_type_does_not_have_is_refused() {
    let out = refused(
        "a_field_that_a_some_type_does_not_have_is_refused",
        "LUS2011",
        &lus_testkit::program!("a_field_that_a_some_type_does_not_have_is_refused"),
    );
    assert!(
        out.text
            .contains("this value has no field `nothing`: its type is `Shelf(T = u64)`"),
        "{}",
        out.text
    );
    assert!(
        out.text.contains("fields: items, count, length_ok"),
        "{}",
        out.text
    );
}

/// Only an erased parameter is left out: a parameter in the program, the
/// named binder of a function that runs, is always written.
#[test]
fn a_parameter_in_the_program_is_not_left_out() {
    let out = refused(
        "a_parameter_in_the_program_is_not_left_out",
        "LUS2020",
        &lus_testkit::program!("a_parameter_in_the_program_is_not_left_out"),
    );
    assert!(out.text.contains("missing `n = ...`"), "{}", out.text);
}

/// A parameter that is a type is written: `Wrap` takes its `T` by
/// position, so written with no positional argument it is a wrong count,
/// and bare it is no type.
#[test]
fn a_parameter_that_is_a_type_is_not_left_out() {
    let out = refused(
        "a_parameter_that_is_a_type_is_not_left_out",
        "LUS2008",
        &lus_testkit::program!("a_parameter_that_is_a_type_is_not_left_out"),
    );
    assert!(
        out.text.contains("this call takes 2 arguments and got 0"),
        "{}",
        out.text
    );
    let out = refused(
        "a_bare_former_with_a_type_to_write_is_no_type",
        "LUS2001",
        &lus_testkit::program!("a_parameter_that_is_a_type_is_not_left_out_2"),
    );
    assert!(out.text.contains("expected `Type`"), "{}", out.text);
}

/// The parameter that is a type written by name leaves the others out:
/// `Wrap(T = u64)` is a `Wrap` of `u64` of some `n`, a `Wrap(u64, n)` is
/// packed into it, and its `n` is reached by its name. With every positional
/// parameter written by name nothing is left out, and a positional
/// parameter is written by position (`lang.md` 2.3).
#[test]
fn a_parameter_that_is_a_type_written_by_name_leaves_the_others_out() {
    accepted(
        "a_parameter_that_is_a_type_written_by_name_leaves_the_others_out",
        &lus_testkit::program!("a_parameter_that_is_a_type_written_by_name_leaves_the_others_out"),
    );
    // Each entry not written as the callee asks is its own error (`lang.md`
    // 2.3).
    let out = run(&lus_testkit::program!(
        "a_parameter_that_is_a_type_written_by_name_leaves_the_others_out_2"
    ));
    assert_eq!(out.codes, vec!["LUS2020", "LUS2020"], "{}", out.text);
    snapshot(
        &snapshot_path("every_positional_parameter_written_by_name_is_refused.txt"),
        &out.text,
    );
    assert!(
        out.text.contains(
            "`Wrap` takes its arguments by position: write the value of `T` in its place"
        ),
        "{}",
        out.text
    );
    assert!(
        out.text.contains(
            "`Wrap` takes its arguments by position: write the value of `n` in its place"
        ),
        "{}",
        out.text
    );
}

/// A value of another type is not packed: the mismatch writes the
/// some-type as the source writes it.
#[test]
fn a_value_of_another_former_is_not_packed() {
    let out = refused(
        "a_value_of_another_former_is_not_packed",
        "LUS2001",
        &lus_testkit::program!("a_value_of_another_former_is_not_packed"),
    );
    assert!(
        out.text
            .contains("expected `Shelf(T = u64)`, found `Stack(items)`"),
        "{}",
        out.text
    );
}

/// A tuple type written by hand is a record whatever its marks: no field of
/// the source is named `self`, so `(k: ghost u64, v: Point)` is no some-type
/// (`lang.md` 2.13). In a cell its field `v` is field 1, with a cell and an
/// address of its own, and the fields of `v` are reached from there.
#[test]
fn a_tuple_with_an_erased_field_written_by_hand_is_a_record() {
    let out = accepted(
        "a_tuple_with_an_erased_field_written_by_hand_is_a_record",
        &lus_testkit::program!("a_tuple_with_an_erased_field_written_by_hand_is_a_record"),
    );
    for found in [
        "whole: Pointer(Point) = ",
        ": Pointer(Point) = p.v.pointer;",
        "second: Pointer(u64) = ",
        ": Pointer(u64) = p.v.pointer.y.pointer;",
    ] {
        assert!(out.dump.contains(found), "{found}\n{}", out.dump);
    }
}

/// The cell of a field whose type names another field has a some-type,
/// with the field as its value (`lang.md` 2.10): the address of `data` is a
/// `Pointer` of `Rows` at some `capacity`.
#[test]
fn the_cell_of_a_field_that_names_another_is_of_a_some_type() {
    let out = accepted(
        "the_cell_of_a_field_that_names_another_is_of_a_some_type",
        &lus_testkit::program!("the_cell_of_a_field_that_names_another_is_of_a_some_type"),
    );
    for found in [
        "a: Pointer((capacity: ghost u64, self: Rows(capacity))) = ",
        ": Pointer((capacity: ghost u64, self: Rows(capacity))) = p.data.pointer;",
    ] {
        assert!(out.dump.contains(found), "{found}\n{}", out.dump);
    }
}

/// A variable that a branch of a `match` binds is a local with an address
/// where its body takes `.pointer` of it (`lang.md` 2.10): its cell is made at
/// the start of the body, written with the value, and ends with the branch.
#[test]
fn a_variable_of_a_branch_is_a_local_with_an_address() {
    let out = run(&lus_testkit::program!(
        "a_variable_of_a_branch_is_a_local_with_an_address"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
    assert!(
        out.dump.contains("at: Pointer(u64) = value'1.pointer;"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("= end(value'1.frame, "), "{}", out.dump);
}

/// So is a parameter of a lambda, from the start of its body.
#[test]
fn a_parameter_of_a_lambda_is_a_local_with_an_address() {
    let out = run(&lus_testkit::program!(
        "a_parameter_of_a_lambda_is_a_local_with_an_address"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
    assert!(
        out.dump.contains("at: Pointer(u64) = y'1.pointer;"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("= end(y'1.frame, "), "{}", out.dump);
}

/// A constructor that goes through a some-type has to say which value it
/// builds: with nothing that fixes the parameter left out, it is not found,
/// and the error names it and says to write the full type.
#[test]
fn a_constructor_that_fixes_no_parameter_left_out_is_refused() {
    let out = refused(
        "a_constructor_that_fixes_no_parameter_left_out_is_refused",
        "LUS2002",
        &lus_testkit::program!("a_constructor_that_fixes_no_parameter_left_out_is_refused"),
    );
    assert!(
        out.text
            .contains("cannot infer `items`; write `Stack(...)`"),
        "{}",
        out.text
    );
}
