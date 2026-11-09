//! What stands while an atomic invariant is open (`lang.md` 4.8), from
//! source: between the call that gives an `Opened` of an `.Atomic` or a
//! `.Sequential` invariant and the call that takes it, tracked calls,
//! statements on erased or tracked values and one atomic instruction pass,
//! and LUS4024 stands at the first statement that breaks the rule.

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The codes of the errors of one file over the library, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    run_over(&elab_lib::over(&lus_testkit::suite_dir!(), text))
}

/// The same, of the files of a library and of `main.lus`.
fn run_over(files: &[(String, String)]) -> (Vec<String>, String) {
    let session = elab_lib::session(files);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    let codes = diagnostics
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    let text = diagnostics
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect::<Vec<String>>()
        .join("\n");
    (codes, text)
}

/// One run that has to pass.
fn passes(text: &str) {
    let (codes, shown) = run(text);
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
}

/// One run that gives LUS4024 once, and its text.
fn fails(text: &str) -> String {
    let (codes, shown) = run(text);
    assert_eq!(codes, vec!["LUS4024".to_string()], "{shown}");
    shown
}

/// One run that gives LUS4024 at the call, and at each declaration of a
/// function that runs and takes or gives an `Opened`, which is refused
/// where it is declared (`lang.md` 4.8): `declared` of them.
fn fails_with_declared(text: &str, declared: usize) -> String {
    let (codes, shown) = run(text);
    assert_eq!(codes, vec!["LUS4024".to_string(); declared + 1], "{shown}");
    shown
}

/// The line of the source an error stands at, as its text shows it: one of
/// the errors stands there.
fn stands_at(shown: &str, line: &str) {
    let at = shown
        .lines()
        .filter(|found| found.contains(" | "))
        .any(|found| found.contains(line));
    assert!(at, "{shown}");
}

#[test]
fn one_instruction_passes_with_tracked_calls_and_erased_statements_around_it() {
    passes(&lus_testkit::program!(
        "one_instruction_passes_with_tracked_calls_and_erased_statements_around_it"
    ));
}

/// `resolve` runs and compiles to nothing, so it is not a second
/// instruction.
#[test]
fn resolve_stands_beside_the_one_instruction() {
    passes(&lus_testkit::program!(
        "resolve_stands_beside_the_one_instruction"
    ));
}

#[test]
fn a_second_instruction_is_refused_where_it_stands() {
    let shown = fails(&lus_testkit::program!(
        "a_second_instruction_is_refused_where_it_stands"
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
    stands_at(&shown, "store(at = cell");
    // The other place is the `open` that is still open there.
    let opened = "the invariant that is still open is opened here\n  --> main.lus:9:";
    assert!(shown.contains(opened), "{shown}");
}

/// A `.Sequential` invariant follows the same rule.
#[test]
fn a_sequential_invariant_follows_the_same_rule() {
    let shown = fails(&lus_testkit::program!(
        "a_sequential_invariant_follows_the_same_rule"
    ));
    stands_at(&shown, "sequential_store(at = cell");
}

/// One run that gives LUS4029 once, and its text.
fn not_admitted(text: &str) -> String {
    let (codes, shown) = run(text);
    assert_eq!(codes, vec!["LUS4029".to_string()], "{shown}");
    shown
}

/// Under a `.Sequential(cells)` invariant one instruction over a sequential
/// cell at an address of `cells` passes, wherever the address stands in the
/// list.
#[test]
fn an_instruction_over_a_listed_cell_passes_under_a_sequential_invariant() {
    passes(&lus_testkit::program!(
        "an_instruction_over_a_listed_cell_passes_under_a_sequential_invariant"
    ));
    passes(&lus_testkit::program!(
        "an_instruction_over_a_listed_cell_passes_under_a_sequential_invariant_2"
    ));
}

/// An instruction that takes an order is refused under a `.Sequential`
/// invariant, though it is the only one (LUS4029).
#[test]
fn an_instruction_with_an_order_is_refused_under_a_sequential_invariant() {
    let shown = not_admitted(&lus_testkit::program!(
        "an_instruction_with_an_order_is_refused_under_a_sequential_invariant"
    ));
    assert!(
        shown.contains("an instruction that is not over a sequential cell"),
        "{shown}"
    );
    stands_at(&shown, "load(at = cell");
    let opened = "the invariant that is still open is opened here\n  --> main.lus:9:";
    assert!(shown.contains(opened), "{shown}");
}

/// An instruction over a sequential cell that the kind does not list is
/// refused (LUS4029): the list is empty, or holds another address.
#[test]
fn an_instruction_over_a_cell_that_is_not_listed_is_refused() {
    for case in 1..=2 {
        let shown = not_admitted(&lus_testkit::program!(&format!(
            "an_instruction_over_a_cell_that_is_not_listed_is_refused_case_{case}"
        )));
        assert!(
            shown.contains("that is not one of the cells of the invariant"),
            "{shown}"
        );
        stands_at(&shown, "sequential_load(at = cell");
    }
}

/// Where two `.Sequential` invariants are open, one inside the other, the
/// instruction is at an address that each of them lists (`lang.md` 4.8):
/// `cell`, which both list, passes, and `other`, which the inner one does
/// not list, is refused (LUS4029).
#[test]
fn under_two_sequential_invariants_the_cell_is_one_both_list() {
    passes(&lus_testkit::program!(
        "under_two_sequential_invariants_the_cell_is_one_both_list"
    ));
    let shown = not_admitted(&lus_testkit::program!(
        "under_two_sequential_invariants_the_cell_is_one_both_list_2"
    ));
    assert!(
        shown.contains("that is not one of the cells of the invariant"),
        "{shown}"
    );
    stands_at(&shown, "sequential_load(at = other");
}

/// Two `.Sequential` invariants open one inside the other share one count
/// of instructions (`lang.md` 4.8), though each instruction is at a cell
/// both list: the `sequential_load` under the outer one alone is the one
/// instruction of both, and the `sequential_store` under the two is refused.
#[test]
fn two_sequential_invariants_one_inside_the_other_share_the_count() {
    let shown = fails(&lus_testkit::program!(
        "two_sequential_invariants_one_inside_the_other_share_the_count"
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
    stands_at(&shown, "sequential_store(at = cell");
}

/// An `.Atomic` invariant admits an instruction over a sequential cell, as
/// it admits any one instruction.
#[test]
fn an_atomic_invariant_admits_an_instruction_over_a_sequential_cell() {
    passes(&lus_testkit::program!(
        "an_atomic_invariant_admits_an_instruction_over_a_sequential_cell"
    ));
}

#[test]
fn a_call_that_runs_is_refused() {
    let shown = fails(&lus_testkit::program!("a_call_that_runs_is_refused"));
    assert!(shown.contains("a call that runs"), "{shown}");
    stands_at(&shown, "work(a = cell)");
}

/// A local function of no binder is a function value: its body runs where
/// it is called, and such a call runs as any other does.
#[test]
fn a_call_of_a_local_function_of_no_binder_is_refused() {
    let shown = fails(&lus_testkit::program!(
        "a_call_of_a_local_function_of_no_binder_is_refused"
    ));
    assert!(shown.contains("a call that runs"), "{shown}");
    stands_at(&shown, "later()");
}

/// Writing a local function down runs nothing, while the invariant is open
/// too: only a call of it runs its body.
#[test]
fn a_local_function_written_while_the_invariant_is_open_passes() {
    passes(&lus_testkit::program!(
        "a_local_function_written_while_the_invariant_is_open_passes"
    ));
}

/// The first statement that breaks the rule is the error, and no later one.
#[test]
fn only_the_first_statement_that_breaks_the_rule_is_refused() {
    let shown = fails(&lus_testkit::program!(
        "only_the_first_statement_that_breaks_the_rule_is_refused"
    ));
    stands_at(&shown, "work(a = cell)");
}

#[test]
fn a_match_on_a_value_in_the_program_is_refused() {
    let shown = fails(&lus_testkit::program!(
        "a_match_on_a_value_in_the_program_is_refused"
    ));
    assert!(
        shown.contains("a `match` on a value in the program"),
        "{shown}"
    );
    stands_at(&shown, "match flag");
}

#[test]
fn a_loop_is_refused() {
    let shown = fails(&lus_testkit::program!("a_loop_is_refused"));
    assert!(shown.contains("a loop"), "{shown}");
    stands_at(&shown, "loop (k: Natural = level)");
}

/// Only a tracked function gives an `Opened`: a function that runs with one
/// in its result is refused where it is declared, whatever its body does.
#[test]
fn a_function_that_runs_and_gives_an_opened_is_refused_where_it_is_declared() {
    let shown = fails(&lus_testkit::program!(
        "a_function_that_runs_and_gives_an_opened_is_refused_where_it_is_declared"
    ));
    assert!(
        shown.contains("a function that runs and gives the `Opened`"),
        "{shown}"
    );
    stands_at(&shown, "leave = function");
}

/// A call that runs and gives an `Opened` ran its body while the invariant
/// was open, so it is refused where it stands, with nothing held before it.
#[test]
fn a_call_that_runs_and_gives_an_opened_is_refused_where_it_stands() {
    let shown = fails_with_declared(
        &lus_testkit::program!("a_call_that_runs_and_gives_an_opened_is_refused_where_it_stands"),
        2,
    );
    assert!(
        shown.contains("a call that runs and takes or gives the `Opened`"),
        "{shown}"
    );
    stands_at(&shown, "leave(cell");
}

/// A call that runs and takes an `Opened` runs its body while the invariant
/// is open, so it is refused where it stands, with no instruction before it.
#[test]
fn a_call_that_runs_and_takes_an_opened_is_refused_where_it_stands() {
    let shown = fails_with_declared(
        &lus_testkit::program!("a_call_that_runs_and_takes_an_opened_is_refused_where_it_stands"),
        2,
    );
    assert!(
        shown.contains("a call that runs and takes or gives the `Opened`"),
        "{shown}"
    );
    assert!(
        shown.contains("the invariant that is still open is opened here"),
        "{shown}"
    );
    stands_at(&shown, "finish(cell");
}

/// A tracked call that takes the `Opened` and gives one does not start the
/// count again: the store is a second instruction.
#[test]
fn a_tracked_call_that_takes_an_opened_and_gives_one_keeps_the_count() {
    let shown = fails(&lus_testkit::program!(
        "a_tracked_call_that_takes_an_opened_and_gives_one_keeps_the_count"
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
    stands_at(&shown, "store(at = cell");
}

/// With one instruction, the same tracked call stands.
#[test]
fn a_tracked_call_passes_an_opened_on() {
    passes(&lus_testkit::program!("a_tracked_call_passes_an_opened_on"));
}

/// An invariant opened inside another shares its count: the instruction
/// that ran under the outer one alone is the one instruction of both, and
/// the second is refused once.
#[test]
fn a_nested_invariant_shares_the_count() {
    let shown = fails(&lus_testkit::program!(
        "a_nested_invariant_shares_the_count"
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
    stands_at(&shown, "store(at = cell");
}

/// What runs after the `close` is not under the invariant, though the name
/// of the `Opened` is still in scope there.
#[test]
fn what_runs_after_the_close_is_not_under_the_invariant() {
    passes(&lus_testkit::program!(
        "what_runs_after_the_close_is_not_under_the_invariant"
    ));
}

/// Nothing has to find a `.Local` invariant closed, so its `Opened` is held
/// across any number of instructions.
#[test]
fn a_local_invariant_is_held_across_several_instructions() {
    passes(&lus_testkit::program!(
        "a_local_invariant_is_held_across_several_instructions"
    ));
}

/// An `Opened` whose kind is not forced follows the rule of `.Atomic`
/// (`lang.md` 4.8): the kind is a parameter, and a call gives `.Atomic`.
#[test]
fn a_kind_that_is_a_parameter_follows_the_rule_of_atomic() {
    let shown = fails(&lus_testkit::program!(
        "a_kind_that_is_a_parameter_follows_the_rule_of_atomic"
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
    stands_at(&shown, "store(at = cell");
    passes(&lus_testkit::program!(
        "a_kind_that_is_a_parameter_follows_the_rule_of_atomic_2"
    ));
}

/// Only a tracked function takes an `Opened`: a function that runs with one
/// among its binders is refused at the binder, whether its kind is `.Atomic`
/// or is not forced.
#[test]
fn a_function_that_runs_and_takes_an_opened_is_refused_at_the_binder() {
    for case in 1..=2 {
        let shown = fails(&lus_testkit::program!(&format!(
            "a_function_that_runs_and_takes_an_opened_is_refused_at_the_binder_case_{case}"
        )));
        assert!(
            shown.contains("a function that runs and takes the `Opened`"),
            "{shown}"
        );
        assert!(
            shown.contains("the invariant that is still open comes in here"),
            "{shown}"
        );
        stands_at(&shown, "key: Opened(name");
    }
}

/// A tracked function takes an `Opened` and gives one.
#[test]
fn a_tracked_function_takes_an_opened_and_gives_one() {
    passes(&lus_testkit::program!(
        "a_tracked_function_takes_an_opened_and_gives_one"
    ));
}

// ---- cells ------------------------------------------------------------------

/// The codes of one file over the library of `cells/`: the invariant, the
/// instructions, and a `memory` as far as a local with an address needs it
/// (the address, the access to its cell, and a function that takes them),
/// beside the prelude and the fixed integers module of `std/`.
fn cells(text: &str) -> (Vec<String>, String) {
    let mut files = elab_lib::over(&lus_testkit::suite_dir!().join("cells"), text);
    let std = lus_testkit::repo_root().join("std");
    for name in ["prelude.lus", "fixed_integers.lus"] {
        files.push((
            format!("lib/{name}"),
            lus_testkit::read_text(&std.join(name)),
        ));
    }
    lus_testkit::with_big_stack(move || run_over(&files))
}

/// One run over the cells that gives LUS4024 once, and its text.
fn cell_fails(text: &str) -> String {
    let (codes, shown) = cells(text);
    assert_eq!(codes, vec!["LUS4024".to_string()], "{shown}");
    shown
}

/// A local with an address has a frame, which is made where it is bound:
/// bound while the invariant is open it is refused, and bound before it is
/// not.
#[test]
fn the_frame_of_a_local_cell_is_refused() {
    let shown = cell_fails(&lus_testkit::program!(
        "cells/the_frame_of_a_local_cell_is_refused"
    ));
    assert!(shown.contains("the frame of a local cell"), "{shown}");
    stands_at(&shown, "slot = cell");
    let (codes, shown) = cells(&lus_testkit::program!(
        "cells/the_frame_of_a_local_cell_is_refused_2"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
}
