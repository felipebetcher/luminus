//! What one statement asks of a cell and of the tokens it gives back
//! (`lang.md` 2.10 and 4.6): a move that the end of the statement asks is
//! written after the parts bound in front of it, a cell that holds a value
//! used once cannot be emptied, and a proof that a cell is full that a call
//! leaves out is decided once the token it asks is found.

use crate::std_lib;
use std_lib::run;

fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

#[test]
fn a_read_of_a_field_and_the_whole_in_one_statement_cut_and_mend_once() {
    accepted(&lus_testkit::program!(
        "a_read_of_a_field_and_the_whole_in_one_statement_cut_and_mend_once"
    ));
}

/// A call bound in front, and a call used as a statement, are named by
/// their text in the source, laid out in one form: no comment, no line
/// break, no space inside the parentheses and no comma before a closing
/// one (`lang.md` 2.7). The core term of the call would write the token it
/// found by the name of the call before it.
#[test]
fn a_call_with_no_name_is_named_by_its_text_in_one_form() {
    let out = run(&lus_testkit::program!(
        "a_call_with_no_name_is_named_by_its_text_in_one_form"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    for function in ["bound", "statement"] {
        let body = out
            .dump
            .lines()
            .find(|line| line.starts_with(&format!("{function} = ")))
            .unwrap_or_default();
        assert!(body.contains("{ peek(at): "), "{body}");
        assert!(!body.contains("peek( "), "{body}");
    }
}

#[test]
fn a_register_and_the_whole_device_in_one_statement() {
    accepted(&lus_testkit::program!(
        "a_register_and_the_whole_device_in_one_statement"
    ));
}

/// Two calls bound in front of one statement, one at a field and one at the
/// whole record, in either order. Each is a statement of its own
/// (`lang.md` 2.7), so the move the second asks is written after the first:
/// the mend after the read of the field, the cut after the read of the
/// whole. In front of the whole statement the mend would undo the cut, and
/// the two would be written in turn until the limit of moves.
#[test]
fn a_call_at_a_field_and_a_call_at_the_whole_are_bound_in_turn() {
    accepted(&lus_testkit::program!(
        "a_call_at_a_field_and_a_call_at_the_whole_are_bound_in_turn"
    ));
}

/// The same for a `Device`: a register of a block and the whole block,
/// read in one statement in either order (`lang.md` 4.2 and 4.6).
#[test]
fn a_register_and_the_whole_block_are_read_in_turn() {
    accepted(&lus_testkit::program!(
        "a_register_and_the_whole_block_are_read_in_turn"
    ));
}

#[test]
fn a_cell_that_holds_a_value_used_once_cannot_be_freed() {
    let out = run(&lus_testkit::program!(
        "a_cell_that_holds_a_value_used_once_cannot_be_freed"
    ));
    assert_eq!(out.codes, vec!["LUS4006".to_string()], "{}", out.text);
    assert!(
        out.text
            .contains("it cannot be freeing_appends_cell_to_free_chain"),
        "{}",
        out.text
    );
}

#[test]
fn move_out_after_a_write_finds_the_cell_full() {
    accepted(&lus_testkit::program!(
        "move_out_after_a_write_finds_the_cell_full"
    ));
}

/// The argument of a binder written `ghost` is only mentioned: no read is bound
/// in front for it, and a path there goes through no address (`lang.md`
/// 2.10).
#[test]
fn a_read_in_an_argument_for_an_erased_binder_is_no_read() {
    let out = run(&lus_testkit::program!(
        "a_read_in_an_argument_for_an_erased_binder_is_no_read"
    ));
    assert_eq!(out.codes, vec!["LUS2011".to_string()], "{}", out.text);
}
