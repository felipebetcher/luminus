//! A block, a `match` or a loop inside an expression (`lang.md` 2.6, 2.7,
//! 2.14): where it changes a local from outside it, uses a token or gives a
//! new value, it is bound in front of its statement, and what it changed
//! and the tokens it leaves are bound after it. A block is a `match` of one
//! branch, so a plain block statement leaves its tokens as a branch does.
//!
//! Each program runs through the elaborator, the passes over the core and
//! the kernel, and every one of them accepts it.

use crate::std_lib;
use std_lib::{Out, run};

/// What one program gives: no error of the checker, and no refusal of the
/// kernel.
fn accepted(text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    out
}

#[test]
fn a_plain_block_statement_leaves_the_token_it_used() {
    accepted(&lus_testkit::program!(
        "a_plain_block_statement_leaves_the_token_it_used"
    ));
}

#[test]
fn a_match_inside_an_argument_threads_the_host() {
    accepted(&lus_testkit::program!(
        "a_match_inside_an_argument_threads_the_host"
    ));
}

#[test]
fn a_loop_inside_an_argument_gives_the_host_back() {
    accepted(&lus_testkit::program!(
        "a_loop_inside_an_argument_gives_the_host_back"
    ));
}

#[test]
fn a_block_inside_an_expression_writes_a_local_read_beside_it() {
    accepted(&lus_testkit::program!(
        "a_block_inside_an_expression_writes_a_local_read_beside_it"
    ));
}

/// The content after the `match` is `.Initialized` of the `match` of the scrutinee
/// over what each branch wrote, and a read of the cell reads it (`lang.md`
/// 4.6).
#[test]
fn a_cell_that_each_branch_fills_is_full_after_the_match() {
    accepted(&lus_testkit::program!(
        "a_cell_that_each_branch_fills_is_full_after_the_match"
    ));
}

/// The same `match` inside a branch of a second one: the content that the
/// inner `match` leaves names only its scrutinee, which is in scope around
/// the outer one, so it leaves the outer branch, and after the outer `match`
/// the content is the `match` of its scrutinee over what each branch left
/// (`lang.md` 2.6).
#[test]
fn a_cell_that_each_branch_of_a_nested_match_fills_is_full_after_the_outer_one() {
    accepted(&lus_testkit::program!(
        "a_cell_that_each_branch_of_a_nested_match_fills_is_full_after_the_outer_one"
    ));
}

/// The same with the cell from `allocate`, freed after the read.
#[test]
fn a_cell_from_alloc_that_each_branch_of_a_nested_match_fills_is_full_after_it() {
    accepted(&lus_testkit::program!(
        "a_cell_from_alloc_that_each_branch_of_a_nested_match_fills_is_full_after_it"
    ));
}

/// The same `match` nested in a block: a plain block statement, and a block
/// whose value is bound, inside a branch of a second `match` too. A block is
/// a `match` of one branch, so it leaves the content as the branches left
/// it (`lang.md` 2.6 and 2.7).
#[test]
fn a_cell_that_each_branch_fills_inside_a_block_is_full_after_it() {
    accepted(&lus_testkit::program!(
        "a_cell_that_each_branch_fills_inside_a_block_is_full_after_it"
    ));
}

#[test]
fn a_match_whose_branches_never_return_owes_no_token() {
    accepted(&lus_testkit::program!(
        "a_match_whose_branches_never_return_owes_no_token"
    ));
    accepted(&lus_testkit::program!(
        "a_match_whose_branches_never_return_owes_no_token_2"
    ));
}

/// A block that binds a call through a function value gives a new value
/// (`lang.md` 2.7): the binding of the block has no definition, so its
/// two fields are two values the checker cannot see equal, and a mention of
/// it is no copy of the call.
#[test]
fn a_block_that_binds_a_call_that_is_no_term_is_a_new_value() {
    let opaque = run(&lus_testkit::program!(
        "a_block_that_binds_a_call_that_is_no_term_is_a_new_value"
    ));
    assert_eq!(opaque.codes, vec!["LUS2001".to_string()], "{}", opaque.text);
    accepted(&lus_testkit::program!(
        "a_block_that_binds_a_call_that_is_no_term_is_a_new_value_2"
    ));
}

/// The same for a branch that binds one: the binding is one value, so two
/// mentions of it are equal.
#[test]
fn a_match_whose_branch_binds_a_call_that_is_no_term_is_a_new_value() {
    accepted(&lus_testkit::program!(
        "a_match_whose_branch_binds_a_call_that_is_no_term_is_a_new_value"
    ));
}

// ---- a block that changes a local from outside it ---------------------------

/// A block whose write to a local from outside it has a value that runs:
/// the operator is bound in front of the write, inside the block, and what
/// it binds around the rest of the block is of the type the block makes,
/// the tuple of its value and of that local (`lang.md` 2.7, 2.12). The
/// second one owes the hole of the sum, and the kernel took it as a term of
/// the wrong type.
#[test]
fn a_block_that_writes_an_outer_local_with_a_value_that_runs() {
    accepted(&lus_testkit::program!(
        "a_block_that_writes_an_outer_local_with_a_value_that_runs"
    ));
}

/// A `match` inside a block whose branch writes a local from outside both,
/// read after the block, with the block a statement, the value of a
/// binding, or the last expression. The block reads the local from the
/// tuple the `match` left, and the `match` is not written again where the
/// program reads the local (`lang.md` 2.6, 2.7): it was an error inside the
/// compiler.
#[test]
fn a_match_in_a_block_that_writes_an_outer_local_is_read_after_the_block() {
    accepted(&lus_testkit::program!(
        "a_match_in_a_block_that_writes_an_outer_local_is_read_after_the_block"
    ));
}

/// A `match` inside an expression whose one branch writes a local from
/// outside it and whose other ends in an operator: the operator is bound
/// in front of that branch's value, around the tuple the branch gives
/// (`lang.md` 2.6, 2.12).
#[test]
fn a_match_inside_an_expression_whose_other_branch_ends_in_an_operator() {
    accepted(&lus_testkit::program!(
        "a_match_inside_an_expression_whose_other_branch_ends_in_an_operator"
    ));
}

/// A block with a binding with exits that writes a local from outside it:
/// each branch after `else` ends the block with a value of it, so it leaves
/// the local as that path left it, as the last expression does (`lang.md`
/// 2.7).
#[test]
fn a_block_with_a_binding_with_exits_writes_an_outer_local() {
    accepted(&lus_testkit::program!(
        "a_block_with_a_binding_with_exits_writes_an_outer_local"
    ));
}

/// A block, a `match` and a block whose write stands in a branch of a
/// binding each change the type of a local from outside them: the local
/// leaves with the type the write gave it, and its proof says so after
/// (`lang.md` 2.6, 2.7).
#[test]
fn a_write_that_changes_the_type_of_an_outer_local_leaves_with_that_type() {
    accepted(&lus_testkit::program!(
        "a_write_that_changes_the_type_of_an_outer_local_leaves_with_that_type"
    ));
}

/// A write that gives an outer local a type that names a value of the
/// block does not leave the block: "give it in the value of the branch"
/// (`lang.md` 2.6, LUS4023).
#[test]
fn a_type_that_names_a_local_of_the_block_does_not_leave_it() {
    let out = run(&lus_testkit::program!(
        "a_type_that_names_a_local_of_the_block_does_not_leave_it"
    ));
    assert_eq!(out.codes, vec!["LUS4023".to_string()], "{}", out.text);
    assert!(
        out.text
            .contains("`q` leaves with a type that names what only the branch has"),
        "{}",
        out.text
    );
}

/// Branches that leave a local with two types disagree: each is checked
/// against the type the first leaves it with (`lang.md` 2.6).
#[test]
fn branches_that_leave_a_local_with_two_types_are_refused() {
    let out = run(&lus_testkit::program!(
        "branches_that_leave_a_local_with_two_types_are_refused"
    ));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// The same with a token in scope: the branch after `else` is an end of the
/// block and a branch of the binding's `match`, which is one `match`, so it
/// leaves the block's tuple once (`lang.md` 2.6, 2.7).
#[test]
fn a_block_with_a_binding_with_exits_writes_an_outer_local_beside_a_token() {
    accepted(&lus_testkit::program!(
        "a_block_with_a_binding_with_exits_writes_an_outer_local_beside_a_token"
    ));
}

/// In an erased position a write changes a local bound there, and a
/// `match` or a block that changes one, inside a block or inside an
/// argument, is bound in front of its statement there as anywhere
/// (`lang.md` 2.7).
#[test]
fn a_change_inside_an_erased_value_is_bound_in_front_there() {
    accepted(&lus_testkit::program!(
        "a_change_inside_an_erased_value_is_bound_in_front_there"
    ));
}

/// An operator in a statement of a block in an erased position is bound in
/// front of that statement, which is erased too, so nothing runs: in the
/// value of a binding written `ghost`, and in a block inside a type
/// (`lang.md` 2.12).
#[test]
fn an_operator_in_a_statement_of_an_erased_block_is_bound_in_front_of_it() {
    accepted(&lus_testkit::program!(
        "an_operator_in_a_statement_of_an_erased_block_is_bound_in_front_of_it"
    ));
}
