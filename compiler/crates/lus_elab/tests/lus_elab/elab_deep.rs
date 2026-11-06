//! Large and deep values in the search for tokens and at the end of a
//! branch (`lang.md` 4.6, 2.6): each is read to its end, and a limit of the
//! compiler is LUS9002, never an answer about the program.

use crate::std_lib;
use std_lib::accepted;

const FILE: &str = "elab_deep";

/// A cell of 5000 words stays in scope through a branch that reads an
/// array of 5000 words held whole. The access of the cell comes back from
/// the fact that the two are apart with its content `replicate(5000, 6)`,
/// which names nothing of the branch; it leaves the branch as it came.
#[test]
fn a_cell_of_a_long_repeat_leaves_a_branch_that_reads_another_long_array() {
    accepted(
        FILE,
        "a_cell_of_a_long_repeat_leaves_a_branch_that_reads_another_long_array",
        &lus_testkit::program!(
            "a_cell_of_a_long_repeat_leaves_a_branch_that_reads_another_long_array"
        ),
    );
}

/// The access the call takes lies 18 fields deep in `deep`. The search
/// reads every field of a value, however deep, so it finds it.
#[test]
fn a_token_18_fields_deep_is_found() {
    accepted(
        FILE,
        "a_token_18_fields_deep_is_found",
        &lus_testkit::program!("a_token_18_fields_deep_is_found"),
    );
}

/// A value of a type that holds itself is in scope while a token is asked.
/// Its fields have no end, so the search takes it as a candidate and does
/// not go into it, and the token is found elsewhere.
#[test]
fn a_value_of_a_type_that_holds_itself_ends_the_walk() {
    accepted(
        FILE,
        "a_value_of_a_type_that_holds_itself_ends_the_walk",
        &lus_testkit::program!("a_value_of_a_type_that_holds_itself_ends_the_walk"),
    );
}
