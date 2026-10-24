//! Large and deep values in the search for tokens and at the end of a
//! branch (`lang.md` 4.6, 2.6). A limit of the compiler met there is
//! LUS9002, never an answer about the program.

mod std_lib;

use std_lib::{accepted, refused};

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
        "pub f = function (given: Option(Array(u64, 5000))) -> u64 {\n\
         \x20   data: Array(u64, 5000) = [6; 5000];\n\
         \x20   got = match given {\n\
         \x20       .Some(value = values) { values[4999] }\n\
         \x20       .None { 0 }\n\
         \x20   };\n\
         \x20   got ^ data[0]\n\
         };\n",
    );
}

/// The access the call asks lies 18 fields deep in `deep`, past the 16 the
/// search reads: that is a limit of the compiler, LUS9002 with a note, and
/// not the error of a token that is not in scope.
#[test]
fn a_token_past_the_depth_the_search_reads_is_a_limit() {
    let types: String = (1..=18)
        .map(|at| format!("pub L{at} = (inner: L{});\n", at - 1))
        .collect();
    let path = format!("deep{}", ".inner".repeat(18));
    refused(
        FILE,
        "a_token_past_the_depth_the_search_reads_is_a_limit",
        "LUS9002",
        &format!(
            "pub extern peek: function (at: Ref(u64), c: Content(u64), access: Access(at, c, part = _))\n\
             \x20   -> (value: u64, access);\n\
             pub L0 = (at: Ref(u64), x: 0 u64, access: Access(at, x));\n\
             {types}\
             pub f = function (deep: L18) -> (value: u64, deep) {{\n\
             \x20   (value = v) = peek(at = {path}.at);\n\
             \x20   (value = v, deep)\n\
             }};\n"
        ),
    );
}
