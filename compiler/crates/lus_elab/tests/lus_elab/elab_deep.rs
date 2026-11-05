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
        "public f = function (given: Option(Array(u64, 5000))) -> u64 {\n\
         \x20   data: Array(u64, 5000) = [6; 5000];\n\
         \x20   got = match given {\n\
         \x20       .Some(value = values) { values[4999] }\n\
         \x20       .None { 0 }\n\
         \x20   };\n\
         \x20   xor(a = got, b = data[0]).result\n\
         };\n",
    );
}

/// The access the call takes lies 18 fields deep in `deep`. The search
/// reads every field of a value, however deep, so it finds it.
#[test]
fn a_token_18_fields_deep_is_found() {
    let types: String = (1..=18)
        .map(|at| format!("public L{at} = (inner: L{});\n", at - 1))
        .collect();
    let path = format!("deep{}", ".inner".repeat(18));
    accepted(
        FILE,
        "a_token_18_fields_deep_is_found",
        &format!(
            "public external drop: function (at: Pointer(u64), x: ghost u64, access: Access(at, x)) -> Unit;\n\
             public L0 = (at: Pointer(u64), x: ghost u64, access: Access(at, x));\n\
             {types}\
             public f = function (deep: L18) -> Unit {{ drop(at = {path}.at) }};\n"
        ),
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
        "public external peek: function (at: Pointer(u64), c: Content(u64), access: Access(at, c, part = _))\n\
         \x20   -> (value: u64, access);\n\
         public Chain = ghost type { Link(next: Self) };\n\
         public g = function (c: Chain, at: Pointer(u64), x: ghost u64, access: Access(at, x))\n\
         \x20   -> (value: u64, access) {\n\
         \x20   (value = v) = peek(at);\n\
         \x20   (value = v)\n\
         };\n",
    );
}
