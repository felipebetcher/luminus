//! The copies of a held value that the lowering drops (`lang.md` 5): each
//! program is written in the text form, the pass runs on it with the roles
//! the lowering would give its parameters, and the copies left are counted.

use lus_backend::lower::elide::{Role, Roles, elide};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{FuncId, Program};

/// Reads a program in the text form. A text that does not read is a mistake
/// in the test itself.
fn program(text: &str) -> Program {
    match parse_program(text) {
        Ok(program) => program,
        Err(found) => {
            let lines: Vec<String> = found.iter().map(|error| error.to_string()).collect();
            panic!("this text does not read:\n{text}\n{}", lines.join("\n"));
        }
    }
}

/// The program after the pass, with these roles for the parameters of its
/// first function. It still verifies.
fn elided(text: &str, roles: &[Role]) -> String {
    let mut program = program(text);
    let mut all = Roles::new();
    all.insert(FuncId::new(0), roles.to_vec());
    elide(&mut program, &all);
    let printed = print_program(&program);
    assert!(verify(&program).is_ok(), "{printed}");
    printed
}

/// How many times the text calls `memcpy` or `memmove`.
fn copies(text: &str) -> usize {
    text.matches("callsymbol memcpy(").count() + text.matches("callsymbol memmove(").count()
}

const HEAD: &str = "symbol memcpy(ptr, const ptr, i64) -> ptr\n\
                    symbol memmove(ptr, const ptr, i64) -> ptr\n";

#[test]
fn an_array_made_for_the_result_is_made_in_the_callers_slot() {
    let text = format!(
        "{HEAD}\
function made(v0: ptr) -> () {{
b0(v0: ptr):
    v1 = slot [i64; 5000]
    v2 = const 0
    v3 = const 7
    v4 = elemaddr inbounds v1, i64, v2
    store v4, v3
    v5 = sizeof [i64; 5000]
    v6 = callsymbol memcpy(v0, v1, v5)
    return
}}
"
    );
    let found = elided(&text, &[Role::Out]);
    assert_eq!(copies(&found), 0, "{found}");
    assert!(found.contains("elemaddr inbounds v0"), "{found}");
    // With no role the slot is no result, and the copy stays.
    assert_eq!(copies(&elided(&text, &[Role::Other])), 1);
}

#[test]
fn a_cell_written_once_from_a_held_parameter_is_the_parameter() {
    let text = format!(
        "{HEAD}\
function reads(v0: ptr) -> (i64) {{
b0(v0: ptr):
    v1 = slot [i64; 5000]
    v2 = sizeof [i64; 5000]
    v3 = callsymbol memcpy(v1, v0, v2)
    v4 = slot [i64; 5000]
    v5 = sizeof [i64; 5000]
    v6 = callsymbol memcpy(v4, v1, v5)
    v7 = const 4999
    v8 = elemaddr inbounds v4, i64, v7
    v9 = load v8 : i64
    return v9
}}
"
    );
    let found = elided(&text, &[Role::Held]);
    assert_eq!(copies(&found), 0, "{found}");
    assert!(found.contains("elemaddr inbounds v0"), "{found}");
    // A parameter nothing says is held may change while the cell is read.
    assert_eq!(copies(&elided(&text, &[Role::Other])), 1);
}

#[test]
fn a_cell_written_after_it_is_filled_from_a_block_read_after_is_a_copy() {
    let text = format!(
        "{HEAD}\
function writes(v0: ptr) -> (i64) {{
b0(v0: ptr):
    v1 = slot [i64; 5000]
    v2 = sizeof [i64; 5000]
    v3 = callsymbol memcpy(v1, v0, v2)
    v4 = const 0
    v5 = const 9
    v6 = elemaddr inbounds v1, i64, v4
    store v6, v5
    v7 = elemaddr inbounds v0, i64, v4
    v8 = load v7 : i64
    return v8
}}
"
    );
    assert_eq!(copies(&elided(&text, &[Role::Held])), 1);
}

#[test]
fn a_cell_filled_by_the_last_use_of_a_slot_is_that_slot() {
    let text = format!(
        "{HEAD}\
function moved() -> (i64) {{
b0():
    v0 = slot [i64; 5000]
    v1 = const 0
    v2 = const 7
    v3 = elemaddr inbounds v0, i64, v1
    store v3, v2
    v4 = slot [i64; 5000]
    v5 = sizeof [i64; 5000]
    v6 = callsymbol memcpy(v4, v0, v5)
    v7 = const 9
    v8 = elemaddr inbounds v4, i64, v1
    store v8, v7
    v9 = load v8 : i64
    return v9
}}
"
    );
    assert_eq!(copies(&elided(&text, &[])), 0);
}

#[test]
fn a_slot_read_after_the_copy_out_of_it_keeps_the_copy() {
    let text = format!(
        "{HEAD}\
function both() -> (i64) {{
b0():
    v0 = slot [i64; 5000]
    v1 = const 0
    v2 = const 7
    v3 = elemaddr inbounds v0, i64, v1
    store v3, v2
    v4 = slot [i64; 5000]
    v5 = sizeof [i64; 5000]
    v6 = callsymbol memcpy(v4, v0, v5)
    v7 = const 9
    v8 = elemaddr inbounds v4, i64, v1
    store v8, v7
    v9 = load v3 : i64
    return v9
}}
"
    );
    assert_eq!(copies(&elided(&text, &[])), 1);
}

#[test]
fn a_slot_filled_again_each_turn_is_read_in_the_turn_that_filled_it() {
    // The state is written at the end of each turn, after the last read of
    // the slot filled from it at the start: that slot is the state.
    let text = format!(
        "{HEAD}\
function turns(v0: ptr) -> (i64) {{
b0(v0: ptr):
    v1 = slot [i64; 5000]
    v2 = sizeof [i64; 5000]
    v3 = callsymbol memmove(v1, v0, v2)
    v4 = const 0
    jump b1(v4)
b1(v5: i64):
    v6 = slot [i64; 5000]
    v7 = sizeof [i64; 5000]
    v8 = callsymbol memcpy(v6, v1, v7)
    v9 = elemaddr inbounds v6, i64, v5
    v10 = load v9 : i64
    v11 = const 3
    v12 = int addnuw i64 v5, v11
    v13 = sizeof [i64; 5000]
    v14 = callsymbol memmove(v1, v0, v13)
    jump b1(v12)
}}
"
    );
    let found = elided(&text, &[Role::Held]);
    assert!(!found.contains("memcpy(v6"), "{found}");
    // Read after the write in the same turn, the slot is a copy.
    let late = text.replace(
        "    v9 = elemaddr inbounds v6, i64, v5\n    v10 = load v9 : i64\n",
        "",
    );
    let late = late.replace(
        "    jump b1(v12)\n",
        "    v9 = elemaddr inbounds v6, i64, v5\n    v10 = load v9 : i64\n    jump b1(v12)\n",
    );
    assert!(elided(&late, &[Role::Held]).contains("memcpy(v6"));
}

/// A function that reads the count and the last item of a record cell of a
/// count and a held array, filled from its parameters, with `rest` after the
/// fill.
fn counted(rest: &str) -> String {
    format!(
        "{HEAD}\
layout Counted = struct {{ i64, [i64; 5000] }}

function last(v0: i64, v1: ptr) -> (i64) {{
b0(v0: i64, v1: ptr):
    v2 = slot Counted
    v3 = fieldaddr v2, Counted, 0
    store v3, v0
    v4 = fieldaddr v2, Counted, 1
    v5 = sizeof [i64; 5000]
    v6 = callsymbol memcpy(v4, v1, v5)
{rest}    v7 = fieldaddr v2, Counted, 0
    v8 = load v7 : i64
    v9 = fieldaddr v2, Counted, 1
    v10 = const 4999
    v11 = elemaddr inbounds v9, i64, v10
    v12 = load v11 : i64
    v13 = int xor i64 v8, v12
    return v13
}}
"
    )
}

#[test]
fn a_held_array_of_a_record_cell_filled_from_a_held_parameter_is_the_parameter() {
    let found = elided(&counted(""), &[Role::Other, Role::Held]);
    assert_eq!(copies(&found), 0, "{found}");
    assert!(found.contains("elemaddr inbounds v1, i64, v10"), "{found}");
    // The count stays in the cell.
    assert!(found.contains("store v3, v0"), "{found}");
    // A parameter nothing says is held may change while the cell is read.
    assert_eq!(
        copies(&elided(&counted(""), &[Role::Other, Role::Other])),
        1
    );
}

#[test]
fn a_held_array_of_a_record_cell_written_after_it_is_filled_is_a_copy() {
    let rest = "    v20 = fieldaddr v2, Counted, 1\n    v21 = const 0\n    \
                v22 = elemaddr inbounds v20, i64, v21\n    store v22, v0\n";
    assert_eq!(
        copies(&elided(&counted(rest), &[Role::Other, Role::Held])),
        1
    );
}

#[test]
fn a_record_cell_whose_other_field_reaches_past_itself_keeps_the_copy() {
    // Eight bytes past the count is the held array.
    let rest = "    v20 = fieldaddr v2, Counted, 0\n    v21 = const 8\n    \
                v22 = offset v20, v21\n    v23 = load v22 : i64\n";
    assert_eq!(
        copies(&elided(&counted(rest), &[Role::Other, Role::Held])),
        1
    );
    // The address of the whole cell kept elsewhere may be read through.
    let kept = "    v20 = slot ptr\n    store v20, v2\n";
    assert_eq!(
        copies(&elided(&counted(kept), &[Role::Other, Role::Held])),
        1
    );
}

#[test]
fn two_held_arrays_of_a_record_cell_are_each_their_parameter() {
    let text = format!(
        "{HEAD}\
layout Pair = struct {{ [i64; 3000], [i64; 3000] }}

function ends(v0: ptr, v1: ptr) -> (i64) {{
b0(v0: ptr, v1: ptr):
    v2 = slot Pair
    v3 = fieldaddr v2, Pair, 0
    v4 = sizeof [i64; 3000]
    v5 = callsymbol memcpy(v3, v0, v4)
    v6 = fieldaddr v2, Pair, 1
    v7 = sizeof [i64; 3000]
    v8 = callsymbol memcpy(v6, v1, v7)
    v9 = const 2999
    v10 = fieldaddr v2, Pair, 0
    v11 = elemaddr inbounds v10, i64, v9
    v12 = load v11 : i64
    v13 = fieldaddr v2, Pair, 1
    v14 = elemaddr inbounds v13, i64, v9
    v15 = load v14 : i64
    v16 = int xor i64 v12, v15
    return v16
}}
"
    );
    let found = elided(&text, &[Role::Held, Role::Held]);
    assert_eq!(copies(&found), 0, "{found}");
    assert!(found.contains("elemaddr inbounds v0, i64, v9"), "{found}");
    assert!(found.contains("elemaddr inbounds v1, i64, v9"), "{found}");
}
