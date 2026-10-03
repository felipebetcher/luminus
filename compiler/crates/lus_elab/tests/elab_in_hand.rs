//! The two readings of an array (`lang.md` 2.10): an array held at `1` or
//! `*` is `n` values, and a type names it by its name, the list of the
//! contents of its cells, every one full. So it is `Filled` and its bytes are
//! full. An array held at `0` is a list of contents nothing is known of. Each
//! program is checked by the elaborator and then by the kernel.
//!
//! The library is the one of `std/` at the root of the repository.

mod memory_lib;

use memory_lib::{Out, run_over};

const PRELUDE: &str = include_str!("../../../../std/prelude.lus");
const MACHINE: &str = include_str!("../../../../std/machine.lus");
const MEMORY: &str = include_str!("../../../../std/memory.lus");
const EFFECTS: &str = include_str!("../../../../std/effects.lus");
const BYTES: &str = include_str!("../../../../std/bytes.lus");

const NAMES: &str = "\
(Ref, Access) = std.memory;
memory = std.memory;
bytes = std.bytes;
";

fn run(text: &str) -> Out {
    run_over(
        &[
            ("lib/prelude.lus", PRELUDE),
            ("lib/machine.lus", MACHINE),
            ("lib/memory.lus", MEMORY),
            ("lib/effects.lus", EFFECTS),
            ("lib/bytes.lus", BYTES),
        ],
        &format!("{NAMES}{text}"),
    )
}

/// Every pass and the kernel accept the program.
fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The program is refused with `code`, and the error says each of `said`.
fn refused(text: &str, code: &str, said: &[&str]) {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    for one in said {
        assert!(out.text.contains(one), "`{one}` in\n{}", out.text);
    }
}

// ---- `Filled` -------------------------------------------------------------------

/// A parameter of a function that runs is in hand: written into a cell, it
/// is read back whole, which owes that its cells are full.
#[test]
fn a_parameter_in_hand_is_read_back_whole() {
    accepted(
        "pub copy = function (xs: Array(u8, 4)) -> Array(u8, 4) {\n\
         \x20   ys: Array(u8, 4) = xs;\n\
         \x20   ys\n\
         };\n",
    );
}

/// A literal is `contents` of its values where a type names it: written into
/// a cell, it is read back whole.
#[test]
fn a_literal_written_is_read_back_whole() {
    accepted(
        "pub four = function () -> Array(u8, 4) {\n\
         \x20   ys: Array(u8, 4) = [1, 2, 3, 4];\n\
         \x20   ys\n\
         };\n\
         pub zeros = function () -> Array(u8, 4) {\n\
         \x20   zs: Array(u8, 4) = [0; 4];\n\
         \x20   zs\n\
         };\n",
    );
}

/// A binder held at `0` is given a list of contents, and knows nothing of it
/// unless its signature says so. A caller with the array in hand decides
/// what the signature asks; one with an erased array cannot.
#[test]
fn an_erased_binder_takes_the_fullness_its_signature_states() {
    let need = "pub need = function (n: u64, xs: 0 Array(u8, 4), full: Filled(xs)) -> u64 {\n\
                \x20   n\n\
                };\n";
    accepted(&format!(
        "{need}pub caller = function (n: u64, xs: Array(u8, 4)) -> u64 {{\n\
         \x20   need(n, xs = xs)\n\
         }};\n"
    ));
    refused(
        &format!(
            "{need}pub caller = function (n: u64, cells: 0 Array(u8, 4)) -> u64 {{\n\
             \x20   need(n, xs = cells)\n\
             }};\n"
        ),
        "LUS4005",
        &["the cells of `cells` are not written out"],
    );
}

// ---- the bytes of a value in hand ----------------------------------------------

/// The bytes of an array in hand are full: four bytes are a `u32`.
#[test]
fn the_bytes_of_an_array_in_hand_are_an_integer() {
    accepted(
        "pub word = function (xs: Array(u8, 4)) -> u64 {\n\
         \x20   proof: bytes.Valid(u32, bytes.to_bytes(xs)) = _;\n\
         \x20   0\n\
         };\n",
    );
}

/// An erased array is a list of contents: a caller may give `[.Uninit; 4]`.
#[test]
fn the_bytes_of_an_erased_array_are_not_an_integer() {
    refused(
        "pub word = function (cells: 0 Array(u8, 4)) -> u64 {\n\
         \x20   proof: bytes.Valid(u32, bytes.to_bytes(cells)) = _;\n\
         \x20   0\n\
         };\n",
        "LUS3005",
        &["`to_bytes(cells)` is not known to be full"],
    );
}

/// A parameter of an erased function is held at `0`, whatever its mark: it
/// names no value in hand.
#[test]
fn a_parameter_of_an_erased_function_is_not_in_hand() {
    refused(
        "pub word = 0 function (xs: Array(u8, 4)) -> bytes.Valid(u32, bytes.to_bytes(xs)) {\n\
         \x20   _\n\
         };\n",
        "LUS3005",
        &["`to_bytes(xs)` is not known to be full"],
    );
}
