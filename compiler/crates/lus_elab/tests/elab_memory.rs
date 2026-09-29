//! Paths on a pointer over the smallest library that has one (`lang.md`
//! 2.10): a prelude with no content, and a `memory` that declares `Ptr` and
//! the static region. A static cell has no twin, so nothing of the content
//! of a cell is needed to read it.
//!
//! The permissions this file used to check, a `CellPerm` beside each
//! pointer, are gone from the language: the content of a cell is its twin,
//! which `elab_cells.rs` checks against the library's prelude.

mod elab_lib;

use elab_lib::Out;

/// `memory` as far as a static pointer needs it.
const MEMORY: &str = "\
pub extern Region: 0 Type;
pub extern heap: Region;
pub extern static: Region;
pub extern Ptr: function (T: 1 Type, id: Region = heap) -> 1 Type;
";

/// The record every test puts in a cell: two fields, each one word.
const NODE: &str = "pub Node = type { pub Node(item: u64, next: u64) };\n";

/// `main.lus` with that `memory`.
fn with_memory(text: &str) -> Out {
    let main = format!("(Ptr, static) = std.memory;\n\n{NODE}\n{text}");
    elab_lib::files(&[("lib/memory.lus", MEMORY), ("main.lus", &main)])
}

/// The dumped body of `f`.
fn body(out: &Out) -> String {
    out.dump
        .lines()
        .filter(|line| line.starts_with("f = "))
        .collect::<Vec<&str>>()
        .join("\n")
}

#[test]
fn a_field_of_a_pointer_is_a_read_of_the_cell_of_that_field() {
    let out = with_memory("pub f = function (p: Ptr(Node, static)) -> u64 { p.next };\n");
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), Vec::<String>::new());
    assert!(body(&out).ends_with(".next; }"), "{}", body(&out));
}

#[test]
fn a_field_of_a_pointer_to_a_pointer_goes_through_both() {
    let out =
        with_memory("pub f = function (pp: Ptr(Ptr(Node, static), static)) -> u64 { pp.item };\n");
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), Vec::<String>::new());
}

#[test]
fn a_field_a_record_does_not_have_is_no_field_of_its_cell() {
    let out = with_memory("pub f = function (p: Ptr(Node, static)) -> u64 { p.third };\n");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
}

#[test]
fn an_index_on_what_is_no_array_is_refused() {
    let out = with_memory("pub f = function (p: Ptr(Node, static)) -> u64 { p[0] };\n");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
}
