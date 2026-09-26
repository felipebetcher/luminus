//! Paths on a pointer and on a permission (`lang.md` 2.10).
//!
//! The two names the checker knows for a record in memory are written as the
//! source writes them, so that `Ptr`, `CellPerm` and the state of a cell are
//! the declarations a program reads from `memory`, and the operations that
//! move a field from one state to the other are the ones that file declares.

mod elab_lib;

use elab_lib::Out;

/// The prelude these tests read. `Eq` is what a program binds to learn what a
/// stored value is (`lang.md` 2.10).
const PRELUDE: &str = "\
pub axiom Nat: Type;
pub axiom Unit: Type;

pub Eq = type Eq(T: Type, left: T, right: T) {
    pub refl: Eq(T, left, left);
};
";

/// The machine module: `u64` is an `extern`, so it has a size.
const MACHINE: &str = "pub extern u64: Type;\n";

/// `memory` as far as a path needs it: an address, the state of a cell, a
/// permission, and the two operations that fill a cell and empty it.
const MEMORY: &str = "\
pub extern Ptr: function (T: Type) -> Type;

pub CellState = type (T: Type) {
    pub uninit;
    pub init(value: T);
};

pub Fraction = type Fraction {
    pub whole;
};

pub axiom CellPerm: function (T: Type, ptr: Ptr(T), state: CellState(T), part: Fraction) -> Type;

pub extern write: function (
    T: Type,
    * ptr: Ptr(T),
    1 perm: CellPerm(T, ptr, uninit, whole),
    1 value: T,
) -> CellPerm(T, ptr, init(value), whole);

pub axiom clear_cell: function (
    T: Type,
    ptr: Ptr(T),
    stored: T,
    1 perm: CellPerm(T, ptr, init(stored), whole),
) -> CellPerm(T, ptr, uninit, whole);
";

/// The record every test puts in a cell: two fields, each one word.
const NODE: &str = "\
Node = type Node {
    node(* item: u64, * next: u64);
};
";

/// `main.lus` with that prelude, that machine and that `memory`.
fn with_memory(text: &str) -> Out {
    let main = format!("import memory (Ptr, CellPerm, write, clear_cell);\n\n{NODE}\n{text}");
    elab_lib::files(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("main.lus", &main),
    ])
}

/// The body of the definition a test is about, which is the last line of the
/// dump.
fn body(out: &Out) -> String {
    out.dump
        .lines()
        .last()
        .map(|line| line.to_string())
        .unwrap_or_default()
}

/// The declared type of that definition, which is the line in front of it.
fn declared(out: &Out) -> String {
    let lines: Vec<&str> = out.dump.lines().collect();
    lines
        .get(lines.len().saturating_sub(2))
        .map(|line| (*line).to_string())
        .unwrap_or_default()
}

// ---- a path on a pointer ----------------------------------------------------

#[test]
#[ignore = "waits for places, literals and allocation (lang.md 2.10)"]
fn a_field_of_an_address_is_the_address_of_that_field() {
    let out =
        with_memory("pub go = function (* ptr: Ptr(Node)) -> Ptr(u64) {\n    ptr.item;\n};\n");
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(
        declared(&out),
        "go : function (* ptr: Ptr(Node)) -> Ptr(u64)"
    );
    assert_eq!(body(&out), "go = function (* ptr: Ptr(Node)) { ptr.item; }");
}

// ---- a path on a permission -------------------------------------------------

#[test]
#[ignore = "waits for places, literals and allocation (lang.md 2.10)"]
fn a_field_that_was_written_makes_the_whole_permission_again() {
    // The cell held `node(first, second)`; after the write it holds
    // `node(value, second)`, and the whole permission says so (`lang.md`
    // 2.10).
    let out = with_memory(
        "pub go = function (\n\
        \x20   * ptr: Ptr(Node),\n\
        \x20   * first: u64,\n\
        \x20   * second: u64,\n\
        \x20   * value: u64,\n\
        \x20   1 perm: CellPerm(Node, ptr, init(node(first, second)), whole),\n\
         ) -> CellPerm(Node, ptr, init(node(value, second)), whole) {\n\
        \x20   perm.item = write(ptr.item, clear_cell(perm.item), value);\n\
        \x20   perm;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    // The field the write moved is the binding the rebind made, and the field
    // that stayed is still read out of the permission.
    let body = body(&out);
    assert!(body.contains("join(_, perm.next)"), "{body}");
    let declared = declared(&out);
    assert!(
        declared.ends_with("-> CellPerm(Node, ptr, init(Node, node(value, second)), whole)"),
        "{declared}"
    );
}

#[test]
#[ignore = "waits for places, literals and allocation (lang.md 2.10)"]
fn a_permission_whose_every_field_was_emptied_is_empty_as_a_whole() {
    // Both fields are plain data; emptied one by one, they make the cell
    // empty (`lang.md` 2.10), which is what frees it.
    let out = with_memory(
        "pub go = function (\n\
        \x20   * ptr: Ptr(Node),\n\
        \x20   * first: u64,\n\
        \x20   * second: u64,\n\
        \x20   1 perm: CellPerm(Node, ptr, init(node(first, second)), whole),\n\
         ) -> CellPerm(Node, ptr, uninit, whole) {\n\
        \x20   perm.item = clear_cell(perm.item);\n\
        \x20   perm.next = clear_cell(perm.next);\n\
        \x20   perm;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    let body = body(&out);
    assert!(body.contains("join(_, _'1)"), "{body}");
    let declared = declared(&out);
    assert!(
        declared.ends_with("-> CellPerm(Node, ptr, uninit(Node), whole)"),
        "{declared}"
    );
}

#[test]
#[ignore = "waits for places, literals and allocation (lang.md 2.10)"]
fn a_state_the_program_takes_apart_with_an_equation_reaches_the_field() {
    // The state is a variable until `refl = same;` says what it is; from
    // there on the type of the permission names the fields (`lang.md` 2.10).
    let out = with_memory(
        "pub go = function (\n\
        \x20   * ptr: Ptr(Node),\n\
        \x20   stored: Node,\n\
        \x20   * first: u64,\n\
        \x20   * second: u64,\n\
        \x20   same: Eq(Node, stored, node(first, second)),\n\
        \x20   1 perm: CellPerm(Node, ptr, init(stored), whole),\n\
         ) -> CellPerm(u64, ptr.item, uninit, whole) {\n\
        \x20   refl = same;\n\
        \x20   clear_cell(perm.item);\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    let body = body(&out);
    assert!(
        body.contains("clear_cell(u64, ptr.item, first, perm.item)"),
        "{body}"
    );
}

#[test]
#[ignore = "waits for places, literals and allocation (lang.md 2.10)"]
fn a_state_that_is_not_taken_apart_says_which_binding_to_write() {
    let out = with_memory(
        "pub go = function (\n\
        \x20   * ptr: Ptr(Node),\n\
        \x20   stored: Node,\n\
        \x20   1 perm: CellPerm(Node, ptr, init(stored), whole),\n\
         ) -> CellPerm(u64, ptr.item, uninit, whole) {\n\
        \x20   clear_cell(perm.item);\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2007".to_string()]);
    assert_eq!(out.field("state"), vec!["init(stored)".to_string()]);
    assert_eq!(
        out.field("binding"),
        vec!["node(item, next) = stored;".to_string()]
    );
}

// ---- a field that occupies no cell ------------------------------------------

/// Two more records: one with a field whose type has no size, and one whose
/// fields are the ones a growable array holds — a number, an erased equation
/// about it, and an owned witness whose type has no size and mentions it.
const NO_CELL: &str = "\
Held = type Held {
    held(* item: u64, * nothing: Unit);
};

Block = type Block(n: u64) {
    block;
};

Vect = type Vect {
    vect(* len: u64, len_ok: Eq(u64, len, len), 1 block: Block(len));
};
";

/// `main.lus` with those records in front of the text.
fn with_no_cell(text: &str) -> Out {
    with_memory(&format!("{NO_CELL}\n{text}"))
}

#[test]
#[ignore = "waits for places, literals and allocation (lang.md 2.10)"]
fn a_field_that_occupies_no_cell_is_no_part_of_the_usage_of_a_permission() {
    // `nothing` has no size, so it is part of the stored value and has no path
    // in memory (`lang.md` 2.10): nothing of it is there to be used, and the
    // permission is used by the one field of it that has a cell.
    let out = with_no_cell(
        "pub go = function (\n\
        \x20   * ptr: Ptr(Held),\n\
        \x20   * first: u64,\n\
        \x20   gap: Unit,\n\
        \x20   1 perm: CellPerm(Held, ptr, init(held(first, gap)), whole),\n\
         ) -> CellPerm(Held, ptr, init(held(7, gap)), whole) {\n\
        \x20   perm.item = write(ptr.item, clear_cell(perm.item), 7);\n\
        \x20   perm;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), Vec::<String>::new());
}

#[test]
#[ignore = "waits for places, literals and allocation (lang.md 2.10)"]
fn a_record_whose_other_fields_have_no_cell_is_read_through_its_one_path() {
    // `len_ok` is erased and `block` has no size, so `len` is the whole of the
    // record in memory: emptying it empties the cell (`lang.md` 2.10).
    let out = with_no_cell(
        "pub go = function (\n\
        \x20   * ptr: Ptr(Vect),\n\
        \x20   * first: u64,\n\
        \x20   proof: Eq(u64, first, first),\n\
        \x20   held: Block(first),\n\
        \x20   1 perm: CellPerm(Vect, ptr, init(vect(first, proof, held)), whole),\n\
         ) -> CellPerm(Vect, ptr, uninit, whole) {\n\
        \x20   perm.len = clear_cell(perm.len);\n\
        \x20   perm;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), Vec::<String>::new());
    let declared = declared(&out);
    assert!(
        declared.ends_with("-> CellPerm(Vect, ptr, uninit(Vect), whole)"),
        "{declared}"
    );
}

#[test]
#[ignore = "waits for places, literals and allocation (lang.md 2.10)"]
fn a_field_with_a_cell_beside_one_with_none_is_still_used_once() {
    // The field that has a cell is emptied twice, which is one path of a
    // linear permission used twice (`lang.md` 1.1).
    let out = with_no_cell(
        "pub go = function (\n\
        \x20   * ptr: Ptr(Held),\n\
        \x20   * first: u64,\n\
        \x20   gap: Unit,\n\
        \x20   1 perm: CellPerm(Held, ptr, init(held(first, gap)), whole),\n\
         ) -> tuple (\n\
        \x20   1 one: CellPerm(u64, ptr.item, uninit, whole),\n\
        \x20   1 other: CellPerm(u64, ptr.item, uninit, whole),\n\
         ) {\n\
        \x20   (clear_cell(perm.item), clear_cell(perm.item));\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), vec!["LUS4001".to_string()]);
}
