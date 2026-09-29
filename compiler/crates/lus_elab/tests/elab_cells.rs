//! Cells, paths, twins and writes (`lang.md` 2.10) against the real prelude
//! and machine of `std/`, and a `memory` that declares the pointer as the
//! library does.

mod elab_lib;

use elab_lib::Out;

/// The prelude of the library.
const PRELUDE: &str = include_str!("../../../../std/prelude.lus");

/// The machine module of the library.
const MACHINE: &str = include_str!("../../../../std/machine.lus");

/// `memory` as far as a cell needs it: the regions and the pointer.
const MEMORY: &str = "\
pub extern Region: 0 Type;
pub extern heap: Region;
pub extern static: Region;
pub extern Ptr: function (T: 1 Type, id: Region = heap) -> 1 Type;
";

/// The records the tests put in cells.
const RECORDS: &str = "\
pub Node = type { pub Node(item: u64, next: u64) };
pub Held = 1 type { pub Held(item: u64) };
";

/// `main.lus` over the library's prelude and machine and that `memory`.
fn with_memory(text: &str) -> Out {
    let main = format!("(Ptr, static) = std.memory;\n\n{RECORDS}\n{text}");
    lus_testkit::with_big_stack(move || {
        elab_lib::as_written(&[
            ("lib/prelude.lus", PRELUDE),
            ("lib/machine.lus", MACHINE),
            ("lib/memory.lus", MEMORY),
            ("main.lus", &main),
        ])
    })
}

/// The code and the message of every error of a run: of the elaborator,
/// and of the passes over the core it made.
fn messages(out: &Out) -> Vec<(String, String)> {
    out.diagnostics
        .iter()
        .chain(out.passes.iter())
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect()
}

/// The dumped definition of that name.
fn defined(out: &Out, name: &str) -> String {
    let head = format!("{name} = ");
    out.dump
        .lines()
        .filter(|line| line.starts_with(&head))
        .collect::<Vec<&str>>()
        .join("\n")
}

// ---- places from paths --------------------------------------------------------

#[test]
fn a_read_of_a_pointee_is_a_read_of_its_cell() {
    let out = with_memory("pub f = function (p: Ptr(u64, static)) -> u64 { p.deref };\n");
    assert_eq!(messages(&out), Vec::new());
    // The read is of the cell `p` points to, whichever word the printer
    // writes for it.
    let body = defined(&out, "f");
    assert!(
        body.ends_with("{ p.deref; }") || body.ends_with("{ p.val; }"),
        "{body}"
    );
}

#[test]
fn a_field_step_goes_through_the_pointer() {
    let out = with_memory("pub f = function (p: Ptr(Node, static)) -> u64 { p.item };\n");
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_field_step_goes_through_a_pointer_to_a_pointer() {
    let out =
        with_memory("pub f = function (pp: Ptr(Ptr(Node, static), static)) -> u64 { pp.item };\n");
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_deref_before_a_field_says_to_write_the_field() {
    let out = with_memory("pub f = function (p: Ptr(Node, static)) -> u64 { p.deref.item };\n");
    assert_eq!(
        messages(&out),
        vec![(
            "LUS2011".to_string(),
            "write `p.item`: the step goes through the pointer".to_string()
        )]
    );
}

#[test]
fn a_deref_of_what_is_no_pointer_points_to_nothing() {
    let out = with_memory("pub f = function (n: u64) -> u64 { n.deref };\n");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert!(
        out.messages()
            .iter()
            .any(|message| message.contains("`n` points to nothing")),
        "{:?}",
        out.messages()
    );
}

// ---- twins ------------------------------------------------------------------

#[test]
fn a_pointee_is_full_on_entry_when_no_fact_states_it() {
    // The hidden value inside the full twin is what an erased read of the
    // cell is, so the fact holds by reflexivity.
    let out = with_memory(
        "pub f = function (p: Ptr(u64), n: 0 u64, same: Eq(p.deref, .Init(n))) -> Ptr(u64) {\n\
         m = p.deref;\n\
         p\n\
         };\n\
         pub g = function (p: Ptr(u64)) -> Ptr(u64) { m = p.deref; p };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_fact_about_a_pointee_reads_its_twin() {
    let out = with_memory(
        "pub f = function (p: Ptr(u64), n: 0 u64, full: Eq(p.deref, .Init(n))) -> Eq(p.deref, .Init(n)) { full };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_call_hands_its_twin_over() {
    let out = with_memory(
        "pub get = function (p: Ptr(u64)) -> Ptr(u64) { m = p.deref; p };\n\
         pub f = function (p: Ptr(u64)) -> Ptr(u64) { get(p) };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_static_pointee_has_no_twin() {
    let out = with_memory("pub f = function (p: Ptr(u64, static)) -> u64 { p.deref };\n");
    assert_eq!(messages(&out), Vec::new());
    assert!(!out.dump.contains("Content"), "{}", out.dump);
}

// ---- reads and writes of a cell -----------------------------------------------

#[test]
fn a_write_to_a_pointee_is_a_write_and_the_twin_is_full_after_it() {
    let out = with_memory(
        "pub f = function (p: Ptr(u64), n: u64) -> Ptr(u64) {\n\
         mut p.deref = n;\n\
         known: Eq(p.deref, .Init(n)) = .Refl;\n\
         p\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_write_to_a_field_of_a_record_in_memory_rebinds_the_whole_record() {
    let out = with_memory(
        "pub f = function (p: Ptr(Node), n: u64) -> Ptr(Node) {\n\
         mut p.item = n;\n\
         known: Eq(p.item, n) = .Refl;\n\
         p\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_read_of_a_linear_pointee_empties_its_twin() {
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (p: Ptr(Held)) -> Ptr(Held) {\n\
         held = p.deref;\n\
         gone: Eq(p.deref, .Uninit) = .Refl;\n\
         n = consume(h = held);\n\
         p\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_write_of_the_wrong_type_is_refused() {
    let out = with_memory("pub f = function (p: Ptr(u64), n: Node) { mut p.deref = n; };\n");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
}
