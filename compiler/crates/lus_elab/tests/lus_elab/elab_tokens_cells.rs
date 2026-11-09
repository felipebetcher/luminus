//! Memory where an address is a value (`lang.md` 2.10, 2.11 and 4.6), from
//! source: the literals of a `Part`, `.pointer` and `.dereference`, a local with an
//! address, a read and a write through an address, forgetting, a string
//! literal, and an access found by an address that is proved the one asked.
//!
//! Every test runs over one small library, written here under the paths the
//! checker knows its names by: `std.prelude`, `std.fixed_integers`, `std.memory`
//! and `std.effects`, each with the declarations of the library that the
//! programs need, as the library writes them.
//!
//! A program that passes leaves the dump of its core beside this file, and
//! a program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

use crate::elab_lib;
use std::path::PathBuf;

use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_testkit::snapshot;

/// What one run left.
struct Out {
    /// The code of each error, the ones of the elaborator and then the ones
    /// of the passes over the core.
    codes: Vec<String>,
    /// The errors as a reader sees them, in the same order.
    text: String,
    /// The dump of the core of `main.lus`.
    dump: String,
}

/// Elaborates one file over the library and runs the passes over its core.
fn run(text: &str) -> Out {
    let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!(), text));
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    Out {
        codes: diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect(),
        text: diagnostics
            .iter()
            .map(|diag| render_text(diag, &session.sources))
            .collect::<Vec<String>>()
            .join("\n"),
        dump,
    }
}

/// Where the snapshots of this file live: beside its programs.
fn snapshot_path(name: &str) -> PathBuf {
    lus_testkit::suite_dir!().join(name)
}

/// A program that elaborates and that every pass accepts. Its core is the
/// snapshot `name.core`.
fn accepted(name: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.core")), &out.dump);
    out
}

/// A program with one error, of that code. What the error prints is the
/// snapshot `name.txt`.
fn refused(name: &str, code: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.txt")), &out.text);
    out
}

// ---- what passes ----------------------------------------------------------------

/// A local whose `.pointer` is taken is a cell of the frame from its binding
/// (`lang.md` 2.10): `mutable x.pointer.dereference = 7;` writes through its address, the
/// read by name reads through the same access, and the cell ends at the `}`.
#[test]
fn a_local_with_an_address_is_written_through_it_and_read_by_name() {
    let out = accepted(
        "a_local_with_an_address_is_written_through_it_and_read_by_name",
        &lus_testkit::program!("a_local_with_an_address_is_written_through_it_and_read_by_name"),
    );
    assert!(out.dump.contains("cell("), "{}", out.dump);
    assert!(out.dump.contains("end("), "{}", out.dump);
}

/// Two locals are swapped through their addresses by a function that takes
/// two addresses and two accesses (`lang.md` 2.10). Each read of `swap`
/// finds its access by its address, and the caller gives each local its
/// own: the address chooses the candidate.
#[test]
fn two_locals_are_swapped_through_their_addresses() {
    let out = accepted(
        "two_locals_are_swapped_through_their_addresses",
        &lus_testkit::program!("two_locals_are_swapped_through_their_addresses"),
    );
    assert!(
        out.dump
            .contains("swap(one'1.pointer, two'1.pointer, 1, 2,"),
        "{}",
        out.dump
    );
}

/// `allocate` gives an address, its access, empty, and its `Allocation`; a write
/// fills the cell, a read copies the value out, and `deallocate` takes the three
/// back (`lang.md` 2.10 and 4.2). `deallocate` asks the cell `.Uninitialized` and it
/// holds a `u64`, of class `free`: the content is forgotten in front.
#[test]
fn a_cell_is_allocated_written_read_and_freed() {
    let out = accepted(
        "a_cell_is_allocated_written_read_and_freed",
        &lus_testkit::program!("a_cell_is_allocated_written_read_and_freed"),
    );
    assert!(
        out.dump
            .contains("= forget(u64, cell, Initialized(u64, 7),"),
        "{}",
        out.dump
    );
}

/// Reading is knowing (`lang.md` 2.10): the value a read binds is the
/// content read, by conversion, so `.Reflexivity` proves that it is what was
/// written, with no lemma.
#[test]
fn a_value_read_is_the_content_by_conversion() {
    let out = accepted(
        "a_value_read_is_the_content_by_conversion",
        &lus_testkit::program!("a_value_read_is_the_content_by_conversion"),
    );
    assert!(
        out.dump.contains("(value, Reflexivity(u64, 7))"),
        "{}",
        out.dump
    );
}

/// A write over a content of class `free` is a call of `forget` then of
/// `write`, and a cell that holds one is freed as it is: the search writes
/// `forget` in front of the `deallocate` that asks it empty (`lang.md` 2.10).
#[test]
fn a_copyable_content_is_written_over_and_forgotten() {
    let out = accepted(
        "a_copyable_content_is_written_over_and_forgotten",
        &lus_testkit::program!("a_copyable_content_is_written_over_and_forgotten"),
    );
    assert!(
        out.dump
            .contains("= forget(u64, cell, Initialized(u64, 7),"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("= forget(u64, cell, Initialized(u64, 8),"),
        "{}",
        out.dump
    );
}

/// A function gives the address of its local: only the address leaves, and
/// the cell ended at the `}` (`lang.md` 2.10).
#[test]
fn a_function_returns_the_address_of_its_local() {
    let out = accepted(
        "a_function_returns_the_address_of_its_local",
        &lus_testkit::program!("a_function_returns_the_address_of_its_local"),
    );
    assert!(
        out.dump
            .contains("end(x'1.frame, x'2.access); (x'1.pointer)"),
        "{}",
        out.dump
    );
}

/// `1/2` where a `Part` is expected is one literal and no operator, so it
/// stands in a type (`lang.md` 2.11).
#[test]
fn a_part_literal_stands_in_a_signature() {
    let out = accepted(
        "a_part_literal_stands_in_a_signature",
        &lus_testkit::program!("a_part_literal_stands_in_a_signature"),
    );
    assert!(
        out.dump
            .contains("Access(u64, at, Initialized(u64, x), 1/2)"),
        "{}",
        out.dump
    );
}

/// A string literal is a `Pointer(Text)`, and `Frozen(literal, bytes)` holds of
/// it (`lang.md` 2.11): the fact is in scope where the literal stands, and
/// a function that asks it finds it.
#[test]
fn a_string_literal_comes_with_its_frozen() {
    let out = accepted(
        "a_string_literal_comes_with_its_frozen",
        &lus_testkit::program!("a_string_literal_comes_with_its_frozen"),
    );
    assert!(
        out.dump
            .contains("Frozen(Text, \"hello\", Initialized(Text, \"hello\"))"),
        "{}",
        out.dump
    );
}

/// An access is found at an address that an `Equal` in scope proves the one
/// asked (`lang.md` 4.6): the token is cast along the proof, and cast back
/// where the result asks it at its own address.
#[test]
fn an_access_is_found_at_an_address_proved_the_same() {
    let out = accepted(
        "an_access_is_found_at_an_address_proved_the_same",
        &lus_testkit::program!("an_access_is_found_at_an_address_proved_the_same"),
    );
    assert!(
        out.dump.contains("cast(Pointer(u64), p, q,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("cast(Pointer(u64), q, p,"),
        "{}",
        out.dump
    );
}

// ---- what is refused ------------------------------------------------------------

/// A `Pointer` that outlives its cell is a word nobody can use (`lang.md`
/// 2.10): the access ended with the cell, so a read through the address a
/// function gave of its local finds none.
#[test]
fn the_address_of_a_local_that_ended_reads_nothing() {
    let out = refused(
        "the_address_of_a_local_that_ended_reads_nothing",
        "LUS4018",
        &lus_testkit::program!("the_address_of_a_local_that_ended_reads_nothing"),
    );
    assert!(
        out.text.contains("no `Access(p, _)` is in scope"),
        "{}",
        out.text
    );
}

/// A read of a cell that nothing wrote is LUS4005 (`lang.md` 2.10).
#[test]
fn a_read_of_an_empty_cell_is_refused() {
    let out = refused(
        "a_read_of_an_empty_cell_is_refused",
        "LUS4005",
        &lus_testkit::program!("a_read_of_an_empty_cell_is_refused"),
    );
    assert!(
        out.text.contains("`cell.dereference` is uninit"),
        "{}",
        out.text
    );
}

/// After `deallocate` there is no access to the cell: a read is LUS4018, and the
/// error says where the access went (`lang.md` 2.10 and 4.6).
#[test]
fn a_read_after_free_is_refused() {
    let out = refused(
        "a_read_after_free_is_refused",
        "LUS4018",
        &lus_testkit::program!("a_read_after_free_is_refused"),
    );
    assert!(
        out.text.contains("went to `deallocate` at line 9"),
        "{}",
        out.text
    );
}

/// A second `deallocate` finds no access either (LUS4018).
#[test]
fn a_double_free_is_refused() {
    let out = refused(
        "a_double_free_is_refused",
        "LUS4018",
        &lus_testkit::program!("a_double_free_is_refused"),
    );
    assert!(
        out.text.contains("went to `deallocate` at line 8"),
        "{}",
        out.text
    );
}

/// An `Allocation` is used once: a cell that nothing frees leaves it at the `}`,
/// which the count refuses (LUS4001). The access the write gave back is
/// left there too, and its binding is the inner one, so it is the one met
/// first and said (`lang.md` section 8).
#[test]
fn an_alloc_left_at_the_end_is_refused() {
    let out = refused(
        "an_alloc_left_at_the_end_is_refused",
        "LUS4001",
        &lus_testkit::program!("an_alloc_left_at_the_end_is_refused"),
    );
    assert!(
        out.text.contains("is a token that has no name"),
        "{}",
        out.text
    );
}

/// `.pointer` of what is no place is LUS2038: a call has no address.
#[test]
fn the_address_of_a_call_is_refused() {
    let out = refused(
        "the_address_of_a_call_is_refused",
        "LUS2038",
        &lus_testkit::program!("the_address_of_a_call_is_refused"),
    );
    assert!(
        out.text.contains("keep the value in a variable first"),
        "{}",
        out.text
    );
}

/// A part written with a zero is LUS2039 (`lang.md` 2.11).
#[test]
fn a_part_written_with_a_zero_is_refused() {
    let out = refused(
        "a_part_written_with_a_zero_is_refused",
        "LUS2039",
        &lus_testkit::program!("a_part_written_with_a_zero_is_refused"),
    );
    assert!(out.text.contains("`0/2` is no part"), "{}", out.text);
}

/// Where no candidate is proved at the address that is asked and one is
/// not proved apart from it, the search stops with the two addresses and
/// the counterexample of the arithmetic (LUS4008, `lang.md` 4.6). `slot`
/// is a declared function of a test: an address that depends on a number.
#[test]
fn two_addresses_neither_the_same_nor_apart_are_refused() {
    let out = refused(
        "two_addresses_neither_the_same_nor_apart_are_refused",
        "LUS4008",
        &lus_testkit::program!("two_addresses_neither_the_same_nor_apart_are_refused"),
    );
    assert!(
        out.text.contains("`natural(i) = 0`, `natural(j) = 1`"),
        "{}",
        out.text
    );
}

/// The cell of a local ends at the `}` of its scope, where its access has
/// to be whole and in scope (LUS4019, `lang.md` 2.10): `freeze` took it.
#[test]
fn the_end_of_a_local_whose_access_went_away_is_refused() {
    let out = refused(
        "the_end_of_a_local_whose_access_went_away_is_refused",
        "LUS4019",
        &lus_testkit::program!("the_end_of_a_local_whose_access_went_away_is_refused"),
    );
    assert!(
        out.text.contains("went to `freeze` at line 6"),
        "{}",
        out.text
    );
}

/// A write over a full content of class `linear` would drop it (LUS4006,
/// `lang.md` 2.10).
#[test]
fn a_write_over_a_value_used_once_is_refused() {
    let out = refused(
        "a_write_over_a_value_used_once_is_refused",
        "LUS4006",
        &lus_testkit::program!("a_write_over_a_value_used_once_is_refused"),
    );
    assert!(out.text.contains("it cannot be dropped"), "{}", out.text);
}

/// A field step goes through a `Pointer` (`lang.md` 2.10): `p.x` is the cell of
/// the field `x` inside the cell `p` points to, and its read asks the
/// access to that cell. The access to the record is cut by field, and
/// mended where the result asks it.
#[test]
fn a_field_through_an_address_is_read_through_a_cut() {
    let out = accepted(
        "a_field_through_an_address_is_read_through_a_cut",
        &lus_testkit::program!("a_field_through_an_address_is_read_through_a_cut"),
    );
    assert!(out.dump.contains("= cut(access)"), "{}", out.dump);
    assert!(
        out.dump.contains("= mend(Initialized(Point, old),"),
        "{}",
        out.dump
    );
}
