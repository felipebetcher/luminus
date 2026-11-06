//! The registers of the hardware (`lang.md` 2.2, 4.2 and 4.6), from source.
//! A declared value whose type is a `Pointer(T)` is an address the linker gives,
//! and its `Device`, whole, is in scope in `main` from its first statement.
//! `device.read` and `device.write` take any part of it and give it back. A
//! value read has no fact, no access is at a declared value, and a `Device`
//! is split and joined by part.

use crate::std_lib;
use lus_testkit::snapshot;
use std_lib::{Out, run, snapshot_path};

const FILE: &str = "elab_devices";

fn passes(name: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    snapshot(&snapshot_path(FILE, &format!("{name}.core")), &out.dump);
    out
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(FILE, &format!("{name}.txt")), &out.text);
    out
}

/// `main` writes the register and reads it with the `Device` it holds from
/// its first statement, and leaves that `Device` at its `}`.
#[test]
fn a_register_is_written_and_read_in_main() {
    let out = passes(
        "a_register_is_written_and_read_in_main",
        &lus_testkit::program!("a_register_is_written_and_read_in_main"),
    );
    assert!(out.dump.contains("UART0 : Pointer(u64)"), "{}", out.dump);
    // The `Device` starts whole.
    assert!(
        out.dump
            .contains("Device(u64, UART0, 1) = the device of `UART0`"),
        "{}",
        out.dump
    );
}

/// Each declared value has its own `Device`, and one of another type than
/// a `Pointer(T)` has none.
#[test]
fn each_register_has_its_own_device() {
    let out = passes(
        "each_register_has_its_own_device",
        &lus_testkit::program!("each_register_has_its_own_device"),
    );
    assert!(
        out.dump
            .contains("Device(Pair, UART1, 1) = the device of `UART1`"),
        "{}",
        out.dump
    );
    assert_eq!(
        out.dump.matches("= the device of").count(),
        2,
        "{}",
        out.dump
    );
}

/// Only `device.lus` makes a `Device`: its constructor is not exported
/// (`lang.md` 4.1, 4.2).
#[test]
fn a_program_does_not_make_a_device() {
    fails(
        "a_program_does_not_make_a_device",
        "LUS1005",
        &lus_testkit::program!("a_program_does_not_make_a_device"),
    );
}

/// Only `device.lus` takes a `Device` apart (`lang.md` 4.1, 4.2).
#[test]
fn a_program_does_not_take_a_device_apart() {
    fails(
        "a_program_does_not_take_a_device_apart",
        "LUS2024",
        &lus_testkit::program!("a_program_does_not_take_a_device_apart"),
    );
}

/// A token whose constructor is not exported is never built by the search,
/// in its own module either: the module writes the constructor where it
/// makes one (`lang.md` 4.1, 4.6). One whose constructor is exported is
/// built.
#[test]
fn a_private_token_is_not_built_in_its_own_module() {
    fails(
        "a_private_token_is_not_built_in_its_own_module",
        "LUS4018",
        &lus_testkit::program!("a_private_token_is_not_built_in_its_own_module"),
    );
    passes(
        "a_private_token_is_written_in_its_own_module",
        &lus_testkit::program!("a_private_token_is_not_built_in_its_own_module_2"),
    );
    passes(
        "an_exported_token_is_built",
        &lus_testkit::program!("a_private_token_is_not_built_in_its_own_module_3"),
    );
}

/// A `Device` is objective: its constructor has no field (`lang.md` 3.8).
/// A `Host` is not.
#[test]
fn a_device_is_objective() {
    passes(
        "a_device_is_objective",
        &lus_testkit::program!("a_device_is_objective"),
    );
    fails(
        "a_host_is_not_objective",
        "LUS3007",
        &lus_testkit::program!("a_device_is_objective_2"),
    );
}

/// A value read has no fact: the hardware changes the cell, so a goal about
/// what was read is refused with numbers that break it (`lang.md` 4.2).
#[test]
fn a_value_read_has_no_fact() {
    let out = fails(
        "a_value_read_has_no_fact",
        "LUS3001",
        &lus_testkit::program!("a_value_read_has_no_fact"),
    );
    assert!(out.text.contains("counterexample"), "{}", out.text);
}

/// Two reads of one register may differ: the second is not known to be the
/// first.
#[test]
fn two_reads_of_one_register_are_not_known_to_agree() {
    fails(
        "two_reads_of_one_register_are_not_known_to_agree",
        "LUS3001",
        &lus_testkit::program!("two_reads_of_one_register_are_not_known_to_agree"),
    );
}

/// A function takes the `Device`, uses it and gives it back, and `main`
/// passes on the one it holds. Any part reads and any part writes.
#[test]
fn a_function_takes_the_device_and_gives_it_back() {
    let out = passes(
        "a_function_takes_the_device_and_gives_it_back",
        &lus_testkit::program!("a_function_takes_the_device_and_gives_it_back"),
    );
    assert!(out.dump.contains("send(65,"), "{}", out.dump);
}

/// Only `main` leaves a `Device`: any other function gives back the one it
/// took (`lang.md` 4.2).
#[test]
fn a_function_that_is_not_main_does_not_leave_a_device() {
    fails(
        "a_function_that_is_not_main_does_not_leave_a_device",
        "LUS4001",
        &lus_testkit::program!("a_function_that_is_not_main_does_not_leave_a_device"),
    );
}

/// No `Device` is in scope in a function that takes none.
#[test]
fn a_register_is_not_used_where_no_device_is_in_scope() {
    fails(
        "a_register_is_not_used_where_no_device_is_in_scope",
        "LUS4018",
        &lus_testkit::program!("a_register_is_not_used_where_no_device_is_in_scope"),
    );
}

/// No `Access` is at a declared value, so `UART0.dereference` finds nothing: a
/// register is read by `device.read` (`lang.md` 4.2).
#[test]
fn a_deref_of_a_declared_value_finds_no_access() {
    let out = fails(
        "a_deref_of_a_declared_value_finds_no_access",
        "LUS4018",
        &lus_testkit::program!("a_deref_of_a_declared_value_finds_no_access"),
    );
    assert!(out.text.contains("Access(UART0"), "{}", out.text);
}

/// A write through `.dereference` is refused the same way.
#[test]
fn a_write_through_the_deref_of_a_declared_value_finds_no_access() {
    fails(
        "a_write_through_the_deref_of_a_declared_value_finds_no_access",
        "LUS4018",
        &lus_testkit::program!("a_write_through_the_deref_of_a_declared_value_finds_no_access"),
    );
}

/// A `Device` is split by part where a request takes less than is held
/// (`lang.md` 4.6): the whole gives two halves.
#[test]
fn a_device_is_split_by_part() {
    let out = passes(
        "a_device_is_split_by_part",
        &lus_testkit::program!("a_device_is_split_by_part"),
    );
    assert!(
        out.dump.contains("split_device(u64, UART0, 1/2, 1/2,"),
        "{}",
        out.dump
    );
}

/// Two parts of one register are joined where more is asked than one of
/// them has (`lang.md` 4.6).
#[test]
fn two_parts_of_a_device_are_joined() {
    let out = passes(
        "two_parts_of_a_device_are_joined",
        &lus_testkit::program!("two_parts_of_a_device_are_joined"),
    );
    assert!(out.dump.contains("join_device(u64, UART0,"), "{}", out.dump);
}

/// A reader holds a half and `main` keeps the other: each reads, and the
/// two halves are the whole again where the whole is asked.
#[test]
fn main_lends_a_half_and_joins_it_back() {
    let out = passes(
        "main_lends_a_half_and_joins_it_back",
        &lus_testkit::program!("main_lends_a_half_and_joins_it_back"),
    );
    assert!(out.dump.contains("split_device("), "{}", out.dump);
    assert!(out.dump.contains("join_device("), "{}", out.dump);
}

/// Part 1 is asked and less is held: the request is refused (LUS4019).
#[test]
fn the_whole_device_is_not_found_where_a_half_is_held() {
    fails(
        "the_whole_device_is_not_found_where_a_half_is_held",
        "LUS4019",
        &lus_testkit::program!("the_whole_device_is_not_found_where_a_half_is_held"),
    );
}

/// The address of a register of a block is a value form (`lang.md` 2.15):
/// a definition at the top level holds it, and two mentions of it are one
/// address.
#[test]
fn the_address_of_a_register_of_a_block_is_a_value_form() {
    let out = passes(
        "the_address_of_a_register_of_a_block_is_a_value_form",
        &lus_testkit::program!("the_address_of_a_register_of_a_block_is_a_value_form"),
    );
    assert!(
        out.dump.contains("status_at : Pointer(u64)"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("BLOCK.data.pointer"), "{}", out.dump);
}

// ---- a `Device` cut and mended by field (`lang.md` 4.6) ---------------------------

/// A register of a block is written and read at its own address: the
/// `Device` of the block is cut by field, with no shell, and `main` leaves
/// the `Device`s of the fields.
#[test]
fn a_register_of_a_block_is_written_and_read() {
    let text = &lus_testkit::program!("a_register_of_a_block_is_written_and_read");
    let out = passes("a_register_of_a_block_is_written_and_read", text);
    assert!(
        out.dump.contains("cut(the device of `BLOCK`)"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("Device(u64, BLOCK.status.pointer, 1)"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("Device(u64, BLOCK.data.pointer, 1)"),
        "{}",
        out.dump
    );
    assert!(!out.dump.contains("Shell("), "{}", out.dump);
}

/// A request at the address of the block mends its `Device` from the
/// `Device`s of its fields.
#[test]
fn the_device_of_a_block_is_mended_from_its_fields() {
    let text = &lus_testkit::program!("the_device_of_a_block_is_mended_from_its_fields");
    let out = passes("the_device_of_a_block_is_mended_from_its_fields", text);
    assert!(out.dump.contains("mend(BLOCK, "), "{}", out.dump);
}

/// A register of a block inside a block cuts the outer block first, and
/// the outer block is mended once the inner one is.
#[test]
fn a_block_inside_a_block_is_cut_and_mended() {
    let text = &lus_testkit::program!("a_block_inside_a_block_is_cut_and_mended");
    let out = passes("a_block_inside_a_block_is_cut_and_mended", text);
    assert!(
        out.dump.contains("mend(OUTER.inner.pointer, "),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("mend(OUTER, "), "{}", out.dump);
}

/// The cut keeps the part: a half of the block reads a register of it, and
/// is mended into a half.
#[test]
fn a_part_of_a_block_is_cut_at_that_part() {
    let text = &lus_testkit::program!("a_part_of_a_block_is_cut_at_that_part");
    let out = passes("a_part_of_a_block_is_cut_at_that_part", text);
    assert!(
        out.dump.contains("Device(u64, BLOCK.data.pointer, 1/2)"),
        "{}",
        out.dump
    );
}

/// The `Device` of one register does not answer for another register of
/// the block.
#[test]
fn the_device_of_one_field_does_not_answer_for_another() {
    let text = &lus_testkit::program!("the_device_of_one_field_does_not_answer_for_another");
    fails(
        "the_device_of_one_field_does_not_answer_for_another",
        "LUS4018",
        text,
    );
}

/// The block is mended from every field: one that went elsewhere is said.
#[test]
fn a_block_is_not_mended_where_a_field_is_missing() {
    let text = &lus_testkit::program!("a_block_is_not_mended_where_a_field_is_missing");
    let out = fails(
        "a_block_is_not_mended_where_a_field_is_missing",
        "LUS4018",
        text,
    );
    assert!(
        out.text.contains("a field of it is not here"),
        "{}",
        out.text
    );
}

/// A function that is not `main` does not leave the `Device` of a field.
#[test]
fn a_function_that_is_not_main_does_not_leave_the_device_of_a_field() {
    let text =
        &lus_testkit::program!("a_function_that_is_not_main_does_not_leave_the_device_of_a_field");
    fails(
        "a_function_that_is_not_main_does_not_leave_the_device_of_a_field",
        "LUS4001",
        text,
    );
}

/// The `Device` of a block is mended from the `Device`s of its fields only
/// where its constructor is visible (`lang.md` 2.9 and 4.6), and the error
/// names the `Device`.
#[test]
fn the_device_of_a_block_is_not_mended_outside_its_module() {
    let out = std_lib::run_beside(&lus_testkit::program_files!(
        "the_device_of_a_block_is_not_mended_outside_its_module"
    ));
    assert_eq!(out.codes, vec!["LUS4022".to_string()], "{}", out.text);
    snapshot(
        &snapshot_path(
            FILE,
            "the_device_of_a_block_is_not_mended_outside_its_module.txt",
        ),
        &out.text,
    );
    assert!(out.text.contains("the `Device` of `"), "{}", out.text);
    assert!(!out.text.contains("the access to"), "{}", out.text);
}

/// Nor is it cut by field there: a request at a register of the block,
/// outside its module, is LUS4022, and the message names the `Device`
/// (`lang.md` 4.6 and 8).
#[test]
fn the_device_of_a_block_is_not_cut_outside_its_module() {
    let out = std_lib::run_beside(&lus_testkit::program_files!(
        "the_device_of_a_block_is_not_cut_outside_its_module"
    ));
    assert_eq!(out.codes, vec!["LUS4022".to_string()], "{}", out.text);
    snapshot(
        &snapshot_path(
            FILE,
            "the_device_of_a_block_is_not_cut_outside_its_module.txt",
        ),
        &out.text,
    );
    assert!(
        out.text
            .contains("asks the `Device` of `regs.BLOCK` by field"),
        "{}",
        out.text
    );
    assert!(!out.text.contains("the access to"), "{}", out.text);
}

/// One call asks a half of the `Device` of a register of a block and a half
/// of the `Device` of the block, the register first. The request at the
/// block takes its half first, and the register is cut from the other half,
/// whatever the order of the binders. A request for the whole block after
/// the call mends the half cut by field and joins it with the half that
/// came back whole (`lang.md` 4.6).
#[test]
fn a_half_of_a_register_and_a_half_of_its_block_in_one_call() {
    let out = passes(
        "a_half_of_a_register_and_a_half_of_its_block_in_one_call",
        &lus_testkit::program!("a_half_of_a_register_and_a_half_of_its_block_in_one_call"),
    );
    assert!(
        out.dump.contains("split_device(Block, BLOCK,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("join_device(Block, BLOCK,"),
        "{}",
        out.dump
    );
}

/// One call asks any part of the `Device` of a register of a block and of
/// the `Device` of the block, in both orders of the binders. One `Device`
/// answers both, so each takes a half (`lang.md` 4.6): the `Device` of the
/// block is split, one half goes whole to the request at the block, and the
/// register is cut from the other. Each function gives back what it took,
/// so a request for the whole block after the call mends the half cut by
/// field and joins it with the other.
#[test]
fn any_part_of_a_register_and_of_its_block_in_one_call() {
    let out = passes(
        "any_part_of_a_register_and_of_its_block_in_one_call",
        &lus_testkit::program!("any_part_of_a_register_and_of_its_block_in_one_call"),
    );
    assert!(
        out.dump.contains("split_device(Block, BLOCK, 1/2, 1/2,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("join_device(Block, BLOCK,"),
        "{}",
        out.dump
    );
}

// ---- the type a register is read at ---------------------------------------------

/// The hardware gives any bits, so a register is read at a type of which
/// every list of `size(T)` numbers is a value (`lang.md` 4.2): an integer
/// type, `Byte`, an `Unaligned` of one, and an array, a tuple or a record
/// of those. The checker fills `plain`, and the kernel decides it again.
#[test]
fn a_register_is_read_at_a_type_every_number_is_a_value_of() {
    let out = run(&lus_testkit::program!(
        "a_register_is_read_at_a_type_every_number_is_a_value_of"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// Read at a `Pointer`, the bits would be an address that nothing bounds, the
/// null one among them.
#[test]
fn a_register_is_not_read_at_an_address() {
    let out = fails(
        "a_register_is_not_read_at_an_address",
        "LUS3005",
        &lus_testkit::program!("a_register_is_not_read_at_an_address"),
    );
    assert!(
        out.text
            .contains("the type asks the eight pieces of one address"),
        "{}",
        out.text
    );
}

/// Read at a type with a tag, the bits may be the number of no constructor.
#[test]
fn a_register_is_not_read_at_a_type_with_a_tag() {
    let out = fails(
        "a_register_is_not_read_at_a_type_with_a_tag",
        "LUS3005",
        &lus_testkit::program!("a_register_is_not_read_at_a_type_with_a_tag"),
    );
    assert!(out.text.contains("the type asks a tag"), "{}", out.text);
}

/// The niche of `Option(Pointer(u64))` is an address or zero, and the bits may
/// be neither.
#[test]
fn a_register_is_not_read_at_a_type_of_the_niche_shape() {
    let out = fails(
        "a_register_is_not_read_at_a_type_of_the_niche_shape",
        "LUS3005",
        &lus_testkit::program!("a_register_is_not_read_at_a_type_of_the_niche_shape"),
    );
    assert!(
        out.text.contains("the niche of a type of the niche shape"),
        "{}",
        out.text
    );
}

/// A field of a block that is an address is not read, and the fields
/// beside it are.
#[test]
fn a_field_of_a_block_that_is_an_address_is_not_read() {
    let out = run(&lus_testkit::program!(
        "a_field_of_a_block_that_is_an_address_is_not_read"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    // A read of the block whole, and a read through its address field.
    for case in 1..=2 {
        let out = run(&lus_testkit::program!(&format!(
            "a_field_of_a_block_that_is_an_address_is_not_read_case_{case}"
        )));
        assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    }
}

/// A type that is not known is not decided. A generic function takes
/// `Plain(T)` as a premise and passes it on, and who calls it at a closed
/// type leaves it to the checker.
#[test]
fn a_generic_read_takes_the_premise_and_passes_it_on() {
    let lacks = fails(
        "a_register_is_not_read_at_a_type_that_is_not_known",
        "LUS3005",
        &lus_testkit::program!("a_generic_read_takes_the_premise_and_passes_it_on"),
    );
    assert!(lacks.text.contains("the layout of `T`"), "{}", lacks.text);
    let out = run(&lus_testkit::program!(
        "a_generic_read_takes_the_premise_and_passes_it_on_2"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

// ---- an array read whole (`lang.md` 3.5) -----------------------------------------

/// A program whose `main` reads the whole of a declared value `BUF`.
fn read_whole(text: &str) -> Out {
    run(text)
}

/// The proof of `Plain` at an array is `array_of_plain_is_plain` of the proof at its
/// element: the cell is read once, under the two binders of `Plain`, and no
/// cell of the array is written out.
#[test]
fn an_array_is_plain_by_the_proof_at_its_element() {
    let out = passes(
        "an_array_is_plain_by_the_proof_at_its_element",
        &lus_testkit::program!("an_array_is_plain_by_the_proof_at_its_element"),
    );
    assert!(
        out.dump.contains("array_of_plain_is_plain(u64, 4, "),
        "{}",
        out.dump
    );
    assert_eq!(
        out.dump.matches("numbers_at_read_as_integer(").count(),
        1,
        "{}",
        out.dump
    );
}

/// The proof does not grow with the count: five thousand cells are one
/// call of the lemma.
#[test]
fn an_array_of_many_cells_is_plain() {
    let out = read_whole(&lus_testkit::program!("an_array_of_many_cells_is_plain"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    assert!(
        out.dump.contains("array_of_plain_is_plain(u64, 5000, "),
        "{}",
        out.dump
    );
    assert_eq!(
        out.dump.matches("numbers_at_read_as_integer(").count(),
        1,
        "{}",
        out.dump
    );
}

/// At an array of arrays the proof at the element is `array_of_plain_is_plain` again.
#[test]
fn an_array_of_arrays_is_plain_by_the_proof_at_the_inner_element() {
    let out = read_whole(&lus_testkit::program!(
        "an_array_of_arrays_is_plain_by_the_proof_at_the_inner_element"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    assert!(
        out.dump
            .contains("array_of_plain_is_plain(Array(u8, 3), 1000, "),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("array_of_plain_is_plain(u8, 3, "),
        "{}",
        out.dump
    );
    assert_eq!(
        out.dump.matches("numbers_at_read_as_integer(").count(),
        1,
        "{}",
        out.dump
    );
}

/// At an array of records of integers the proof at the element reads each
/// field once.
#[test]
fn an_array_of_records_of_integers_is_plain() {
    let out = read_whole(&lus_testkit::program!(
        "an_array_of_records_of_integers_is_plain"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    assert!(
        out.dump.contains("array_of_plain_is_plain(Point, 1000, "),
        "{}",
        out.dump
    );
    assert_eq!(
        out.dump.matches("numbers_at_read_as_integer(").count(),
        3,
        "{}",
        out.dump
    );
}

/// An array of addresses is not read, whatever its count, and the error
/// says what its element asks.
#[test]
fn an_array_of_addresses_is_not_read() {
    let out = fails(
        "an_array_of_addresses_is_not_read",
        "LUS3005",
        &lus_testkit::program!("an_array_of_addresses_is_not_read"),
    );
    assert!(
        out.text
            .contains("the type asks the eight pieces of one address"),
        "{}",
        out.text
    );
}

// ---- a `Device` cut and mended by range and by cell (`lang.md` 4.6) -------------

/// A register of an array is written at its own address: the `Device` of
/// the array is cut at the index around the register, as an access is, and
/// the `Device` of the range of one register is that of the register.
/// `main` may leave the pieces.
#[test]
fn a_register_of_an_array_is_written_at_its_index() {
    let text = &lus_testkit::program!("a_register_of_an_array_is_written_at_its_index");
    let out = passes("a_register_of_an_array_is_written_at_its_index", text);
    assert!(
        out.dump.contains("cut_device(u64, 4, REGS,"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("as_cell_device(u64,"), "{}", out.dump);
    assert!(
        out.dump
            .contains("Device(u64, at_cell(u64, 4, REGS, 2), 1)"),
        "{}",
        out.dump
    );
    // A `Device` has no content: nothing is spelled.
    assert!(
        !out.dump.contains("one_cell_at_index_is_its_content("),
        "{}",
        out.dump
    );
    assert!(!out.dump.contains("array_length("), "{}", out.dump);
}

/// A register is read at an index the program proves below the length,
/// and a request for the whole array after it mends the `Device` from its
/// pieces: the `Device` of `REGS` is whole again at the `}` of `main`.
#[test]
fn a_register_read_at_a_proved_index_is_mended_into_the_array() {
    let text = &lus_testkit::program!("a_register_read_at_a_proved_index_is_mended_into_the_array");
    let out = passes(
        "a_register_read_at_a_proved_index_is_mended_into_the_array",
        text,
    );
    assert!(
        out.dump.contains("mend_device(u64, 4, REGS,"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("as_array_device(u64,"), "{}", out.dump);
}

/// A function takes the `Device` of a range of an array of registers and
/// writes one register of it: the `Device` of the range is cut as the
/// `Device` of the array is, and mended where the function gives it back.
/// `main` cuts the range out of the `Device` of the array.
#[test]
fn a_function_writes_a_register_of_a_range_it_takes() {
    let text = &lus_testkit::program!("a_function_writes_a_register_of_a_range_it_takes");
    let out = passes("a_function_writes_a_register_of_a_range_it_takes", text);
    assert!(out.dump.contains("cut_device(u64, 2, at,"), "{}", out.dump);
    assert!(out.dump.contains("mend_device(u64, 2, at,"), "{}", out.dump);
    assert!(
        out.dump.contains("cut_device(u64, 4, REGS,"),
        "{}",
        out.dump
    );
}

/// The `Device` of one register of an array does not answer for another.
#[test]
fn the_device_of_one_register_of_an_array_does_not_answer_for_another() {
    let text = &lus_testkit::program!(
        "the_device_of_one_register_of_an_array_does_not_answer_for_another"
    );
    fails(
        "the_device_of_one_register_of_an_array_does_not_answer_for_another",
        "LUS4018",
        text,
    );
}

/// The array is mended from every piece: one that went elsewhere is said.
#[test]
fn an_array_of_registers_is_not_mended_where_a_register_is_missing() {
    let text =
        &lus_testkit::program!("an_array_of_registers_is_not_mended_where_a_register_is_missing");
    fails(
        "an_array_of_registers_is_not_mended_where_a_register_is_missing",
        "LUS4018",
        text,
    );
}

/// A register of a block that is a cell of an array is one path, a cell
/// and then a field: the `Device` of the array is cut at the cell, the
/// `Device` of the cell by field, and a request for the whole array mends
/// the block first and then the array.
#[test]
fn a_field_of_a_block_in_an_array_of_registers_is_cut_and_mended() {
    let text =
        &lus_testkit::program!("a_field_of_a_block_in_an_array_of_registers_is_cut_and_mended");
    let out = passes(
        "a_field_of_a_block_in_an_array_of_registers_is_cut_and_mended",
        text,
    );
    assert!(
        out.dump.contains("cut_device(Block, 2, BANK,"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("as_array_device(Block,"), "{}", out.dump);
    assert!(
        out.dump.contains("mend_device(Block, 2, BANK,"),
        "{}",
        out.dump
    );
}
