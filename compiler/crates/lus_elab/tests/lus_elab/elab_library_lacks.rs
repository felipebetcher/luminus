//! A form that stands for a name of the library, in a run whose library
//! lacks that name: LUS1004 names it and the module it is of (`lang.md`
//! section 8). The small library of `elab_lib` has no `List`, no `Pointer` and
//! no `cast`.

use crate::elab_lib;
use elab_lib::{Out, as_written, files, main};

/// The run reports one LUS1004, for `name` of `module`.
fn lacks(out: &Out, name: &str, module: &str) {
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec![name.to_string()]);
    assert_eq!(out.field("where"), vec![module.to_string()]);
}

#[test]
fn a_list_literal_needs_the_list_of_the_prelude() {
    let out = main(&lus_testkit::program!(
        "a_list_literal_needs_the_list_of_the_prelude"
    ));
    lacks(&out, "List", "prelude");
}

#[test]
fn the_step_ref_needs_the_ref_of_memory() {
    let out = main(&lus_testkit::program!(
        "the_step_ref_needs_the_ref_of_memory"
    ));
    lacks(&out, "Pointer", "memory");
}

/// The library has `Array` and no `Pointer`.
#[test]
fn a_write_through_an_index_needs_the_ref_of_memory() {
    let out = files(&lus_testkit::program_files!(
        "a_write_through_an_index_needs_the_ref_of_memory"
    ));
    lacks(&out, "Pointer", "memory");
}

/// The token `t` is at `a`, and the call asks one at `b`: `same` proves the
/// two the one argument, and the cast that says so is `cast` of the
/// prelude, which this library does not declare (`lang.md` 4.6).
#[test]
fn a_token_found_by_a_proof_of_its_argument_needs_the_cast_of_the_prelude() {
    let out = as_written(&lus_testkit::program_files!(
        "a_token_found_by_a_proof_of_its_argument_needs_the_cast_of_the_prelude"
    ));
    lacks(&out, "cast", "prelude");
}
