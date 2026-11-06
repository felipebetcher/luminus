//! What the type of an address says of its number (`lang.md` 2.10), from
//! source over the real `std/` and through the kernel: the number is above
//! zero and the cell ends below `2^64`, so no address made inside the cell
//! is null. A function that makes a `Pointer` from a number owes both, and an
//! address inside an array owes that it is inside.

use lus_core::ids::GlobalId;
use lus_elab::{DiskFiles, Files, ReadError, collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The path the program of a test is read at.
const MAIN: &str = "main.lus";

/// The files of the disk, and one program that is not on it.
struct WithMain {
    text: String,
}

impl Files for WithMain {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match path == MAIN {
            true => Ok(self.text.clone()),
            false => DiskFiles.read(path),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        match path == MAIN {
            true => Some(MAIN.to_string()),
            false => DiskFiles.identity(path),
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        DiskFiles.list(dir)
    }
}

/// What one program left: each error of the checker as its code and its
/// text, and what the kernel refuses of the program's own definitions when
/// there is none.
struct Out {
    errors: Vec<(String, String)>,
    kernel: Vec<String>,
}

/// Checks one program over `std/`, and then its definitions by the kernel.
fn run(text: &str) -> Out {
    let files = WithMain {
        text: text.to_string(),
    };
    let std = repo_root().join("std");
    with_big_stack(move || {
        let roots = vec![("std".to_string(), std.to_string_lossy().into_owned())];
        let inputs = vec![MAIN.to_string()];
        let mut session = load(&files, &roots, &inputs);
        collect(&mut session);
        let phase_one: Vec<String> = session
            .diagnostics()
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
        let mut run = top::elaborate(&session);
        let mut diagnostics = run.diagnostics().to_vec();
        diagnostics.extend(passes::run(&mut run));
        let errors: Vec<(String, String)> = diagnostics
            .iter()
            .map(|diag| {
                (
                    diag.code.to_string(),
                    lus_diag::text::render_text(diag, &session.sources),
                )
            })
            .collect();
        if !errors.is_empty() {
            return Out {
                errors,
                kernel: Vec::new(),
            };
        }
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| !session.name_of(declared.module).starts_with("std"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        assert!(!own.is_empty(), "the program declares nothing");
        let ctx = run.ctx();
        let cx = ctx.cx();
        let is_some_value = |name| ctx.text_of(name) == lus_core::term::SOME_VALUE;
        // Each definition named `main` is the `main` of its program
        // (`lang.md` 4.2).
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| ctx.text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        let kernel = match lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &own,
            &is_some_value,
            &mains,
        ) {
            Ok(()) => Vec::new(),
            Err(refusals) => refusals
                .iter()
                .map(|refusal| format!("{:?}", refusal.why))
                .collect(),
        };
        Out { errors, kernel }
    })
}

/// The program is accepted by the checker and by the kernel.
fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.errors, Vec::new());
    assert_eq!(out.kernel, Vec::<String>::new());
}

/// The program is refused with one LUS3001 whose goal mentions `goal`.
fn unproved(text: &str, goal: &str) {
    let out = run(text);
    let codes: Vec<&str> = out.errors.iter().map(|(code, _)| code.as_str()).collect();
    assert_eq!(codes, ["LUS3001"], "{:?}", out.errors);
    let text = out.errors.first().map(|(_, text)| text.as_str());
    assert!(text.is_some_and(|text| text.contains(goal)), "{text:?}");
}

/// A `Pointer` to a record at `2^64 - 8` is not null, and the address of its
/// field at offset 8 has the number `2^64`, which is zero in a word: `.Some`
/// of it would be the word of `.None`. `with_address` owes that the record
/// ends below `2^64`, and this one does not.
#[test]
fn an_address_whose_field_would_be_null_is_refused() {
    unproved(
        &lus_testkit::program!("an_address_whose_field_would_be_null_is_refused"),
        "18446744073709551624 < 18446744073709551616",
    );
}

/// The same at a number that is only known not to be zero: nothing says
/// where a cell at it ends.
#[test]
fn a_number_that_is_only_not_zero_is_no_address() {
    unproved(
        &lus_testkit::program!("a_number_that_is_only_not_zero_is_no_address"),
        "size(T)",
    );
}

/// With the bound in scope the address is made, and the kernel takes the
/// two proofs.
#[test]
fn a_number_whose_cell_ends_inside_is_an_address() {
    accepted(&lus_testkit::program!(
        "a_number_whose_cell_ends_inside_is_an_address"
    ));
}

/// A tag in the low bit of the address of a `u64`: the access gives where
/// the cell is, and both premises of each move are decided from it. The
/// address that comes back is the one the access is at.
#[test]
fn a_tag_in_the_low_bit_goes_in_and_comes_out() {
    accepted(&lus_testkit::program!(
        "a_tag_in_the_low_bit_goes_in_and_comes_out"
    ));
}

/// The same move with no access in scope. A bound of the number that leaves
/// room for the cell is enough, and one that does not is refused: nothing
/// says that the cell of `at` ends below `2^64`.
#[test]
fn a_tag_with_no_access_in_scope_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_tag_with_no_access_in_scope_is_refused"
    ));
    assert_eq!(out.errors, Vec::new());
    unproved(
        &lus_testkit::program!("a_tag_with_no_access_in_scope_is_refused_2"),
        "sum + memory.size(u64) < 18446744073709551616",
    );
}

/// The address of an element owes that the index is inside the array. One
/// past the end is no `Pointer(T)`: a cell of `T` there may end above `2^64`.
#[test]
fn the_address_of_an_element_one_past_the_end_is_refused() {
    unproved(
        &lus_testkit::program!("the_address_of_an_element_one_past_the_end_is_refused"),
        "4 < 4",
    );
    unproved(
        &lus_testkit::program!("the_address_of_an_element_one_past_the_end_is_refused_2"),
        "i < n",
    );
}

/// In a type the address of an element is `at_cell` of the array and the
/// number, the cell a cut names: a call that takes an access at `buffer[i].pointer`
/// is given the cell cut from the access of a local array, a field of an
/// element is a field of that cell, and an element of a constant at an index
/// that is no number is the same `at_cell`.
#[test]
fn the_address_of_an_element_in_a_type_is_the_cell_a_cut_names() {
    accepted(&lus_testkit::program!(
        "the_address_of_an_element_in_a_type_is_the_cell_a_cut_names"
    ));
}

/// The address of an element in a type owes the bound as it does where it
/// runs.
#[test]
fn the_address_of_an_element_in_a_type_owes_its_bound() {
    unproved(
        &lus_testkit::program!("the_address_of_an_element_in_a_type_owes_its_bound"),
        "i < n",
    );
}

/// The addresses made inside a `Pointer` with no access: a field, an element
/// inside the array, a range, and the empty range one past the end, which
/// is the address of an array of no cell.
#[test]
fn the_addresses_inside_a_cell_ask_no_access() {
    accepted(&lus_testkit::program!(
        "the_addresses_inside_a_cell_ask_no_access"
    ));
}

/// An address that went through a number comes back by `from_exposed` with
/// no bound to prove: it is the address that was exposed, and the access the
/// call takes and gives back is at it.
#[test]
fn an_exposed_address_comes_back_with_no_bound_to_prove() {
    accepted(&lus_testkit::program!(
        "an_exposed_address_comes_back_with_no_bound_to_prove"
    ));
}
