//! A state of a `loop` declared `ghost`, and `.pointer` of a top-level name, from
//! source through `lus check` over the real `std/`.
//!
//! The start value of a state declared `ghost` stands in an erased position
//! (`lang.md` 1.3 and 2.14), so an array there is the list of the contents
//! of its cells (`lang.md` 2.10). A top-level definition that is a value in
//! the program is a constant, and it has an address (`lang.md` 2.15).

use std::fs;
use std::path::PathBuf;

use lus_testkit::{repo_root, with_big_stack};

/// Checks one program over `std/` and gives the status and what was written.
fn check(name: &str, text: &str) -> (u8, String) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", dir.display()));
    let file = dir.join("main.lus");
    fs::write(&file, text)
        .unwrap_or_else(|error| panic!("cannot write {}: {error}", file.display()));
    let args = vec![
        "check".to_string(),
        "--root".to_string(),
        format!("std={}", repo_root().join("std").display()),
        file.to_string_lossy().into_owned(),
    ];
    with_big_stack(move || {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let status = lus_cli::run(&args, &mut out, &mut err);
        let mut text = String::from_utf8_lossy(&out).into_owned();
        text.push_str(&String::from_utf8_lossy(&err));
        (status, text)
    })
}

/// `[0; 8]` as the start of a state declared `ghost Array(u64, 8)` is the list
/// of the contents of eight full cells: the content the access to the local
/// array has, so the state `access` is found at the entry. At `self` the
/// state is left out and found from the content the write left.
#[test]
fn an_array_literal_starts_an_erased_state_as_the_contents_of_its_cells() {
    let (status, err) = check(
        "an_array_literal_starts_an_erased_state_as_the_contents_of_its_cells",
        &lus_testkit::program!(
            "an_array_literal_starts_an_erased_state_as_the_contents_of_its_cells"
        ),
    );
    assert_eq!(err, "");
    assert_eq!(status, 0);
}

/// A start value that is not what the cells hold is LUS3002, and the two
/// contents the error shows differ. The content of the cells is bound to a
/// name of the checker where the access is placed, and is shown as the
/// value it stands for.
#[test]
fn an_erased_state_that_starts_at_another_content_is_refused() {
    let (status, err) = check(
        "an_erased_state_that_starts_at_another_content_is_refused",
        &lus_testkit::program!("an_erased_state_that_starts_at_another_content_is_refused"),
    );
    assert_eq!(status, 1);
    assert!(err.contains("error[LUS3002]"), "{err}");
    assert!(err.contains("left: replicate(8, 0)"), "{err}");
    assert!(err.contains("right: replicate(8, 1)"), "{err}");
}

/// A start value of another length owes the length of the array, as any
/// list given for an erased array does (`lang.md` 2.10).
#[test]
fn an_erased_state_that_starts_at_another_length_is_refused() {
    let (status, err) = check(
        "an_erased_state_that_starts_at_another_length_is_refused",
        &lus_testkit::program!("an_erased_state_that_starts_at_another_length_is_refused"),
    );
    assert_eq!(status, 1);
    assert!(err.contains("error[LUS3001]"), "{err}");
    assert!(err.contains("owes that its length is `8`"), "{err}");
}

/// `.pointer` of a constant is the address of its value in static data, a
/// value form (`lang.md` 2.15): a constant is a place.
#[test]
fn the_address_of_a_top_level_constant_is_a_value() {
    let (status, err) = check(
        "the_address_of_a_top_level_constant_is_a_value",
        &lus_testkit::program!("the_address_of_a_top_level_constant_is_a_value"),
    );
    assert_eq!(status, 0, "{err}");
}

/// A constant has no access and no `Allocation`, only its `Frozen`, so nothing
/// frees it: there is no access (LUS4018, `lang.md` 4.2 and 4.6).
#[test]
fn a_free_of_a_constant_is_refused() {
    let (status, err) = check(
        "a_free_of_a_constant_is_refused",
        &lus_testkit::program!("a_free_of_a_constant_is_refused"),
    );
    assert_eq!(status, 1);
    assert!(err.contains("error[LUS4018]"), "{err}");
    assert!(
        err.contains("memory.Access(limit.pointer, Uninitialized)"),
        "{err}"
    );
}

/// A top-level function is no constant in static data: its `.pointer` is
/// LUS2038.
#[test]
fn the_address_of_a_top_level_function_is_refused() {
    let (status, err) = check(
        "the_address_of_a_top_level_function_is_refused",
        &lus_testkit::program!("the_address_of_a_top_level_function_is_refused"),
    );
    assert_eq!(status, 1);
    assert!(err.contains("error[LUS2038]"), "{err}");
    assert!(err.contains("`double` is no place"), "{err}");
}
