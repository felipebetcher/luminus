//! The test programs of `compiler/tests/rir/`, as files: the folder holds
//! the programs it should, each reads, prints back to a text that reads as
//! the same program, starts at a `main` that takes and gives nothing, says
//! in its first comment what it shows, and has an `NAME.expected` file of
//! the right shape: the standard output of the program, then a last line
//! `exit N` with its status. A `NAME.c` beside a program belongs to one.
//!
//! Each program, and each snapshot of the text form, is also given to the
//! verifier in `rir::verify`, and every one of them has to come out clean.
//! `interp.rs` runs them by the interpreter, and `run.rs` built by `clang`.

use crate::rir_lib;
use std::fs;
use std::path::Path;

use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_testkit::{read_text, rir};

/// The path of a file, from the root of the repository.
fn relative(path: &Path) -> String {
    path.strip_prefix(lus_testkit::repo_root())
        .unwrap_or(path)
        .display()
        .to_string()
}

#[test]
fn the_folder_holds_the_programs() {
    let dir = rir::folder();
    assert!(dir.is_dir(), "{} is missing", dir.display());
    // The programs cover: a nested variant, an arm a proof rules out, a
    // struct across the C boundary, a status, and several that hand a struct
    // or a variant with fields to C.
    let mut names: Vec<String> = rir::files_with("rir")
        .iter()
        .filter_map(|path| path.file_stem())
        .map(|stem| stem.to_string_lossy().to_string())
        .collect();
    names.sort();
    assert_eq!(
        names,
        vec![
            "add_checked",
            "array_sum",
            "array_to_c",
            "binary_search",
            "closure",
            "cycle_many_results",
            "declared",
            "exit_status",
            "facts",
            "hello",
            "nested_variant",
            "niche",
            "option",
            "slot_returned",
            "slot_tail_call",
            "stack_array",
            "stack_array_returned",
            "stack_slot",
            "static_addresses",
            "static_cell",
            "static_data",
            "struct_after_six",
            "struct_from_block",
            "struct_memory",
            "struct_nested",
            "struct_to_c",
            "struct_words",
            "sum_loop",
            "switch_less",
            "tail_cycle",
            "three_results",
            "unreachable_arm",
            "variant_across_c",
            "variant_bytes",
            "variant_flat",
            "variant_memory",
            "variant_moves",
            "volatile",
        ]
    );
}

#[test]
fn every_program_reads_prints_and_reads_again() {
    for path in rir::files_with("rir") {
        let text = read_text(&path);
        let program = rir_lib::read(&relative(&path), &text);
        let printed = print_program(&program);
        let again = match parse_program(&printed) {
            Ok(again) => again,
            Err(errors) => {
                let lines: Vec<String> = errors.iter().map(|error| error.to_string()).collect();
                panic!(
                    "what {} printed does not read:\n{}",
                    relative(&path),
                    lines.join("\n")
                );
            }
        };
        assert_eq!(
            again,
            program,
            "{} does not read back as itself",
            relative(&path)
        );
    }
}

#[test]
fn every_program_starts_somewhere() {
    for path in rir::files_with("rir") {
        let text = read_text(&path);
        let program = rir_lib::read(&relative(&path), &text);
        let main = program
            .main
            .and_then(|id| program.function(id))
            .unwrap_or_else(|| panic!("{} has no main", relative(&path)));
        let takes = main.blocks.first().map(|block| block.params.len());
        assert_eq!(
            takes,
            Some(0),
            "the main of {} takes something",
            relative(&path)
        );
        assert!(
            main.results.is_empty(),
            "the main of {} gives something back",
            relative(&path)
        );
    }
}

#[test]
fn every_program_says_what_it_prints_and_what_it_gives_back() {
    for path in rir::files_with("rir") {
        let expected = path.with_extension("expected");
        assert!(
            expected.is_file(),
            "{} has no expected file",
            relative(&path)
        );
        let text = read_text(&expected);
        let last = text
            .lines()
            .next_back()
            .unwrap_or_else(|| panic!("{} is empty", relative(&expected)));
        let status = last
            .strip_prefix("exit ")
            .unwrap_or_else(|| panic!("{} does not end in `exit N`", relative(&expected)));
        assert!(
            status.parse::<u8>().is_ok(),
            "the status of {} is not a number below 256",
            relative(&expected)
        );
        assert!(
            text.ends_with('\n'),
            "{} has no line end at its end",
            relative(&expected)
        );
    }
}

#[test]
fn every_program_says_what_it_shows() {
    for path in rir::files_with("rir") {
        let text = read_text(&path);
        let first = text.lines().next().unwrap_or("");
        assert!(
            first.starts_with("//"),
            "{} does not start with a comment",
            relative(&path)
        );
    }
}

#[test]
fn every_c_file_belongs_to_a_program() {
    // A `NAME.c` next to `NAME.rir` is compiled and linked with it, and the
    // first comment of each such program says what its C file is for.
    for path in rir::files_with("c") {
        let program = path.with_extension("rir");
        assert!(
            program.is_file(),
            "{} belongs to no program",
            relative(&path)
        );
    }
}

#[test]
fn every_program_and_every_snapshot_verifies() {
    let snapshots =
        lus_testkit::repo_root().join("compiler/crates/lus_backend/tests/snapshots/rir");
    let listing = match fs::read_dir(&snapshots) {
        Ok(listing) => listing,
        Err(error) => panic!("cannot read {}: {error}", snapshots.display()),
    };
    let mut paths = rir::files_with("rir");
    for entry in listing {
        let entry = match entry {
            Ok(entry) => entry,
            Err(error) => panic!("cannot read an entry of the snapshots: {error}"),
        };
        paths.push(entry.path());
    }
    paths.sort();
    assert!(paths.len() >= 20, "{paths:?}");
    for path in paths {
        let text = read_text(&path);
        let program = rir_lib::read(&relative(&path), &text);
        if let Err(found) = verify(&program) {
            let lines: Vec<String> = found.iter().map(ToString::to_string).collect();
            panic!("{} does not verify:\n{}", relative(&path), lines.join("\n"));
        }
    }
}
