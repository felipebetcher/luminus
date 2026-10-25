//! The test programs of the runtime IR, in `compiler/tests/rir/`: each
//! `NAME.rir` with the `NAME.expected` of its run, and a `NAME.c` beside the
//! ones that call C code of their own.

use std::fs;
use std::path::{Path, PathBuf};

use crate::{read_text, repo_root};

/// The folder of the test programs.
pub fn folder() -> PathBuf {
    repo_root().join("compiler/tests/rir")
}

/// Every file of the folder whose name ends in `extension`, sorted by name.
pub fn files_with(extension: &str) -> Vec<PathBuf> {
    let dir = folder();
    let listing = match fs::read_dir(&dir) {
        Ok(listing) => listing,
        Err(error) => panic!("cannot read {}: {error}", dir.display()),
    };
    let mut found: Vec<PathBuf> = listing
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|found| found == extension))
        .collect();
    found.sort();
    found
}

/// Every `NAME.rir` of the folder, sorted by name.
pub fn programs() -> Vec<PathBuf> {
    files_with("rir")
}

/// The name of a program, from its path.
pub fn name_of(path: &Path) -> String {
    path.file_stem()
        .map(|stem| stem.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// The text of the program `name`.
pub fn text_of(name: &str) -> String {
    read_text(&folder().join(format!("{name}.rir")))
}
