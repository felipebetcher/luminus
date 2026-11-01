//! Where the module `std.target` is, and how the one file of a `dump` is read.
//!
//! `check` and `dump modules` go through `lus_elab`, which finds the files of a
//! run itself. What is left here is what `dump tokens` and `dump ast` need: one
//! file, named the way it was given.

pub(crate) use lus_elab::graph::printed;
use lus_elab::{DiskFiles, Files};

/// Where the module `std.target` is, under the root `std` given as `dir`:
/// the path the loader asks for `target.lus` there.
pub(crate) fn target_path(dir: &str) -> String {
    let dir = printed(dir);
    match dir.as_str() {
        "" => "target.lus".to_string(),
        "/" => "/target.lus".to_string(),
        _ => format!("{dir}/target.lus"),
    }
}

/// The text of a file, or the reason it could not be read: an input/output
/// error, a file that is not there, one that is not UTF-8, or one that is too
/// large.
pub(crate) fn read(path: &str) -> Result<String, String> {
    DiskFiles.read(path).map_err(|error| error.reason())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_that_is_not_there_gives_its_reason() {
        assert_eq!(read("no/such/file.lus"), Err("not found".to_string()));
    }
}
