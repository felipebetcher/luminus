//! What a path argument stands for, how a path is printed, and how a file is
//! read.
//!
//! An argument is a file, or a directory that stands for every `*.lus` file
//! under it, at any depth. The files of all arguments are put together, made
//! unique and sorted by path as bytes, so that a run always reports them in
//! the same order.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

use crate::output;

/// The largest source file. A span is a `u32`, so a larger file is refused.
const MAX_BYTES: u64 = u32::MAX as u64;

/// One file of a run: the path the run prints, and the path it reads.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Found {
    /// The path as it was reached, which is what every message shows.
    pub(crate) display: String,
    /// The path on this machine, which is what the reader opens.
    pub(crate) path: PathBuf,
}

/// The files the arguments stand for, in the order the run reports them. A
/// directory that cannot be read gives one line on `err`, and the `bool` says
/// whether anything went wrong.
pub(crate) fn collect(args: &[String], err: &mut dyn Write) -> (Vec<Found>, bool) {
    let mut found = Vec::new();
    let mut trouble = false;
    for arg in args {
        let path = Path::new(arg);
        match fs::metadata(path) {
            Ok(meta) if meta.is_dir() => {
                trouble |= walk(arg, path, &mut Vec::new(), &mut found, err);
            }
            Ok(_) => found.push(Found {
                display: printed_path(arg, &[]),
                path: path.to_path_buf(),
            }),
            Err(error) => {
                output::io_error(err, &printed_path(arg, &[]), &error.to_string());
                trouble = true;
            }
        }
    }
    found.sort_by(|left, right| left.display.as_bytes().cmp(right.display.as_bytes()));
    found.dedup_by(|left, right| left.display == right.display);
    (found, trouble)
}

/// Adds every `*.lus` file under `dir` to `found`. `below` holds the names
/// that lead from the argument to `dir`. It gives true when something could
/// not be read.
fn walk(
    arg: &str,
    dir: &Path,
    below: &mut Vec<String>,
    found: &mut Vec<Found>,
    err: &mut dyn Write,
) -> bool {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(error) => {
            output::io_error(err, &printed_path(arg, below), &error.to_string());
            return true;
        }
    };
    let mut trouble = false;
    for entry in entries {
        let entry = match entry {
            Ok(entry) => entry,
            Err(error) => {
                output::io_error(err, &printed_path(arg, below), &error.to_string());
                trouble = true;
                continue;
            }
        };
        // The kind of the entry itself, so a link to a directory is not walked
        // and a loop of links cannot turn the walk into a circle.
        let Ok(kind) = entry.file_type() else {
            output::io_error(err, &printed_path(arg, below), "cannot tell what it is");
            trouble = true;
            continue;
        };
        let path = entry.path();
        below.push(entry.file_name().to_string_lossy().into_owned());
        if kind.is_dir() {
            trouble |= walk(arg, &path, below, found, err);
        } else if path.extension().is_some_and(|end| end == "lus") {
            found.push(Found {
                display: printed_path(arg, below),
                path,
            });
        }
        below.pop();
    }
    trouble
}

/// The path as the run prints it: the argument as it was given, and the names
/// below it for a file found in a directory. The separator is `/`, a trailing
/// one is dropped, and a leading `./` is not printed.
pub(crate) fn printed_path(arg: &str, below: &[String]) -> String {
    let mut base = arg;
    // A trailing separator names the same directory. The root is only a
    // separator, so it keeps it.
    while base.len() > 1 && base.ends_with('/') {
        base = &base[..base.len() - 1];
    }
    while let Some(rest) = base.strip_prefix("./") {
        base = rest;
    }
    if base == "." {
        base = "";
    }
    let mut out = String::from(base);
    for name in below {
        if !out.is_empty() && !out.ends_with('/') {
            out.push('/');
        }
        out.push_str(name);
    }
    out
}

/// The text of a file, or the reason it could not be read: an input/output
/// error, a file that is not UTF-8, or one that is too large.
pub(crate) fn read(path: &Path) -> Result<String, String> {
    let size = fs::metadata(path).map_err(|error| error.to_string())?.len();
    if size > MAX_BYTES {
        return Err(format!(
            "too large: a source file is at most {MAX_BYTES} bytes"
        ));
    }
    let bytes = fs::read(path).map_err(|error| error.to_string())?;
    String::from_utf8(bytes).map_err(|_| "not UTF-8".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(below: &[&str]) -> Vec<String> {
        below.iter().map(|name| (*name).to_string()).collect()
    }

    #[test]
    fn a_file_argument_is_printed_as_it_was_given() {
        assert_eq!(
            printed_path("examples/hello.lus", &[]),
            "examples/hello.lus"
        );
        assert_eq!(printed_path("/tmp/a.lus", &[]), "/tmp/a.lus");
    }

    #[test]
    fn a_file_in_a_directory_is_printed_under_the_argument() {
        assert_eq!(
            printed_path("examples", &names(&["hello.lus"])),
            "examples/hello.lus"
        );
        assert_eq!(
            printed_path("examples", &names(&["deep", "down", "a.lus"])),
            "examples/deep/down/a.lus"
        );
    }

    #[test]
    fn a_trailing_separator_is_not_printed_twice() {
        assert_eq!(
            printed_path("examples/", &names(&["a.lus"])),
            "examples/a.lus"
        );
        assert_eq!(
            printed_path("examples///", &names(&["a.lus"])),
            "examples/a.lus"
        );
    }

    #[test]
    fn a_leading_dot_is_not_printed() {
        assert_eq!(
            printed_path("./examples", &names(&["a.lus"])),
            "examples/a.lus"
        );
        assert_eq!(printed_path("././examples", &[]), "examples");
        assert_eq!(printed_path(".", &names(&["a.lus"])), "a.lus");
        assert_eq!(printed_path("./", &names(&["sub", "a.lus"])), "sub/a.lus");
    }

    #[test]
    fn the_root_keeps_its_separator() {
        assert_eq!(printed_path("/", &names(&["a.lus"])), "/a.lus");
    }

    #[test]
    fn a_dot_dot_is_kept_as_it_was_given() {
        assert_eq!(
            printed_path("../examples", &names(&["a.lus"])),
            "../examples/a.lus"
        );
    }

    #[test]
    fn a_file_that_is_not_there_gives_its_reason() {
        let error = read(Path::new("no/such/file.lus"));
        assert!(error.is_err(), "{error:?}");
    }
}
