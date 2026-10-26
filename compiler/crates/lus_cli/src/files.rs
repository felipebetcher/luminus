//! How a path argument is printed, and how the one file of a `dump` is read.
//!
//! `check` and `dump modules` go through `lus_elab`, which finds the files of a
//! run itself. What is left here is what `dump tokens` and `dump ast` need: one
//! file, named the way it was given.

use lus_backend::layout::Target;
use lus_elab::{DiskFiles, Files};

/// The path as the run prints it: the argument as it was given, with a
/// trailing `/` dropped and a leading `./` not printed.
pub(crate) fn printed_path(arg: &str) -> String {
    let mut base = arg;
    // A trailing separator names the same directory. The root is only a
    // separator, so it keeps it.
    while base.len() > 1 && base.ends_with('/') {
        base = base.get(..base.len() - 1).unwrap_or(base);
    }
    while let Some(rest) = base.strip_prefix("./") {
        base = rest;
    }
    if base == "." {
        base = "";
    }
    base.to_string()
}

/// The text of the module `std.target` of a run for `target`, which the
/// compiler writes and no directory holds (`lang.md` 6).
pub(crate) fn target_module(target: Target) -> String {
    let constructor = match target {
        Target::Arm64Apple => "Arm64Apple",
        Target::X8664Linux => "X86_64Linux",
    };
    format!(
        "// target.lus\n\
         // The machine this run checks and builds for. The compiler writes this\n\
         // module for each run, from `--target`, and no directory holds it\n\
         // (lang.md 6). A size, a constant or a record that differs between the\n\
         // machines is a `match` on `target`, checked for the machine of the run.\n\
         \n\
         pub Target = * type {{ pub Arm64Apple, pub X86_64Linux }};\n\
         \n\
         pub target: Target = .{constructor};\n"
    )
}

/// Where the module `std.target` is, under the root `std` given as `dir`:
/// the path the loader asks for `target.lus` there.
pub(crate) fn target_path(dir: &str) -> String {
    let dir = printed_path(dir);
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
    fn a_file_argument_is_printed_as_it_was_given() {
        assert_eq!(printed_path("examples/hello.lus"), "examples/hello.lus");
        assert_eq!(printed_path("/tmp/a.lus"), "/tmp/a.lus");
    }

    #[test]
    fn a_trailing_separator_is_not_printed() {
        assert_eq!(printed_path("std/"), "std");
        assert_eq!(printed_path("std///"), "std");
    }

    #[test]
    fn a_leading_dot_is_not_printed() {
        assert_eq!(printed_path("./std/a.lus"), "std/a.lus");
        assert_eq!(printed_path("././std"), "std");
        assert_eq!(printed_path("."), "");
        assert_eq!(printed_path("./"), "");
    }

    #[test]
    fn the_root_keeps_its_separator() {
        assert_eq!(printed_path("/"), "/");
    }

    #[test]
    fn a_dot_dot_is_kept_as_it_was_given() {
        assert_eq!(printed_path("../std/a.lus"), "../std/a.lus");
    }

    #[test]
    fn a_file_that_is_not_there_gives_its_reason() {
        assert_eq!(read("no/such/file.lus"), Err("not found".to_string()));
    }
}
