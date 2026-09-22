//! The arguments of the command, read by hand.
//!
//! ```text
//! lus check [--root DIR]... [--format text|json] [--timings] PATH...
//! lus dump tokens FILE
//! lus dump ast FILE
//! lus dump modules [--root DIR]... PATH...
//! lus dump holes [--root DIR]... FILE
//! lus --version
//! ```
//!
//! An option may come before or after the paths. `--root` and `--format` take
//! the next argument as their value; `--timings` takes none. Anything else that starts with `-` is an
//! unknown option, and every wrong use gives `None`.

/// What the run was asked to do.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Command {
    /// `lus check`: find the modules, name the top level and report.
    Check(Check),
    /// `lus dump ...`: print what one phase made.
    Dump(Dump),
    /// `lus --version`.
    Version,
}

/// The arguments of `check`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Check {
    /// The directories a module is looked for in, in the order they were given.
    pub(crate) roots: Vec<String>,
    /// The form the diagnostics are printed in.
    pub(crate) format: Format,
    /// The files and directories to check, as they were given.
    pub(crate) paths: Vec<String>,
    /// Whether the time each phase took is printed to standard error.
    pub(crate) timings: bool,
}

/// What `dump` prints.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Dump {
    /// The tokens of one file, one on each line.
    Tokens(String),
    /// The tree of one file, as S-expressions.
    Ast(String),
    /// The modules of a run, in order.
    Modules {
        /// The directories a module is looked for in.
        roots: Vec<String>,
        /// The files and directories of the run, as they were given.
        paths: Vec<String>,
    },
    /// The definitions of one file as core terms.
    Core {
        /// The directories a module is looked for in.
        roots: Vec<String>,
        /// The one file whose definitions are printed.
        file: String,
    },
    /// The holes of one file with their goals and hypotheses.
    Holes {
        /// The directories a module is looked for in.
        roots: Vec<String>,
        /// The one file whose holes are printed.
        file: String,
    },
}

/// The form the diagnostics are printed in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Format {
    /// For a reader: the head line, the source line and the carets.
    Text,
    /// For a program: one JSON object on each line.
    Json,
}

impl Format {
    /// The form of that name, or nothing when the name is neither.
    fn named(name: &str) -> Option<Format> {
        match name {
            "text" => Some(Format::Text),
            "json" => Some(Format::Json),
            _ => None,
        }
    }
}

/// Reads the arguments, without the name of the program. A wrong use gives
/// `None`, and the caller prints the usage.
pub(crate) fn parse(args: &[String]) -> Option<Command> {
    let (first, rest) = args.split_first()?;
    match first.as_str() {
        // The version is asked for by itself. `check --version` is an unknown
        // option, as any other misplaced one.
        "--version" if rest.is_empty() => Some(Command::Version),
        "check" => check(rest),
        "dump" => dump(rest),
        _ => None,
    }
}

/// The arguments after `check`. It needs at least one path.
fn check(args: &[String]) -> Option<Command> {
    let mut roots = Vec::new();
    let mut format = Format::Text;
    let mut paths = Vec::new();
    let mut timings = false;
    let mut at = 0;
    while let Some(arg) = args.get(at) {
        match arg.as_str() {
            "--timings" => {
                timings = true;
                at += 1;
            }
            "--root" => {
                roots.push(args.get(at + 1)?.clone());
                at += 2;
            }
            "--format" => {
                format = Format::named(args.get(at + 1)?)?;
                at += 2;
            }
            option if option.starts_with('-') => return None,
            path => {
                paths.push(path.to_string());
                at += 1;
            }
        }
    }
    if paths.is_empty() {
        return None;
    }
    Some(Command::Check(Check {
        roots,
        format,
        paths,
        timings,
    }))
}

/// The arguments after `dump`: what to print, and what to print it of.
fn dump(args: &[String]) -> Option<Command> {
    let (what, rest) = args.split_first()?;
    let what = match what.as_str() {
        "tokens" => Dump::Tokens(one_file(rest)?),
        "ast" => Dump::Ast(one_file(rest)?),
        "modules" => modules(rest)?,
        "core" => {
            let (roots, file) = with_roots_and_one_file(rest)?;
            Dump::Core { roots, file }
        }
        "holes" => {
            let (roots, file) = with_roots_and_one_file(rest)?;
            Dump::Holes { roots, file }
        }
        _ => return None,
    };
    Some(Command::Dump(what))
}

/// The one file `dump tokens` and `dump ast` read. They take nothing else.
fn one_file(args: &[String]) -> Option<String> {
    let [file] = args else {
        return None;
    };
    Some(file.clone())
}

/// The arguments after `dump modules`: the roots and the paths, as `check`
/// takes them, without `--format`.
fn modules(args: &[String]) -> Option<Dump> {
    let (roots, paths) = with_roots(args)?;
    Some(Dump::Modules { roots, paths })
}

/// The roots and the one file of a dump that reads a whole run to print one
/// module: `dump core` and `dump holes`.
fn with_roots_and_one_file(args: &[String]) -> Option<(Vec<String>, String)> {
    let (roots, paths) = with_roots(args)?;
    let [file] = paths.as_slice() else {
        return None;
    };
    Some((roots, file.clone()))
}

/// The roots and the paths of a dump that reads a whole run. It takes
/// `--root` and nothing else, and it needs at least one path.
fn with_roots(args: &[String]) -> Option<(Vec<String>, Vec<String>)> {
    let mut roots = Vec::new();
    let mut paths = Vec::new();
    let mut at = 0;
    while let Some(arg) = args.get(at) {
        match arg.as_str() {
            "--root" => {
                roots.push(args.get(at + 1)?.clone());
                at += 2;
            }
            option if option.starts_with('-') => return None,
            path => {
                paths.push(path.to_string());
                at += 1;
            }
        }
    }
    if paths.is_empty() {
        return None;
    }
    Some((roots, paths))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(args: &[&str]) -> Option<Command> {
        let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
        parse(&args)
    }

    fn checked(args: &[&str]) -> Check {
        match read(args) {
            Some(Command::Check(check)) => check,
            other => panic!("expected a check, found {other:?}"),
        }
    }

    #[test]
    fn no_argument_is_a_wrong_use() {
        assert_eq!(read(&[]), None);
    }

    #[test]
    fn a_command_that_does_not_exist_is_a_wrong_use() {
        assert_eq!(read(&["build"]), None);
        assert_eq!(read(&["Check", "examples"]), None);
    }

    #[test]
    fn version_stands_alone() {
        assert_eq!(read(&["--version"]), Some(Command::Version));
        assert_eq!(read(&["--version", "examples"]), None);
        assert_eq!(read(&["check", "--version", "examples"]), None);
    }

    #[test]
    fn check_takes_its_paths() {
        let check = checked(&["check", "examples", "comparison"]);
        assert_eq!(check.paths, vec!["examples", "comparison"]);
        assert_eq!(check.format, Format::Text);
        assert!(check.roots.is_empty());
    }

    #[test]
    fn check_needs_a_path() {
        assert_eq!(read(&["check"]), None);
        assert_eq!(read(&["check", "--format", "json"]), None);
    }

    #[test]
    fn an_option_comes_before_or_after_the_paths() {
        let before = checked(&["check", "--format", "json", "--root", "lib", "examples"]);
        let after = checked(&["check", "examples", "--format", "json", "--root", "lib"]);
        assert_eq!(before, after);
        let between = checked(&["check", "--root", "lib", "examples", "--format", "json"]);
        assert_eq!(between, after);
    }

    #[test]
    fn timings_is_a_flag_of_check_alone() {
        assert!(!checked(&["check", "examples"]).timings);
        assert!(checked(&["check", "--timings", "examples"]).timings);
        assert!(checked(&["check", "examples", "--timings"]).timings);
        assert_eq!(read(&["dump", "core", "--timings", "a.lus"]), None);
    }

    #[test]
    fn root_may_repeat_and_keeps_its_order() {
        let check = checked(&["check", "--root", "lib", "--root", "vendor", "examples"]);
        assert_eq!(check.roots, vec!["lib", "vendor"]);
    }

    #[test]
    fn format_takes_text_or_json_and_nothing_else() {
        assert_eq!(
            checked(&["check", "--format", "text", "e"]).format,
            Format::Text
        );
        assert_eq!(
            checked(&["check", "--format", "json", "e"]).format,
            Format::Json
        );
        assert_eq!(read(&["check", "--format", "xml", "e"]), None);
        assert_eq!(read(&["check", "--format=json", "e"]), None);
    }

    #[test]
    fn an_option_without_its_value_is_a_wrong_use() {
        assert_eq!(read(&["check", "examples", "--root"]), None);
        assert_eq!(read(&["check", "examples", "--format"]), None);
    }

    #[test]
    fn an_unknown_option_is_a_wrong_use() {
        assert_eq!(read(&["check", "--quiet", "examples"]), None);
        assert_eq!(read(&["check", "-r", "lib", "examples"]), None);
    }

    #[test]
    fn dump_takes_one_word_and_one_file() {
        assert_eq!(
            read(&["dump", "tokens", "a.lus"]),
            Some(Command::Dump(Dump::Tokens("a.lus".to_string())))
        );
        assert_eq!(
            read(&["dump", "ast", "a.lus"]),
            Some(Command::Dump(Dump::Ast("a.lus".to_string())))
        );
    }

    #[test]
    fn dump_takes_no_other_shape() {
        assert_eq!(read(&["dump"]), None);
        assert_eq!(read(&["dump", "ast"]), None);
        assert_eq!(read(&["dump", "ast", "a.lus", "b.lus"]), None);
        assert_eq!(read(&["dump", "types", "a.lus"]), None);
        assert_eq!(read(&["dump", "ast", "--format", "json"]), None);
    }

    #[test]
    fn dump_modules_takes_the_roots_and_the_paths() {
        assert_eq!(
            read(&[
                "dump",
                "modules",
                "--root",
                "examples",
                "examples",
                "comparison"
            ]),
            Some(Command::Dump(Dump::Modules {
                roots: vec!["examples".to_string()],
                paths: vec!["examples".to_string(), "comparison".to_string()],
            }))
        );
        // A root may come after the paths and may repeat, as for `check`.
        assert_eq!(
            read(&[
                "dump", "modules", "a.lus", "--root", "lib", "--root", "vendor"
            ]),
            Some(Command::Dump(Dump::Modules {
                roots: vec!["lib".to_string(), "vendor".to_string()],
                paths: vec!["a.lus".to_string()],
            }))
        );
    }

    #[test]
    fn dump_core_takes_the_roots_and_one_file() {
        assert_eq!(
            read(&["dump", "core", "--root", "examples", "examples/prelude.lus"]),
            Some(Command::Dump(Dump::Core {
                roots: vec!["examples".to_string()],
                file: "examples/prelude.lus".to_string(),
            }))
        );
        // One file and no more: the dump prints the definitions of one module.
        assert_eq!(read(&["dump", "core", "a.lus", "b.lus"]), None);
        assert_eq!(read(&["dump", "core"]), None);
        assert_eq!(read(&["dump", "core", "--root", "lib"]), None);
        assert_eq!(read(&["dump", "core", "a.lus", "--root"]), None);
        assert_eq!(read(&["dump", "core", "--format", "json", "a.lus"]), None);
    }

    #[test]
    fn dump_holes_takes_the_roots_and_one_file() {
        assert_eq!(
            read(&["dump", "holes", "--root", "examples", "examples/vec.lus"]),
            Some(Command::Dump(Dump::Holes {
                roots: vec!["examples".to_string()],
                file: "examples/vec.lus".to_string(),
            }))
        );
        // One file and no more, as `dump core` takes.
        assert_eq!(read(&["dump", "holes", "a.lus", "b.lus"]), None);
        assert_eq!(read(&["dump", "holes"]), None);
        assert_eq!(read(&["dump", "holes", "--root", "lib"]), None);
        assert_eq!(read(&["dump", "holes", "a.lus", "--root"]), None);
        assert_eq!(read(&["dump", "holes", "--format", "json", "a.lus"]), None);
    }

    #[test]
    fn dump_modules_needs_a_path_and_takes_no_other_option() {
        assert_eq!(read(&["dump", "modules"]), None);
        assert_eq!(read(&["dump", "modules", "--root", "lib"]), None);
        assert_eq!(read(&["dump", "modules", "a.lus", "--root"]), None);
        assert_eq!(
            read(&["dump", "modules", "--format", "json", "a.lus"]),
            None
        );
        assert_eq!(read(&["dump", "modules", "-r", "lib", "a.lus"]), None);
    }
}
