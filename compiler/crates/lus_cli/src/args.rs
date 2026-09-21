//! The arguments of the command, read by hand.
//!
//! ```text
//! lus check [--root DIR]... [--format text|json] PATH...
//! lus dump tokens FILE
//! lus dump ast FILE
//! lus --version
//! ```
//!
//! An option may come before or after the paths. `--root` and `--format` take
//! the next argument as their value. Anything else that starts with `-` is an
//! unknown option, and every wrong use gives `None`.

/// What the run was asked to do.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Command {
    /// `lus check`: parse each file and report.
    Check(Check),
    /// `lus dump tokens FILE` or `lus dump ast FILE`.
    Dump {
        /// What to print.
        what: Dump,
        /// The one file to read.
        file: String,
    },
    /// `lus --version`.
    Version,
}

/// The arguments of `check`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Check {
    /// The directories that M1 will look for modules in. M0 only stores them.
    pub(crate) roots: Vec<String>,
    /// The form the diagnostics are printed in.
    pub(crate) format: Format,
    /// The files and directories to check, as they were given.
    pub(crate) paths: Vec<String>,
}

/// What `dump` prints.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Dump {
    /// The tokens of the file, one on each line.
    Tokens,
    /// The tree of the file, as S-expressions.
    Ast,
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
    let mut at = 0;
    while let Some(arg) = args.get(at) {
        match arg.as_str() {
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
    }))
}

/// The arguments after `dump`: what to print and the one file.
fn dump(args: &[String]) -> Option<Command> {
    let [what, file] = args else {
        return None;
    };
    let what = match what.as_str() {
        "tokens" => Dump::Tokens,
        "ast" => Dump::Ast,
        _ => return None,
    };
    Some(Command::Dump {
        what,
        file: file.clone(),
    })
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
            Some(Command::Dump {
                what: Dump::Tokens,
                file: "a.lus".to_string(),
            })
        );
        assert_eq!(
            read(&["dump", "ast", "a.lus"]),
            Some(Command::Dump {
                what: Dump::Ast,
                file: "a.lus".to_string(),
            })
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
}
