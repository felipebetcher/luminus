//! The arguments of the command, read by hand.
//!
//! ```text
//! lus check [--root NAME=DIR]... [--target arm64-apple|x86_64-linux]
//!           [--format text|json] [--timings] [--fix] [--fix-only CODES]
//!           [--deny-warnings] [--runs FILE] PATH...
//! lus build [--root NAME=DIR]... [--target arm64-apple|x86_64-linux]
//!           [--no-attributes] [--also-no-attributes OUT] [--emit-ir] [--timings]
//!           [-l NAME] [-L DIR]... -o OUT FILE [INPUT]...
//! lus run [--root NAME=DIR]... [-l NAME] [-L DIR]... FILE [INPUT]...
//! lus dump tokens FILE
//! lus dump ast FILE
//! lus dump modules [--root NAME=DIR]... PATH...
//! lus dump core [--root NAME=DIR]... [--target arm64-apple|x86_64-linux] FILE
//! lus dump holes [--root NAME=DIR]... FILE
//! lus dump rir [--root NAME=DIR]... [--target arm64-apple|x86_64-linux] FILE
//! lus --version
//! ```
//!
//! An option may come before or after the paths. `--root`, `--format`,
//! `--target`, `-o`, `-l` and `-L` take the next argument as their value; the
//! flags take none. An `INPUT` is a path that ends in `.c`, `.o` or `.a`, which
//! `clang` links with the program; `-l`, `-L` and the inputs keep their order. A root is a name and a directory, `std=std`: the name is the head of
//! every path into it (`lang.md` 2.2), so a root without a name is a wrong
//! use. Anything else that starts with `-` is an unknown option, and every
//! wrong use gives `None`.

use lus_backend::driver::Link;
use lus_backend::layout::Target;
use lus_syntax::token::TokenKind;

/// A root of the run: the name paths into it start with, and its directory.
pub(crate) type Root = (String, String);

/// The value of `--root`, `name=dir`. A root without a name, or with a name
/// that is no identifier, is a wrong use: the name is the head of a path in
/// the source, so it is written as a name is (`lang.md` 2.1).
pub(crate) fn root_named(value: &str) -> Option<Root> {
    let (name, dir) = value.split_once('=')?;
    if !is_identifier(name) {
        return None;
    }
    Some((name.to_string(), dir.to_string()))
}

/// Whether a text is a name of the source: a letter or `_`, then letters,
/// digits and `_`, and neither `_` alone, which is the hole, nor a reserved
/// word.
fn is_identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    (first == b'_' || first.is_ascii_alphabetic())
        && bytes.all(|byte| byte == b'_' || byte.is_ascii_alphanumeric())
        && text != "_"
        && TokenKind::reserved(text).is_none()
}

/// What the run was asked to do.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Command {
    /// `lus check`: find the modules, name the top level and report.
    Check(Check),
    /// `lus build`: check one program and make an executable of it.
    Build(Build),
    /// `lus run`: build one program into a temporary file and run it.
    Run(Running),
    /// `lus dump ...`: print what one phase made.
    Dump(Dump),
    /// `lus --version`.
    Version,
}

/// The arguments of `check`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Check {
    /// The directories a module is looked for in, in the order they were given.
    pub(crate) roots: Vec<Root>,
    /// The form the diagnostics are printed in.
    pub(crate) format: Format,
    /// The files and directories to check, as they were given.
    pub(crate) paths: Vec<String>,
    /// Whether the time each phase took is printed to standard error.
    pub(crate) timings: bool,
    /// The machine `std.target` names, or `None` for this one.
    pub(crate) target: Option<Target>,
    /// What `--fix` applies: nothing without it, every fix, or the fixes of
    /// the codes `--fix-only` names.
    pub(crate) fix: Fixing,
    /// The file `--runs` names, whose lines are the roots and paths of one
    /// run each, in place of those of the command line.
    pub(crate) runs: Option<String>,
    /// Whether a warning fails the run as an error does (`lang.md` 8).
    pub(crate) deny_warnings: bool,
}

/// What `lus check` applies of the fixes of its errors.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Fixing {
    /// Nothing: the run reports.
    No,
    /// Every fix.
    Every,
    /// The fixes of these codes.
    Only(Vec<lus_diag::codes::Code>),
}

/// The arguments of `build`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Build {
    /// The program and the directories its modules are looked for in.
    pub(crate) program: Entry,
    /// The machine to build for, or `None` for this one.
    pub(crate) target: Option<Target>,
    /// False with `--no-attributes`: no fact a proof gave reaches LLVM.
    pub(crate) attributes: bool,
    /// With `--also-no-attributes OUT`: a second output, the same checked
    /// program built with no attribute, so the two builds share one check.
    pub(crate) also_no_attributes: Option<String>,
    /// Whether the LLVM IR is kept beside the output.
    pub(crate) emit_ir: bool,
    /// Whether the time each phase took is printed to standard error.
    pub(crate) timings: bool,
    /// The file to write.
    pub(crate) out: String,
    /// What `clang` links with the program, in order.
    pub(crate) link: Vec<Link>,
}

/// The arguments of `run`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Running {
    /// The program and the directories its modules are looked for in.
    pub(crate) program: Entry,
    /// What `clang` links with the program, in order.
    pub(crate) link: Vec<Link>,
}

/// The one file of a program and the roots its imports are found in.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Entry {
    /// The directories a module is looked for in, in the order they were given.
    pub(crate) roots: Vec<Root>,
    /// The file that defines `main`.
    pub(crate) file: String,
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
        roots: Vec<Root>,
        /// The files and directories of the run, as they were given.
        paths: Vec<String>,
    },
    /// The definitions of one file as core terms.
    Core {
        /// The directories a module is looked for in.
        roots: Vec<Root>,
        /// The one file whose definitions are printed.
        file: String,
        /// The machine `std.target` names, or `None` for this one.
        target: Option<Target>,
    },
    /// The holes of one file with their goals and hypotheses.
    Holes {
        /// The directories a module is looked for in.
        roots: Vec<Root>,
        /// The one file whose holes are printed.
        file: String,
    },
    /// The program whose `main` one file defines, lowered to the runtime IR.
    /// The machine is `--target`, or this one.
    Rir(Entry, Option<Target>),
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
        "build" => build(rest),
        "run" => run(rest),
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
    let mut target = None;
    let mut fix = Fixing::No;
    let mut runs = None;
    let mut deny_warnings = false;
    let mut at = 0;
    while let Some(arg) = args.get(at) {
        match arg.as_str() {
            "--timings" => {
                timings = true;
                at += 1;
            }
            "--deny-warnings" => {
                deny_warnings = true;
                at += 1;
            }
            "--fix" if fix == Fixing::No => {
                fix = Fixing::Every;
                at += 1;
            }
            "--fix-only" if fix == Fixing::No => {
                fix = Fixing::Only(crate::fix::codes_named(args.get(at + 1)?)?);
                at += 2;
            }
            "--runs" if runs.is_none() => {
                runs = Some(args.get(at + 1)?.clone());
                at += 2;
            }
            "--target" => {
                if target.is_some() {
                    return None;
                }
                target = Some(target_named(args.get(at + 1)?)?);
                at += 2;
            }
            "--root" => {
                roots.push(root_named(args.get(at + 1)?)?);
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
    // The runs of a file take their roots and paths from it, and the
    // command line gives none.
    let given = !roots.is_empty() || !paths.is_empty();
    if (runs.is_some() && given) || (runs.is_none() && paths.is_empty()) {
        return None;
    }
    Some(Command::Check(Check {
        roots,
        format,
        paths,
        timings,
        target,
        fix,
        runs,
        deny_warnings,
    }))
}

/// The arguments after `build`. It needs `-o` and exactly one file; an option
/// that takes a value may be given once.
fn build(args: &[String]) -> Option<Command> {
    let mut roots = Vec::new();
    let mut target = None;
    let mut attributes = true;
    let mut also_no_attributes = None;
    let mut emit_ir = false;
    let mut timings = false;
    let mut out = None;
    let mut files = Vec::new();
    let mut link = Vec::new();
    let mut at = 0;
    while let Some(arg) = args.get(at) {
        if let Some(taken) = linked(args, at, &mut link)? {
            at += taken;
            continue;
        }
        match arg.as_str() {
            "--no-attributes" => attributes = false,
            "--also-no-attributes" => {
                if also_no_attributes.is_some() {
                    return None;
                }
                also_no_attributes = Some(args.get(at + 1)?.clone());
                at += 1;
            }
            "--emit-ir" => emit_ir = true,
            "--timings" => timings = true,
            "--root" => {
                roots.push(root_named(args.get(at + 1)?)?);
                at += 1;
            }
            "--target" => {
                if target.is_some() {
                    return None;
                }
                target = Some(target_named(args.get(at + 1)?)?);
                at += 1;
            }
            "-o" => {
                if out.is_some() {
                    return None;
                }
                out = Some(args.get(at + 1)?.clone());
                at += 1;
            }
            option if option.starts_with('-') => return None,
            file => files.push(file.to_string()),
        }
        at += 1;
    }
    let [file] = files.as_slice() else {
        return None;
    };
    Some(Command::Build(Build {
        program: Entry {
            roots,
            file: file.clone(),
        },
        target,
        attributes,
        also_no_attributes,
        emit_ir,
        timings,
        out: out?,
        link,
    }))
}

/// The arguments after `run`: the roots, one file, and what to link.
fn run(args: &[String]) -> Option<Command> {
    let mut roots = Vec::new();
    let mut files = Vec::new();
    let mut link = Vec::new();
    let mut at = 0;
    while let Some(arg) = args.get(at) {
        if let Some(taken) = linked(args, at, &mut link)? {
            at += taken;
            continue;
        }
        match arg.as_str() {
            "--root" => {
                roots.push(root_named(args.get(at + 1)?)?);
                at += 2;
            }
            option if option.starts_with('-') => return None,
            file => {
                files.push(file.to_string());
                at += 1;
            }
        }
    }
    let [file] = files.as_slice() else {
        return None;
    };
    Some(Command::Run(Running {
        program: Entry {
            roots,
            file: file.clone(),
        },
        link,
    }))
}

/// Reads one thing to link at `arguments[at]` into `link`: `-l NAME` or `-lNAME`,
/// `-L DIR` or `-LDIR`, or a path that ends in `.c`, `.o` or `.a`. Gives how
/// many arguments it took, `Some(None)` when the argument is none of these,
/// and `None` when `-l` or `-L` has no value.
fn linked(args: &[String], at: usize, link: &mut Vec<Link>) -> Option<Option<usize>> {
    let Some(arg) = args.get(at) else {
        return Some(None);
    };
    for (flag, make) in [
        ("-l", Link::Library as fn(String) -> Link),
        ("-L", |dir: String| Link::Directory(dir.into())),
    ] {
        if arg == flag {
            let value = args.get(at + 1)?;
            if value.is_empty() || value.starts_with('-') {
                return None;
            }
            link.push(make(value.clone()));
            return Some(Some(2));
        }
        if let Some(value) = arg.strip_prefix(flag)
            && !value.is_empty()
        {
            link.push(make(value.to_string()));
            return Some(Some(1));
        }
    }
    let input = !arg.starts_with('-')
        && [".c", ".o", ".a"]
            .iter()
            .any(|end| arg.len() > end.len() && arg.ends_with(end));
    if input {
        link.push(Link::Input(arg.into()));
        return Some(Some(1));
    }
    Some(None)
}

/// The machine a name of `--target` stands for.
fn target_named(name: &str) -> Option<Target> {
    match name {
        "arm64-apple" => Some(Target::Arm64Apple),
        "x86_64-linux" => Some(Target::X8664Linux),
        _ => None,
    }
}

/// The arguments after `dump`: what to print, and what to print it of.
fn dump(args: &[String]) -> Option<Command> {
    let (what, rest) = args.split_first()?;
    let what = match what.as_str() {
        "tokens" => Dump::Tokens(one_file(rest)?),
        "ast" => Dump::Ast(one_file(rest)?),
        "modules" => modules(rest)?,
        "core" => {
            let (target, rest) = target_option(rest)?;
            let (roots, file) = with_roots_and_one_file(&rest)?;
            Dump::Core {
                roots,
                file,
                target,
            }
        }
        "holes" => {
            let (roots, file) = with_roots_and_one_file(rest)?;
            Dump::Holes { roots, file }
        }
        "rir" => {
            let (target, rest) = target_option(rest)?;
            let (roots, file) = with_roots_and_one_file(&rest)?;
            Dump::Rir(Entry { roots, file }, target)
        }
        _ => return None,
    };
    Some(Command::Dump(what))
}

/// One `--target` among the arguments, taken out of them: the machine `dump
/// core` elaborates for and `dump rir` lowers for, which is this one by
/// default. Two are an error, as for `check`.
fn target_option(args: &[String]) -> Option<(Option<Target>, Vec<String>)> {
    let mut target = None;
    let mut rest = Vec::with_capacity(args.len());
    let mut at = 0;
    while let Some(arg) = args.get(at) {
        if arg == "--target" {
            if target.is_some() {
                return None;
            }
            target = Some(target_named(args.get(at + 1)?)?);
            at += 2;
        } else {
            rest.push(arg.clone());
            at += 1;
        }
    }
    Some((target, rest))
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

/// The roots and the one file of a command that reads a whole run for one
/// module: `dump core`, `dump holes` and `dump rir`.
fn with_roots_and_one_file(args: &[String]) -> Option<(Vec<Root>, String)> {
    let (roots, paths) = with_roots(args)?;
    let [file] = paths.as_slice() else {
        return None;
    };
    Some((roots, file.clone()))
}

/// The roots and the paths of a dump that reads a whole run. It takes
/// `--root` and nothing else, and it needs at least one path.
fn with_roots(args: &[String]) -> Option<(Vec<Root>, Vec<String>)> {
    let mut roots = Vec::new();
    let mut paths = Vec::new();
    let mut at = 0;
    while let Some(arg) = args.get(at) {
        match arg.as_str() {
            "--root" => {
                roots.push(root_named(args.get(at + 1)?)?);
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

    /// A root whose name is its directory.
    fn root(name: &str) -> Root {
        (name.to_string(), name.to_string())
    }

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
    fn a_command_that_does_not_exist_is_a_wrong_use() {
        assert_eq!(read(&["make"]), None);
        assert_eq!(read(&["Build", "-o", "a", "a.lus"]), None);
        assert_eq!(read(&["Check", "std"]), None);
    }

    #[test]
    fn version_stands_alone() {
        assert_eq!(read(&["--version"]), Some(Command::Version));
        assert_eq!(read(&["--version", "std"]), None);
        assert_eq!(read(&["check", "--version", "std"]), None);
    }

    #[test]
    fn check_takes_its_paths() {
        let check = checked(&["check", "std", "examples"]);
        assert_eq!(check.paths, vec!["std", "examples"]);
        assert_eq!(check.format, Format::Text);
        assert!(check.roots.is_empty());
    }

    #[test]
    fn check_takes_a_target_once() {
        assert_eq!(checked(&["check", "std"]).target, None);
        assert_eq!(
            checked(&["check", "--target", "x86_64-linux", "std"]).target,
            Some(Target::X8664Linux)
        );
        assert_eq!(read(&["check", "--target", "riscv", "std"]), None);
        assert_eq!(
            read(&[
                "check",
                "--target",
                "arm64-apple",
                "--target",
                "arm64-apple",
                "std"
            ]),
            None
        );
    }

    #[test]
    fn check_needs_a_path() {
        assert_eq!(read(&["check"]), None);
        assert_eq!(read(&["check", "--format", "json"]), None);
    }

    #[test]
    fn check_fixes_every_error_or_the_codes_it_names() {
        assert_eq!(checked(&["check", "std"]).fix, Fixing::No);
        assert_eq!(checked(&["check", "--fix", "std"]).fix, Fixing::Every);
        assert_eq!(
            checked(&["check", "--fix-only", "LUS2052,LUS2054", "std"]).fix,
            Fixing::Only(vec![
                lus_diag::codes::Code(2052),
                lus_diag::codes::Code(2054)
            ])
        );
        assert_eq!(read(&["check", "--fix-only", "2052", "std"]), None);
        assert_eq!(read(&["check", "--fix", "--fix", "std"]), None);
        assert_eq!(
            read(&["check", "--fix", "--fix-only", "LUS2052", "std"]),
            None
        );
    }

    #[test]
    fn runs_take_the_place_of_the_roots_and_the_paths() {
        let check = checked(&["check", "--runs", "runs.txt"]);
        assert_eq!(check.runs.as_deref(), Some("runs.txt"));
        assert!(check.paths.is_empty());
        assert_eq!(read(&["check", "--runs", "runs.txt", "std"]), None);
        assert_eq!(
            read(&["check", "--runs", "runs.txt", "--root", "std=std"]),
            None
        );
    }

    #[test]
    fn an_option_comes_before_or_after_the_paths() {
        let before = checked(&["check", "--format", "json", "--root", "lib=lib", "std"]);
        let after = checked(&["check", "std", "--format", "json", "--root", "lib=lib"]);
        assert_eq!(before, after);
        let between = checked(&["check", "--root", "lib=lib", "std", "--format", "json"]);
        assert_eq!(between, after);
    }

    #[test]
    fn timings_is_a_flag_of_check_alone() {
        assert!(!checked(&["check", "std"]).timings);
        assert!(checked(&["check", "--timings", "std"]).timings);
        assert!(checked(&["check", "std", "--timings"]).timings);
        assert_eq!(read(&["dump", "core", "--timings", "a.lus"]), None);
    }

    #[test]
    fn root_may_repeat_and_keeps_its_order() {
        let check = checked(&[
            "check",
            "--root",
            "lib=lib",
            "--root",
            "vendor=vendor",
            "std",
        ]);
        assert_eq!(check.roots, vec![root("lib"), root("vendor")]);
    }

    #[test]
    fn a_root_has_a_name_and_a_directory() {
        let check = checked(&["check", "--root", "std=lib/std", "a.lus"]);
        assert_eq!(
            check.roots,
            vec![("std".to_string(), "lib/std".to_string())]
        );
        // A root without a name is refused, and so is an empty name.
        assert_eq!(read(&["check", "--root", "lib", "a.lus"]), None);
        assert_eq!(read(&["check", "--root", "=lib", "a.lus"]), None);
        assert_eq!(read(&["dump", "modules", "--root", "lib", "a.lus"]), None);
        assert_eq!(read(&["build", "--root", "lib", "-o", "o", "a.lus"]), None);
    }

    #[test]
    fn a_root_name_is_an_identifier() {
        assert_eq!(
            checked(&["check", "--root", "_std2=lib", "a.lus"]).roots,
            vec![("_std2".to_string(), "lib".to_string())]
        );
        for name in ["a.b", "2std", "st-d", "std/x", "_", "type", "self", " std"] {
            let value = format!("{name}=lib");
            assert_eq!(read(&["check", "--root", &value, "a.lus"]), None, "{name}");
        }
        // Only the first `=` parts the name from the directory.
        assert_eq!(
            checked(&["check", "--root", "std=a=b", "a.lus"]).roots,
            vec![("std".to_string(), "a=b".to_string())]
        );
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
        assert_eq!(read(&["check", "std", "--root"]), None);
        assert_eq!(read(&["check", "std", "--format"]), None);
    }

    #[test]
    fn an_unknown_option_is_a_wrong_use() {
        assert_eq!(read(&["check", "--quiet", "std"]), None);
        assert_eq!(read(&["check", "-r", "lib", "std"]), None);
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
            read(&["dump", "modules", "--root", "std=std", "std", "examples"]),
            Some(Command::Dump(Dump::Modules {
                roots: vec![root("std")],
                paths: vec!["std".to_string(), "examples".to_string()],
            }))
        );
        // A root may come after the paths and may repeat, as for `check`.
        assert_eq!(
            read(&[
                "dump",
                "modules",
                "a.lus",
                "--root",
                "lib=lib",
                "--root",
                "vendor=vendor"
            ]),
            Some(Command::Dump(Dump::Modules {
                roots: vec![root("lib"), root("vendor")],
                paths: vec!["a.lus".to_string()],
            }))
        );
    }

    #[test]
    fn dump_core_takes_the_roots_one_file_and_a_target() {
        assert_eq!(
            read(&["dump", "core", "--root", "std=std", "std/prelude.lus"]),
            Some(Command::Dump(Dump::Core {
                roots: vec![root("std")],
                file: "std/prelude.lus".to_string(),
                target: None,
            }))
        );
        assert_eq!(
            read(&["dump", "core", "--target", "arm64-apple", "a.lus"]),
            Some(Command::Dump(Dump::Core {
                roots: Vec::new(),
                file: "a.lus".to_string(),
                target: Some(Target::Arm64Apple),
            }))
        );
        // One file and no more: the dump prints the definitions of one module.
        assert_eq!(read(&["dump", "core", "a.lus", "b.lus"]), None);
        assert_eq!(read(&["dump", "core"]), None);
        assert_eq!(read(&["dump", "core", "--root", "lib=lib"]), None);
        assert_eq!(read(&["dump", "core", "a.lus", "--root"]), None);
        assert_eq!(read(&["dump", "core", "--format", "json", "a.lus"]), None);
        assert_eq!(read(&["dump", "core", "--target", "riscv", "a.lus"]), None);
    }

    #[test]
    fn dump_holes_takes_the_roots_and_one_file() {
        assert_eq!(
            read(&["dump", "holes", "--root", "std=std", "std/vec.lus"]),
            Some(Command::Dump(Dump::Holes {
                roots: vec![root("std")],
                file: "std/vec.lus".to_string(),
            }))
        );
        // One file and no more, as `dump core` takes.
        assert_eq!(read(&["dump", "holes", "a.lus", "b.lus"]), None);
        assert_eq!(read(&["dump", "holes"]), None);
        assert_eq!(read(&["dump", "holes", "--root", "lib=lib"]), None);
        assert_eq!(read(&["dump", "holes", "a.lus", "--root"]), None);
        assert_eq!(read(&["dump", "holes", "--format", "json", "a.lus"]), None);
    }

    #[test]
    fn dump_modules_needs_a_path_and_takes_no_other_option() {
        assert_eq!(read(&["dump", "modules"]), None);
        assert_eq!(read(&["dump", "modules", "--root", "lib=lib"]), None);
        assert_eq!(read(&["dump", "modules", "a.lus", "--root"]), None);
        assert_eq!(
            read(&["dump", "modules", "--format", "json", "a.lus"]),
            None
        );
        assert_eq!(read(&["dump", "modules", "-r", "lib", "a.lus"]), None);
    }

    fn built(args: &[&str]) -> Build {
        match read(args) {
            Some(Command::Build(build)) => build,
            other => panic!("expected a build, found {other:?}"),
        }
    }

    fn program(roots: &[&str], file: &str) -> Entry {
        Entry {
            roots: roots.iter().map(|name| root(name)).collect(),
            file: file.to_string(),
        }
    }

    #[test]
    fn build_takes_the_output_and_one_file() {
        let build = built(&["build", "-o", "hello", "hello.lus"]);
        assert_eq!(build.program, program(&[], "hello.lus"));
        assert_eq!(build.out, "hello");
        assert_eq!(build.target, None);
        assert!(build.attributes);
        assert_eq!(build.also_no_attributes, None);
        assert!(!build.emit_ir);
        assert!(!build.timings);
    }

    #[test]
    fn build_takes_every_option_before_or_after_the_file() {
        let before = built(&[
            "build",
            "--root",
            "std=std",
            "--target",
            "x86_64-linux",
            "--no-attributes",
            "--also-no-attributes",
            "plain",
            "--emit-ir",
            "--timings",
            "-o",
            "out",
            "a.lus",
        ]);
        let after = built(&[
            "build",
            "a.lus",
            "--timings",
            "-o",
            "out",
            "--emit-ir",
            "--no-attributes",
            "--also-no-attributes",
            "plain",
            "--target",
            "x86_64-linux",
            "--root",
            "std=std",
        ]);
        assert_eq!(before, after);
        assert_eq!(before.program, program(&["std"], "a.lus"));
        assert_eq!(before.target, Some(Target::X8664Linux));
        assert!(!before.attributes);
        assert_eq!(before.also_no_attributes.as_deref(), Some("plain"));
        assert!(before.emit_ir);
        assert!(before.timings);
        assert_eq!(
            built(&["build", "--target", "arm64-apple", "-o", "o", "a.lus"]).target,
            Some(Target::Arm64Apple)
        );
    }

    #[test]
    fn build_needs_the_output_and_exactly_one_file() {
        assert_eq!(read(&["build"]), None);
        assert_eq!(read(&["build", "a.lus"]), None);
        assert_eq!(read(&["build", "-o", "out"]), None);
        assert_eq!(read(&["build", "-o", "out", "a.lus", "b.lus"]), None);
        assert_eq!(read(&["build", "a.lus", "-o"]), None);
        assert_eq!(read(&["build", "-o", "x", "-o", "y", "a.lus"]), None);
    }

    #[test]
    fn build_takes_the_two_targets_and_no_other_option() {
        assert_eq!(read(&["build", "--target", "riscv", "-o", "o", "a"]), None);
        assert_eq!(read(&["build", "-o", "o", "a", "--target"]), None);
        assert_eq!(
            read(&[
                "build",
                "--target",
                "arm64-apple",
                "--target",
                "arm64-apple",
                "-o",
                "o",
                "a"
            ]),
            None
        );
        assert_eq!(read(&["build", "--format", "json", "-o", "o", "a"]), None);
        assert_eq!(read(&["build", "--attributes", "-o", "o", "a"]), None);
    }

    #[test]
    fn run_takes_the_roots_and_one_file() {
        assert_eq!(
            read(&["run", "--root", "std=std", "examples/hello.lus"]),
            Some(Command::Run(Running {
                program: program(&["std"], "examples/hello.lus"),
                link: Vec::new(),
            }))
        );
        assert_eq!(read(&["run"]), None);
        assert_eq!(read(&["run", "a.lus", "b.lus"]), None);
        assert_eq!(read(&["run", "--timings", "a.lus"]), None);
        assert_eq!(read(&["run", "-o", "out", "a.lus"]), None);
    }

    #[test]
    fn build_and_run_take_what_to_link_in_order() {
        let build = built(&[
            "build", "-L", "lib", "-o", "out", "a.lus", "b.c", "-lm", "c.o", "-l", "z", "-Lmore",
            "d.a",
        ]);
        assert_eq!(build.program, program(&[], "a.lus"));
        assert_eq!(
            build.link,
            vec![
                Link::Directory("lib".into()),
                Link::Input("b.c".into()),
                Link::Library("m".to_string()),
                Link::Input("c.o".into()),
                Link::Library("z".to_string()),
                Link::Directory("more".into()),
                Link::Input("d.a".into()),
            ]
        );
        assert_eq!(
            read(&["run", "a.lus", "-l", "m", "b.o"]),
            Some(Command::Run(Running {
                program: program(&[], "a.lus"),
                link: vec![Link::Library("m".to_string()), Link::Input("b.o".into())],
            }))
        );
    }

    #[test]
    fn a_flag_to_link_needs_its_value() {
        assert_eq!(read(&["build", "-o", "out", "a.lus", "-l"]), None);
        assert_eq!(read(&["build", "-o", "out", "a.lus", "-L"]), None);
        assert_eq!(read(&["build", "-l", "-o", "out", "a.lus"]), None);
        assert_eq!(read(&["run", "a.lus", "-L", ""]), None);
        // A file that is no input to link is a second program.
        assert_eq!(read(&["run", "a.lus", "b.h"]), None);
        assert_eq!(read(&["check", "-l", "m", "a.lus"]), None);
    }

    #[test]
    fn dump_rir_takes_the_roots_one_file_and_a_target() {
        assert_eq!(
            read(&["dump", "rir", "a.lus", "--root", "std=std"]),
            Some(Command::Dump(Dump::Rir(program(&["std"], "a.lus"), None)))
        );
        assert_eq!(
            read(&[
                "dump",
                "rir",
                "--target",
                "x86_64-linux",
                "a.lus",
                "--root",
                "std=std"
            ]),
            Some(Command::Dump(Dump::Rir(
                program(&["std"], "a.lus"),
                Some(Target::X8664Linux)
            )))
        );
        assert_eq!(read(&["dump", "rir"]), None);
        assert_eq!(read(&["dump", "rir", "a.lus", "b.lus"]), None);
        assert_eq!(read(&["dump", "rir", "--target", "riscv", "a.lus"]), None);
        assert_eq!(
            read(&[
                "dump",
                "rir",
                "--target",
                "x86_64-linux",
                "--target",
                "arm64-apple",
                "a.lus"
            ]),
            None
        );
    }
}
