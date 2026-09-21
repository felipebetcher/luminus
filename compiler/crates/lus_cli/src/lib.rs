//! The `lus` command: it reads the arguments, runs the phases and prints the
//! diagnostics.

#![forbid(unsafe_code)]

mod args;
mod dump;
mod files;
mod output;

use std::io::Write;

use lus_diag::diagnostic::sort;
use lus_diag::source::SourceMap;
use lus_elab::items::collect;
use lus_elab::{DiskFiles, ModuleState, Session, load};
use lus_syntax::intern::Interner;
use lus_syntax::lexer::lex;
use lus_syntax::parser::parse;
use lus_syntax::print::print_ast;

use crate::args::{Check, Command, Dump, Format};

/// The five lines of the usage, printed on a wrong use.
const USAGE: &str = "\
lus check [--root DIR]... [--format text|json] PATH...
lus dump tokens FILE
lus dump ast FILE
lus dump modules [--root DIR]... PATH...
lus --version";

/// Runs the command. It writes what the user asked for to `out`, the
/// diagnostics of `dump` and the errors of the run to `err`, and returns the
/// exit status: 0 with no error, 1 with errors, 2 on a wrong use or when a
/// file cannot be read.
pub fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    match args::parse(args) {
        Some(Command::Check(check)) => check_files(&check, out, err),
        Some(Command::Dump(what)) => match what {
            Dump::Tokens(file) => dump_file(OneFile::Tokens, &file, out, err),
            Dump::Ast(file) => dump_file(OneFile::Tree, &file, out, err),
            Dump::Modules { roots, paths } => dump_modules(&roots, &paths, out, err),
        },
        Some(Command::Version) => {
            let _ = writeln!(out, "lus {}", env!("CARGO_PKG_VERSION"));
            0
        }
        None => usage(err),
    }
}

/// Prints the usage and gives the exit status of a wrong use.
fn usage(err: &mut dyn Write) -> u8 {
    let _ = writeln!(err, "{USAGE}");
    2
}

/// Which of the two dumps of one file is asked for. They read one file and
/// print what one phase made of it, so they share everything but that.
#[derive(Clone, Copy)]
enum OneFile {
    /// `dump tokens`: one token on each line.
    Tokens,
    /// `dump ast`: the tree as S-expressions.
    Tree,
}

/// `lus check`: finds the modules of the run, names their top level, and
/// prints the diagnostics to standard output in the order of the modules.
fn check_files(check: &Check, out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    let session = session_of(&check.roots, &check.paths);
    for input in session.input_errors() {
        output::io_error(err, &input.path, &input.reason);
    }
    output::write_diagnostics(out, session.diagnostics(), &session.sources, check.format);
    let not_checked = not_checked(&session);
    match check.format {
        Format::Text => {
            output::write_not_checked(err, &not_checked);
            output::write_count(err, session.diagnostics().len());
        }
        Format::Json => output::write_not_checked_json(out, &not_checked),
    }
    status(
        !session.input_errors().is_empty(),
        session.diagnostics().len(),
    )
}

/// `lus dump modules`: the module graph of the run on standard output, and the
/// diagnostics on standard error in text form, as the other dumps print them.
fn dump_modules(
    roots: &[String],
    paths: &[String],
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> u8 {
    let session = session_of(roots, paths);
    for input in session.input_errors() {
        output::io_error(err, &input.path, &input.reason);
    }
    let _ = write!(out, "{}", dump::print_modules(&session));
    output::write_diagnostics(err, session.diagnostics(), &session.sources, Format::Text);
    status(
        !session.input_errors().is_empty(),
        session.diagnostics().len(),
    )
}

/// The whole of phase 1 on the files of this machine: the module graph, and
/// then the top-level names of every module that is checked.
fn session_of(roots: &[String], paths: &[String]) -> Session {
    let mut session = load(&DiskFiles, roots, paths);
    collect(&mut session);
    session
}

/// The modules that were not checked, each with the module that is the reason,
/// in the order of the modules.
fn not_checked(session: &Session) -> Vec<(&str, &str)> {
    session
        .modules()
        .iter()
        .filter_map(|module| match &module.state {
            ModuleState::NotChecked { because } => {
                Some((module.name.as_str(), dump::reason(session, because)))
            }
            _ => None,
        })
        .collect()
}

/// `lus dump tokens FILE` and `lus dump ast FILE`: what the file becomes on
/// standard output, and its diagnostics on standard error in text form.
fn dump_file(what: OneFile, file: &str, out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    let display = files::printed_path(file);
    let text = match files::read(file) {
        Ok(text) => text,
        Err(reason) => {
            output::io_error(err, &display, &reason);
            return 2;
        }
    };
    let mut sources = SourceMap::new();
    let mut interner = Interner::new();
    let id = sources.add(display, text);
    let mut diags = match what {
        OneFile::Tokens => {
            let (tokens, diags) = lex(id, sources.text(id));
            for token in &tokens {
                // A span of the lexer is always inside the text and on a
                // character boundary, but a miss must not end the run.
                let text = sources.text(id).get(token.span.range()).unwrap_or("");
                let _ = writeln!(
                    out,
                    "{:?} {}..{} `{text}`",
                    token.kind, token.span.start, token.span.end
                );
            }
            diags
        }
        OneFile::Tree => {
            let (ast, diags) = parse(id, sources.text(id), &mut interner);
            let _ = write!(out, "{}", print_ast(&ast, sources.text(id), &interner));
            diags
        }
    };
    sort(&mut diags, &[id]);
    output::write_diagnostics(err, &diags, &sources, Format::Text);
    status(false, diags.len())
}

/// The exit status of a run: 2 when a file could not be read, 1 when the
/// files gave errors, 0 when nothing went wrong.
fn status(trouble: bool, errors: usize) -> u8 {
    if trouble {
        2
    } else if errors != 0 {
        1
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(args: &[&str]) -> (u8, String, String) {
        let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
        let mut out = Vec::new();
        let mut err = Vec::new();
        let status = run(&args, &mut out, &mut err);
        let out = String::from_utf8(out).unwrap_or_default();
        let err = String::from_utf8(err).unwrap_or_default();
        (status, out, err)
    }

    #[test]
    fn no_argument_prints_the_usage_and_returns_two() {
        let (status, out, err) = call(&[]);
        assert_eq!(status, 2);
        assert!(out.is_empty(), "{out}");
        assert_eq!(err, format!("{USAGE}\n"));
    }

    #[test]
    fn the_usage_has_the_five_lines() {
        let (_, _, err) = call(&["check"]);
        let lines: Vec<&str> = err.lines().collect();
        assert_eq!(lines.len(), 5, "{err}");
        assert!(lines[0].starts_with("lus check "), "{err}");
        assert_eq!(lines[1], "lus dump tokens FILE");
        assert_eq!(lines[2], "lus dump ast FILE");
        assert_eq!(lines[3], "lus dump modules [--root DIR]... PATH...");
        assert_eq!(lines[4], "lus --version");
    }

    #[test]
    fn the_status_says_what_the_run_found() {
        assert_eq!(status(false, 0), 0);
        assert_eq!(status(false, 3), 1);
        assert_eq!(status(true, 0), 2);
        // A file that could not be read weighs more than an error.
        assert_eq!(status(true, 3), 2);
    }
}
