//! The `lus` command: it reads the arguments, runs the phases and prints the
//! diagnostics.

#![forbid(unsafe_code)]

mod args;
mod files;
mod output;

use std::io::Write;
use std::path::Path;

use lus_diag::diagnostic::{Diagnostic, sort};
use lus_diag::source::SourceMap;
use lus_syntax::intern::Interner;
use lus_syntax::lexer::lex;
use lus_syntax::parser::parse;
use lus_syntax::print::print_ast;

use crate::args::{Check, Command, Dump, Format};

/// The four lines of the usage, printed on a wrong use.
const USAGE: &str = "\
lus check [--root DIR]... [--format text|json] PATH...
lus dump tokens FILE
lus dump ast FILE
lus --version";

/// Runs the command. It writes what the user asked for to `out`, the
/// diagnostics of `dump` and the errors of the run to `err`, and returns the
/// exit status: 0 with no error, 1 with errors, 2 on a wrong use or when a
/// file cannot be read.
pub fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    match args::parse(args) {
        Some(Command::Check(check)) => check_files(&check, out, err),
        Some(Command::Dump { what, file }) => dump_file(what, &file, out, err),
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

/// `lus check`: parses every file of the arguments and prints the diagnostics
/// to standard output, in the order of the files and then of the positions.
fn check_files(check: &Check, out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    // `--root` is stored and M1 uses it to find the modules of an `import`.
    let _ = &check.roots;
    let (found, mut trouble) = files::collect(&check.paths, err);
    let mut sources = SourceMap::new();
    let mut interner = Interner::new();
    let mut order = Vec::new();
    let mut diags: Vec<Diagnostic> = Vec::new();
    for file in &found {
        let text = match files::read(&file.path) {
            Ok(text) => text,
            Err(reason) => {
                output::io_error(err, &file.display, &reason);
                trouble = true;
                continue;
            }
        };
        let id = sources.add(file.display.clone(), text);
        order.push(id);
        let (_, found_diags) = parse(id, sources.text(id), &mut interner);
        diags.extend(found_diags);
    }
    sort(&mut diags, &order);
    output::write_diagnostics(out, &diags, &sources, check.format);
    if check.format == Format::Text {
        output::write_count(err, diags.len());
    }
    status(trouble, diags.len())
}

/// `lus dump tokens FILE` and `lus dump ast FILE`: what the file becomes on
/// standard output, and its diagnostics on standard error in text form.
fn dump_file(what: Dump, file: &str, out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    let display = files::printed_path(file, &[]);
    let text = match files::read(Path::new(file)) {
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
        Dump::Tokens => {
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
        Dump::Ast => {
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
    fn the_usage_has_the_four_lines() {
        let (_, _, err) = call(&["check"]);
        let lines: Vec<&str> = err.lines().collect();
        assert_eq!(lines.len(), 4, "{err}");
        assert!(lines[0].starts_with("lus check "), "{err}");
        assert_eq!(lines[1], "lus dump tokens FILE");
        assert_eq!(lines[2], "lus dump ast FILE");
        assert_eq!(lines[3], "lus --version");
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
