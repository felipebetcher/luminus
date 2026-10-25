//! What the suites of `compiler/tests/` share: finding the `.lus` files,
//! parsing one of them, naming a path the same way on every machine, and
//! one test for each case.

// Each suite is its own test binary and uses a part of this module, so what
// one of them leaves out is not dead code: another binary calls it.
#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};

use libtest_mimic::Trial;
use lus_diag::source::SourceMap;
use lus_diag::text::render_text;
use lus_syntax::intern::Interner;
use lus_syntax::parser::parse;
use lus_syntax::print::print_ast;

/// Every `.lus` file under `dir`, at any depth, in the order of their paths.
pub fn lus_files(dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    collect(dir, &mut found);
    found.sort();
    found
}

/// The name a file is filed under: its name without the `.lus`.
pub fn stem(path: &Path) -> String {
    path.file_stem()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_else(|| panic!("{} has no name", path.display()))
}

/// The text of a file, or a panic that names it.
pub fn read_text(path: &Path) -> String {
    fs::read_to_string(path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()))
}

/// The path as the repository writes it, with `/` between the parts. A
/// snapshot holds this and never the path of the machine it ran on.
pub fn relative(path: &Path) -> String {
    let root = lus_testkit::repo_root();
    let short = path.strip_prefix(&root).unwrap_or(path);
    short.to_string_lossy().replace('\\', "/")
}

/// One parsed file: the tree as `print_ast` writes it, and its diagnostics in
/// text form, ready to go into the message of a failure.
pub struct Parsed {
    /// What `lus dump ast` would print.
    pub printed: String,
    /// One rendered diagnostic for each thing that went wrong.
    pub diagnostics: Vec<String>,
}

/// Parses one file the way the command does, on its own source map.
pub fn parse_file(path: &Path, text: &str) -> Parsed {
    let mut sources = SourceMap::new();
    let file = sources.add(relative(path), text.to_string());
    let mut interner = Interner::new();
    let (ast, diagnostics) = parse(file, text, &mut interner);
    Parsed {
        printed: print_ast(&ast, text, &interner),
        diagnostics: diagnostics
            .iter()
            .map(|diagnostic| render_text(diagnostic, &sources))
            .collect(),
    }
}

/// Walks one directory. A directory that cannot be read is a broken checkout,
/// so it stops the test with its name.
fn collect(dir: &Path, found: &mut Vec<PathBuf>) {
    let entries =
        fs::read_dir(dir).unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()));
    for entry in entries {
        let entry = entry.unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()));
        let path = entry.path();
        if path.is_dir() {
            collect(&path, found);
        } else if path.extension().is_some_and(|extension| extension == "lus") {
            found.push(path);
        }
    }
}

/// A test of its own, under its name.
pub fn plain(name: &str, check: fn()) -> Trial {
    Trial::test(name, move || {
        check();
        Ok(())
    })
}

/// One test for each case, named `<test>::<case>`, each the same check of
/// its own case.
pub fn each<C: Send + 'static>(test: &str, cases: Vec<(String, C)>, check: fn(C)) -> Vec<Trial> {
    cases
        .into_iter()
        .map(|(name, case)| {
            Trial::test(format!("{test}::{name}"), move || {
                check(case);
                Ok(())
            })
        })
        .collect()
}

/// Runs every part of one test, each under the name of what it checks. A part
/// that fails does not keep the ones after it from running, and the test then
/// fails with the name and the message of each part that failed.
pub fn parts(parts: &[(&str, &dyn Fn())]) {
    let mut failed = Vec::new();
    for (name, part) in parts {
        if let Err(panic) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(part)) {
            let message = match (panic.downcast_ref::<String>(), panic.downcast_ref::<&str>()) {
                (Some(message), _) => message.clone(),
                (None, Some(message)) => (*message).to_string(),
                (None, None) => "a panic with no message".to_string(),
            };
            failed.push(format!("{name} failed:\n{message}"));
        }
    }
    assert!(failed.is_empty(), "\n{}", failed.join("\n\n"));
}

/// Runs the tests of a suite and exits with their status.
pub fn run(trials: Vec<Trial>) -> ! {
    libtest_mimic::run(&libtest_mimic::Arguments::from_args(), trials).exit()
}
