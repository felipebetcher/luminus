//! What the suites of `compiler/tests/` share: finding the `.lus` files,
//! parsing one of them, naming a path the same way on every machine, and
//! one test for each case.

// Each suite is its own test binary and uses a part of this module, so what
// one of them leaves out is not dead code: another binary calls it.
#![allow(dead_code)]

pub mod failing;

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use libtest_mimic::Trial;
use lus_diag::source::SourceMap;
use lus_diag::text::render_text;
use lus_syntax::intern::Interner;
use lus_syntax::parser::parse;
use lus_syntax::print::print_ast;
use lus_testkit::{expectations, repo_root};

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

/// One error as a harness compares it: the file as the repository writes it,
/// the 1-based line of its `span.start`, and its code.
pub type Found = (String, u32, String);

/// The folders of a directory of cases, in the order of their names.
pub fn cases(dir: &Path) -> Vec<PathBuf> {
    let entries =
        fs::read_dir(dir).unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()));
    let mut found: Vec<PathBuf> = entries
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| path.is_dir())
        .collect();
    found.sort();
    assert!(!found.is_empty(), "no case under {}", dir.display());
    found
}

/// The name a case is reported by: the last part of its path.
pub fn leaf(case: &Path) -> String {
    case.file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_else(|| case.to_string_lossy().into_owned())
}

/// Runs one command over one case, with the arguments in front of the roots
/// and the roots of the case's `roots` file, the case itself and the real
/// `std/`, and gives the exit status, standard output and standard error,
/// all written the way the repository writes its paths.
///
/// The environment is passed and never read: a case that leaves a proof hole
/// open reports it as an error here, whatever `LUS_OPEN_HOLES` says on the
/// machine the tests run on.
pub fn on_case(case: &Path, command: &str, before: &[&str]) -> (u8, String, String) {
    let mut args = vec![command.to_string()];
    args.extend(before.iter().map(|arg| (*arg).to_string()));
    for (name, dir) in lus_testkit::programs::roots(case) {
        args.push("--root".to_string());
        args.push(format!("{name}={}", dir.to_string_lossy()));
    }
    args.push(case.join("main.lus").to_string_lossy().into_owned());
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run_with(&args, lus_cli::Settings::default(), &mut out, &mut err);
    (
        status,
        from_the_repository(&String::from_utf8_lossy(&out)),
        from_the_repository(&String::from_utf8_lossy(&err)),
    )
}

/// The text with every path of this machine written from the repository root,
/// so that what a snapshot holds is what a run from there prints.
pub fn from_the_repository(text: &str) -> String {
    let root = repo_root().to_string_lossy().into_owned();
    text.replace(&format!("{root}/"), "")
}

/// What the `//~` markers of every `.lus` file of a case expect. A marker that
/// could not be read is a typo, so the count of `//~` has to be the number of
/// expectations.
pub fn markers_of(case: &Path) -> Result<Vec<Found>, String> {
    let mut found = Vec::new();
    for path in lus_files(case) {
        let text = read_text(&path);
        let expected = expectations(&text);
        let markers = text.matches("//~").count();
        if markers != expected.len() {
            return Err(format!(
                "  {} has {markers} markers and {} of them could be read",
                relative(&path),
                expected.len()
            ));
        }
        for (line, code) in expected {
            found.push((relative(&path), line, code));
        }
    }
    found.sort();
    Ok(found)
}

/// The file, the line and the code of each error of a run in JSON form,
/// sorted. Each line of standard output is one object.
pub fn errors_of_json(out: &str) -> Result<Vec<Found>, String> {
    let mut found = Vec::new();
    for line in out.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let value: serde_json::Value = serde_json::from_str(line).map_err(|error| {
            format!("this line of standard output is no JSON object: {error}\n{line}")
        })?;
        // What was not checked is an object of its own, after the errors, and
        // carries no code.
        if value.get("not_checked").is_some() {
            continue;
        }
        let code = value.get("code").and_then(serde_json::Value::as_str);
        let file = value.get("file").and_then(serde_json::Value::as_str);
        let number = value
            .get("start")
            .and_then(|start| start.get("line"))
            .and_then(serde_json::Value::as_u64);
        let (Some(code), Some(file), Some(number)) = (code, file, number) else {
            return Err(format!("a JSON object without a code and a place: {line}"));
        };
        let code = match value.get("severity").and_then(serde_json::Value::as_str) {
            Some("warning") => lus_testkit::warning(code),
            _ => code.to_string(),
        };
        found.push((
            file.to_string(),
            u32::try_from(number).unwrap_or(u32::MAX),
            code,
        ));
    }
    found.sort();
    Ok(found)
}

/// Compares the set the markers expect with the set the run reported. They
/// have to be equal, so each side lists what the other does not have.
pub fn compare(expected: &[Found], found: &[Found]) -> Result<(), String> {
    let expected: BTreeSet<Found> = expected.iter().cloned().collect();
    let found: BTreeSet<Found> = found.iter().cloned().collect();
    if expected == found {
        return Ok(());
    }
    let mut message = String::new();
    for (file, line, code) in expected.difference(&found) {
        let _ = writeln!(
            message,
            "  {file}:{line}: {code} is expected and did not come"
        );
    }
    for (file, line, code) in found.difference(&expected) {
        let _ = writeln!(
            message,
            "  {file}:{line}: {code} came and no marker expects it"
        );
    }
    Err(message)
}

/// The snapshot of the text of a failing case, `NAME.expected` beside the
/// case `NAME`, a folder or a `NAME.lus`. A case keeps one only where its
/// text is what it tests (the doc of `lus_testkit` says which).
pub fn text_of(case: &Path) -> PathBuf {
    case.with_extension("expected")
}

/// Every snapshot of `dir`, a file `NAME.KIND` for a `KIND` of `kinds`, has
/// its case `NAME` beside it, a folder or a `NAME.lus`. A case renamed or
/// removed would leave its snapshot behind, which no run reads and no
/// blessed run writes again.
pub fn every_snapshot_has_its_case(dir: &Path, kinds: &[&str]) -> Result<(), String> {
    let entries =
        fs::read_dir(dir).unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()));
    let mut alone = Vec::new();
    for entry in entries {
        let path = entry
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()))
            .path();
        let Some(kind) = path.extension().and_then(|kind| kind.to_str()) else {
            continue;
        };
        if !kinds.contains(&kind) || path.is_dir() {
            continue;
        }
        let case = path.with_extension("");
        if !case.is_dir() && !case.with_extension("lus").is_file() {
            alone.push(relative(&path));
        }
    }
    alone.sort();
    if alone.is_empty() {
        return Ok(());
    }
    Err(format!(
        "these snapshots have no case beside them; remove each, or rename it with its case:\n  {}",
        alone.join("\n  ")
    ))
}

/// One case as [`every_code_keeps_its_text`] reads it: its name, the codes
/// its marks expect, and whether it keeps its text.
pub type CaseText = (String, Vec<String>, bool);

/// Every code the marks of the cases expect has a case that keeps its text,
/// so that what the error of each code shows (`lang.md` section 8) is read
/// once; a warning and an error of one code are one code.
pub fn every_code_keeps_its_text(cases: &[CaseText]) -> Result<(), String> {
    let codes: BTreeSet<&str> = cases
        .iter()
        .flat_map(|(_, codes, _)| codes)
        .map(|code| lus_testkit::code_of(code))
        .collect();
    let mut message = String::new();
    for code in codes {
        let of_code: Vec<&CaseText> = cases
            .iter()
            .filter(|(_, codes, _)| codes.iter().any(|one| lus_testkit::code_of(one) == code))
            .collect();
        if of_code.iter().any(|(_, _, kept)| *kept) {
            continue;
        }
        let names: Vec<&str> = of_code.iter().map(|(name, _, _)| name.as_str()).collect();
        let _ = writeln!(
            message,
            "  no case of {code} keeps its text: write an empty NAME.expected beside one of \
             {} and run it with LUS_BLESS=1",
            names.join(", ")
        );
    }
    if message.is_empty() {
        Ok(())
    } else {
        Err(message)
    }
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
