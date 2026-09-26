//! The kernel over every program the checker accepts: the library, the
//! examples, the programs that are built and run, the holes that are decided,
//! and the steps of the elaboration ladder. `lus check` runs the kernel on
//! every definition with no error, so a refusal is a LUS7001 in its output.
//!
//! A refusal here is a bug in the compiler (`lang.md` section 8, LUS7001),
//! so the kernel is to refuse nothing of it.

use std::path::{Path, PathBuf};

use serde_json::Value;

/// One refusal of the kernel: the file it stands in, relative to the root of
/// the repository, and the definition it names.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Refused {
    file: String,
    definition: String,
}

/// Runs `lus check --format json` with the library and the examples as the
/// roots, as the programs that are built are checked, and gives the refusals
/// of the kernel it reports.
fn refusals(paths: &[PathBuf]) -> Vec<Refused> {
    let repo = lus_testkit::repo_root();
    let std = repo.join("std");
    let mut args = vec![
        "check".to_string(),
        "--root".to_string(),
        std.to_string_lossy().into_owned(),
        "--root".to_string(),
        repo.join("examples").to_string_lossy().into_owned(),
        "--format".to_string(),
        "json".to_string(),
    ];
    args.extend(paths.iter().map(|path| path.to_string_lossy().into_owned()));
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run(&args, &mut out, &mut err);
    let out = String::from_utf8_lossy(&out).into_owned();
    assert!(status <= 1, "{args:?}: status {status}\n{out}");
    let prefix = format!("{}/", repo.to_string_lossy());
    let mut found = Vec::new();
    for line in out.lines() {
        let Ok(diag) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        let code = diag.get("code").and_then(Value::as_str);
        if code != Some("LUS7001") {
            continue;
        }
        let file = diag.get("file").and_then(Value::as_str).unwrap_or("");
        let definition = diag
            .get("data")
            .and_then(|data| data.get("definition"))
            .and_then(Value::as_str)
            .unwrap_or("");
        found.push(Refused {
            file: file.strip_prefix(&prefix).unwrap_or(file).to_string(),
            definition: definition.to_string(),
        });
    }
    // Any other error means the file is not one the checker accepts, and so
    // not one the kernel is asked about.
    let others: Vec<&str> = out
        .lines()
        .filter(|line| line.contains("\"code\"") && !line.contains("LUS7001"))
        .collect();
    assert!(others.is_empty(), "{args:?}:\n{}", others.join("\n"));
    found
}

/// The files of `dir` whose name is `name`, one level down, in order.
fn each(dir: &Path, name: &str) -> Vec<PathBuf> {
    let mut found: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()))
        .filter_map(Result::ok)
        .map(|entry| entry.path().join(name))
        .filter(|path| path.is_file())
        .collect();
    found.sort();
    found
}

/// The `.lus` files of `dir`, in order.
fn sources(dir: &Path) -> Vec<PathBuf> {
    let mut found: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()))
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "lus"))
        .collect();
    found.sort();
    found
}

/// Every run of the corpus: the library with the examples, then each program
/// on its own.
fn corpus() -> Vec<Vec<PathBuf>> {
    let repo = lus_testkit::repo_root();
    let tests = repo.join("compiler").join("tests");
    let mut runs = vec![vec![repo.join("std"), repo.join("examples")]];
    runs.extend(
        each(&tests.join("build"), "main.lus")
            .into_iter()
            .map(|path| vec![path]),
    );
    runs.extend(
        each(&tests.join("holes").join("ok"), "main.lus")
            .into_iter()
            .map(|path| vec![path]),
    );
    runs.extend(
        sources(&tests.join("elab").join("ladder"))
            .into_iter()
            .map(|path| vec![path]),
    );
    runs
}

#[test]
#[ignore = "waits for the corpus"]
fn the_kernel_refuses_nothing_the_checker_accepts() {
    let runs = corpus();
    assert!(runs.len() > 60, "the corpus is {} runs", runs.len());
    let mut all: Vec<Refused> =
        lus_testkit::with_big_stack(|| runs.iter().flat_map(|paths| refusals(paths)).collect());
    all.sort();
    all.dedup();
    assert!(all.is_empty(), "the kernel refuses {all:?}");
}

/// The milliseconds of one lap of `--timings`.
fn lap(err: &str, phase: &str) -> f64 {
    let prefix = format!("time {phase}: ");
    let line = err
        .lines()
        .find(|line| line.starts_with(&prefix))
        .unwrap_or_else(|| panic!("no lap `{phase}` in:\n{err}"));
    line.trim_start_matches(&prefix)
        .trim_end_matches(" ms")
        .parse()
        .unwrap_or_else(|error| panic!("{line}: {error}"))
}

#[test]
#[ignore = "waits for the corpus"]
fn the_kernel_has_a_lap_of_its_own_and_the_library_checks_within_its_budget() {
    let repo = lus_testkit::repo_root();
    let std = repo.join("std").to_string_lossy().into_owned();
    let examples = repo.join("examples").to_string_lossy().into_owned();
    let args: Vec<String> = ["check", "--root", &std, &std, &examples, "--timings"]
        .iter()
        .map(|arg| (*arg).to_string())
        .collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let _ = lus_cli::run(&args, &mut out, &mut err);
    let err = String::from_utf8_lossy(&err).into_owned();
    let kernel = lap(&err, "kernel");
    let total = lap(&err, "total");
    println!("kernel {kernel:.1} ms, total {total:.1} ms");
    // The budget holds for an optimized build; a build for debugging only
    // shows the lap.
    if !cfg!(debug_assertions) {
        assert!(kernel < 300.0, "{err}");
        assert!(total < 1000.0, "{err}");
    }
}
