//! The differential test: programs that `lus_testkit::generate` writes from a
//! seed, each built with the facts of its proofs and without them
//! (`--no-attributes`), each run, and each interpreted from its runtime IR
//! with the facts checked as it runs. The generator knows what every value
//! is, and a program prints `done` alone when they are all right. So a wrong
//! fact shows as a build that differs from the others, and a wrong lowering
//! as a `case N` in all of them (`lang.md` 5).
//!
//! `LUS_SEEDS=FIRST..END` in the environment runs those seeds in the place of
//! the ones below. The program of a seed that fails stays in the folder the
//! message names.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use lus_backend::driver::{Clang, RunResult, run};
use lus_backend::layout::Target;
use lus_backend::rir::interp::{Steps, Strict, run_with};
use lus_backend::rir::parse::parse_program;
use lus_testkit::generate::{RIGHT, program};
use lus_testkit::repo_root;

/// The seeds every run of the test tries.
const SEEDS: std::ops::Range<u64> = 0..8;

/// The time a program gets before it is killed.
const LIMIT: Duration = Duration::from_secs(20);

/// The seeds of this run.
fn seeds() -> std::ops::Range<u64> {
    let Ok(asked) = std::env::var("LUS_SEEDS") else {
        return SEEDS;
    };
    let parsed = asked
        .split_once("..")
        .and_then(|(first, end)| Some((first.parse().ok()?, end.parse().ok()?)));
    match parsed {
        Some((first, end)) => first..end,
        None => panic!("LUS_SEEDS is `{asked}`, and is to be FIRST..END"),
    }
}

/// Runs the command on these arguments and gives the status, the standard
/// output and the standard error.
fn call(args: &[&str]) -> (u8, String, String) {
    let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run(&args, &mut out, &mut err);
    (
        status,
        String::from_utf8_lossy(&out).into_owned(),
        String::from_utf8_lossy(&err).into_owned(),
    )
}

/// The value of `--root` for the library.
fn std_arg() -> String {
    format!("std={}", repo_root().join("std").display())
}

/// What a program printed, then a line with its status.
fn transcript(stdout: &[u8], status: Option<i32>) -> String {
    let mut text = String::from_utf8_lossy(stdout).into_owned();
    match status {
        Some(status) => text.push_str(&format!("exit {status}\n")),
        None => text.push_str("killed by a signal\n"),
    }
    text
}

/// Builds the program at `file` with or without the facts and runs it.
fn built(dir: &Path, file: &str, attributes: bool) -> Result<String, String> {
    let variant = if attributes { "facts" } else { "no-facts" };
    let out = dir.join(variant).to_string_lossy().into_owned();
    let std = std_arg();
    let mut args = vec!["build", "--root", std.as_str(), "-o", out.as_str()];
    if !attributes {
        args.push("--no-attributes");
    }
    args.push(file);
    let (status, _, err) = call(&args);
    if status != 0 {
        return Err(format!(
            "the build ({variant}) failed, status {status}:\n{err}"
        ));
    }
    let ran: RunResult = run(Path::new(&out), LIMIT)
        .map_err(|error| format!("the program ({variant}) did not run: {error}"))?;
    Ok(transcript(&ran.stdout, ran.status))
}

/// Interprets the runtime IR of the program at `file`, with every fact a
/// proof gave checked where it is used.
fn interpreted(file: &str) -> Result<String, String> {
    let std = std_arg();
    let (status, rir, err) = call(&["dump", "rir", "--root", std.as_str(), file]);
    if status != 0 {
        return Err(format!("`lus dump rir` failed, status {status}:\n{err}"));
    }
    let program = parse_program(&rir).map_err(|errors| {
        let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
        format!("the runtime IR does not read:\n{}", lines.join("\n"))
    })?;
    let target = Target::host().ok_or("this machine is no target")?;
    let outcome = run_with(&program, target, Steps::DEFAULT, Strict::Yes)
        .map_err(|error| format!("the interpreter stopped: {error}"))?;
    Ok(transcript(&outcome.output, Some(outcome.exit)))
}

/// Writes, builds and runs the program of one seed three ways, and gives
/// what went wrong, if anything.
fn try_seed(root: &Path, seed: u64) -> Option<String> {
    let dir = root.join(format!("seed-{seed}"));
    let _ = fs::remove_dir_all(&dir);
    if let Err(error) = fs::create_dir_all(&dir) {
        return Some(format!(
            "seed {seed}: cannot make {}: {error}",
            dir.display()
        ));
    }
    let generated = program(seed);
    let file = dir.join("main.lus");
    if let Err(error) = fs::write(&file, &generated.text) {
        return Some(format!(
            "seed {seed}: cannot write {}: {error}",
            file.display()
        ));
    }
    let file = file.to_string_lossy().into_owned();
    let right = format!("{RIGHT}exit 0\n");
    let mut wrong = Vec::new();
    let ways = [
        ("built with the facts", built(&dir, &file, true)),
        ("built without the facts", built(&dir, &file, false)),
        ("interpreted", interpreted(&file)),
    ];
    for (way, said) in ways {
        match said {
            Ok(text) if text == right => {}
            Ok(text) => wrong.push(format!("{way}, it printed:\n{text}")),
            Err(error) => wrong.push(format!("{way}: {error}")),
        }
    }
    if wrong.is_empty() {
        let _ = fs::remove_dir_all(&dir);
        return None;
    }
    Some(format!("seed {seed}, {file}:\n{}", wrong.join("\n")))
}

/// The program of one seed runs alike built with and without facts and
/// interpreted.
fn runs_alike_built_with_and_without_facts_and_interpreted(seed: u64) {
    if let Err(error) = Clang::find() {
        panic!("{error}");
    }
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("differential");
    let failure = lus_testkit::with_big_stack(move || try_seed(&root, seed));
    if let Some(failure) = failure {
        panic!("{failure}");
    }
}

/// One test for each seed, named
/// `every_generated_program_runs_alike_built_with_and_without_facts_and_interpreted::<seed>`.
fn main() {
    let trials = seeds()
        .map(|seed| {
            libtest_mimic::Trial::test(
                format!(
                    "every_generated_program_runs_alike_built_with_and_without_facts_and_interpreted::{seed}"
                ),
                move || {
                    runs_alike_built_with_and_without_facts_and_interpreted(seed);
                    Ok(())
                },
            )
        })
        .collect();
    libtest_mimic::run(&libtest_mimic::Arguments::from_args(), trials).exit();
}
