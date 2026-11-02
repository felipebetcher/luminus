//! Bodies of definitions made by processes forked from the run
//! (`$LUS_JOBS`, `lus_elab::parallel`): what the command prints is what the
//! run in order prints, and each way a body comes in is taken.
//!
//! Only the `lus` executable forks: its allocator builds what a process
//! hands back in memory the run reads. So these tests run it.

use std::fs;
use std::path::{Path, PathBuf};

use lus_testkit::repo_root;

/// Runs `lus` with `args` in `dir`, with `jobs` processes, and gives the
/// status and what it printed on each stream.
fn lus(dir: &Path, jobs: usize, args: &[&str]) -> (Option<i32>, String, String) {
    lus_with_faults(dir, jobs, "", args)
}

/// The same, with the run forcing on itself the faults `faults` names
/// (`LUS_JOBS_FAULT`).
fn lus_with_faults(
    dir: &Path,
    jobs: usize,
    faults: &str,
    args: &[&str],
) -> (Option<i32>, String, String) {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_lus"))
        .args(args)
        .current_dir(dir)
        .env("LUS_JOBS", jobs.to_string())
        .env("LUS_JOBS_FAULT", faults)
        .output()
        .unwrap_or_else(|error| panic!("cannot run lus: {error}"));
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// What a run printed on standard error but the lines of `--timings`, whose
/// counts of work differ where processes did some of it.
fn diagnostics(err: &str) -> String {
    err.lines()
        .filter(|line| !line.starts_with("time ") && !line.starts_with("count "))
        .collect::<Vec<_>>()
        .join("\n")
}

/// One count `--timings` printed.
fn count(err: &str, name: &str) -> u64 {
    let prefix = format!("count {name}: ");
    err.lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .and_then(|count| count.parse().ok())
        .unwrap_or_else(|| panic!("no count of {name} in {err}"))
}

/// Checks `file` in order and with three processes, and gives what the
/// second printed on standard error, once both printed the same.
fn same_as_in_order(dir: &Path, file: &str) -> String {
    same_as_in_order_with_faults(dir, file, "")
}

/// The same, with the second run forcing on itself the faults `faults`
/// names.
fn same_as_in_order_with_faults(dir: &Path, file: &str, faults: &str) -> String {
    let std = repo_root().join("std");
    let root = format!("std={}", std.display());
    let args = ["check", "--timings", "--root", &root, file];
    let (status, out, err) = lus(dir, 0, &args);
    let (ahead_status, ahead_out, ahead_err) = lus_with_faults(dir, 3, faults, &args);
    assert_eq!(status, ahead_status, "{err}\n{ahead_err}");
    assert_eq!(out, ahead_out);
    assert_eq!(diagnostics(&err), diagnostics(&ahead_err));
    for name in [
        "bodies taken from processes",
        "bodies made again in a process",
        "bodies made by the run itself",
        "statements the spine read again",
        "waits for bodies",
        "runs made again in order",
    ] {
        assert_eq!(count(&err, name), 0, "{name} in order: {err}");
    }
    ahead_err
}

/// An empty directory of this test, under the directory Cargo gives the test
/// binary.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", dir.display()));
    dir
}

/// Lines of comment that make a definition long enough that the spine only
/// declares it and a process makes its body.
fn filler() -> String {
    (0..16)
        .map(|line| format!("    // Line {line} of a comment that makes this definition long.\n"))
        .collect()
}

/// Writes `text` as `name` in `dir`.
fn write(dir: &Path, name: &str, text: &str) {
    fs::write(dir.join(name), text).unwrap_or_else(|error| panic!("cannot write {name}: {error}"));
}

/// A file where `big` is unfolded in the body of each `user`: a user in the
/// batch of `big` reads the body that batch made, and one in a batch forked
/// while `big` was still to come read it stuck.
fn users_of_big() -> String {
    let fill = filler();
    let mut text = format!("big = function (n: Nat) -> Nat {{\n{fill}    add(n, 1)\n}};\n");
    for at in 0..24 {
        let next = at + 1;
        text.push_str(&format!(
            "\nuser{at} = function (n: Nat) -> Nat {{\n{fill}    same: Eq(big({at}), {next}) = .Refl;\n    n\n}};\n"
        ));
    }
    text
}

#[test]
fn bodies_made_in_processes_are_taken_or_made_again_as_their_reads_say() {
    // The run takes what a user in the batch of `big` made, and makes again
    // each other user once `big` is in.
    let dir = scratch("ahead_again");
    write(&dir, "again.lus", &users_of_big());
    let err = same_as_in_order(&dir, "again.lus");
    assert!(count(&err, "bodies taken from processes") > 0, "{err}");
    assert!(count(&err, "bodies made again in a process") > 0, "{err}");
}

/// Checks the users of `big` with the run forcing `faults` on itself, and
/// gives what it printed on standard error, once it printed what the run in
/// order prints.
#[cfg(debug_assertions)]
fn users_of_big_with_faults(name: &str, faults: &str) -> String {
    let dir = scratch(name);
    write(&dir, "faults.lus", &users_of_big());
    same_as_in_order_with_faults(&dir, "faults.lus", faults)
}

// The faults a run forces on itself are read only in a build with debug
// assertions, so the tests of each way a body comes in with no process
// that gives it run only there.

#[cfg(debug_assertions)]
#[test]
fn with_no_process_to_be_had_the_run_makes_every_body_itself() {
    let err = users_of_big_with_faults("ahead_no_fork", "fork");
    assert_eq!(count(&err, "bodies taken from processes"), 0, "{err}");
    assert_eq!(count(&err, "bodies made again in a process"), 0, "{err}");
    // The 25 definitions of the file, and the long ones of the library.
    assert!(count(&err, "bodies made by the run itself") >= 25, "{err}");
}

#[cfg(debug_assertions)]
#[test]
fn a_body_no_process_can_make_again_is_made_by_the_run() {
    let err = users_of_big_with_faults("ahead_no_again", "again");
    assert!(count(&err, "bodies taken from processes") > 0, "{err}");
    assert_eq!(count(&err, "bodies made again in a process"), 0, "{err}");
    assert!(count(&err, "bodies made by the run itself") > 0, "{err}");
}

#[cfg(debug_assertions)]
#[test]
fn a_process_that_ends_with_nothing_built_leaves_its_bodies_to_the_run() {
    let err = users_of_big_with_faults("ahead_lost", "lost");
    assert_eq!(count(&err, "bodies taken from processes"), 0, "{err}");
    assert!(count(&err, "bodies made by the run itself") >= 25, "{err}");
}

#[cfg(debug_assertions)]
#[test]
fn a_body_that_fails_as_it_is_written_in_leaves_nothing_and_is_made_by_the_run() {
    // Each body fails once its type is written into the run, past its
    // origins and its levels: what it wrote is taken back, and the run
    // makes it as the run in order does.
    let err = users_of_big_with_faults("ahead_import", "import");
    assert_eq!(count(&err, "bodies taken from processes"), 0, "{err}");
    assert!(count(&err, "bodies made by the run itself") > 0, "{err}");
}

#[test]
fn a_statement_that_reads_a_body_still_to_come_is_read_again() {
    // `small` is short, so the spine makes it whole, and its type unfolds
    // `big`, which a process is making: the spine waits for `big` and reads
    // `small` again.
    let dir = scratch("ahead_read_again");
    let fill = filler();
    let text = format!(
        "big = function (n: Nat) -> Nat {{\n{fill}    add(n, 1)\n}};\n\n\
         small = function (n: Nat) -> Eq(big(2), 3) {{ .Refl }};\n"
    );
    write(&dir, "read_again.lus", &text);
    let err = same_as_in_order(&dir, "read_again.lus");
    assert!(count(&err, "statements the spine read again") > 0, "{err}");
    assert!(count(&err, "waits for bodies") > 0, "{err}");
}

#[test]
fn a_declaration_read_as_its_body_does_not_have_it_read_makes_the_run_again() {
    // `acts` binds a local with an address, so its body makes it an action
    // (`lang.md` 1.3), which its type does not say. `caller` is short, and
    // the spine reads it while `acts` is only declared, as no action: when
    // the body of `acts` comes in, that reading is wrong, and the run is
    // made again in order. The call is written wrong too, so the error both
    // runs report is compared.
    let dir = scratch("ahead_in_order");
    let fill = filler();
    let text = format!(
        "acts = function (n: u64) -> u64 {{\n{fill}    cell: u64 = n;\n    home = cell.ref;\n    value = home.deref;\n    value\n}};\n\n\
         caller = function (n: u64) -> u64 {{ acts(n = n) }};\n"
    );
    write(&dir, "in_order.lus", &text);
    let err = same_as_in_order(&dir, "in_order.lus");
    assert_eq!(count(&err, "runs made again in order"), 1, "{err}");
}

#[test]
fn a_forward_declared_type_and_a_recursion_are_made_as_in_order() {
    // The type former `Later` stands for is made only once every body
    // before it is in. `down` calls itself, and its body is given over the
    // declaration the spine made of it, where its name is no forward
    // declaration.
    let dir = scratch("ahead_forward");
    let fill = filler();
    let text = format!(
        "Later: Type;\n\n\
         keep = function (x: Later) -> Later {{\n{fill}    x\n}};\n\n\
         Later = type {{ One, Two }};\n\n\
         down = function (n: Nat) -> Nat {{\n{fill}    match n {{\n        .Zero {{ 0 }}\n        .Succ(m) {{ down(m) }}\n    }}\n}};\n\n\
         flip = function (x: Later) -> Later {{\n{fill}    match x {{\n        .One {{ .Two }}\n        .Two {{ .One }}\n    }}\n}};\n"
    );
    write(&dir, "forward.lus", &text);
    let err = same_as_in_order(&dir, "forward.lus");
    assert!(count(&err, "bodies taken from processes") > 0, "{err}");
}

#[test]
fn the_library_and_the_examples_check_with_processes_as_in_order() {
    let root = repo_root();
    let args = [
        "check",
        "--root",
        "std=std",
        "--root",
        "examples=examples",
        "std",
        "examples",
    ];
    let (status, out, err) = lus(&root, 0, &args);
    let (ahead_status, ahead_out, ahead_err) = lus(&root, 3, &args);
    assert_eq!(status, Some(0), "{err}");
    assert_eq!(ahead_status, Some(0), "{ahead_err}");
    assert_eq!(out, ahead_out);
    assert_eq!(err, ahead_err);
}
