//! What `lus check` reports once it checks the types, and what
//! `lus dump core` writes.
//!
//! The run goes through `lus_cli::run`, so these are the bytes a user sees:
//! the errors of phase 1 and phase 2 in the one order of `lang.md` section 8,
//! the `not checked` lines, the count and the exit status.

use std::fs;
use std::path::{Path, PathBuf};

use lus_testkit::snapshot;

/// Runs the command and gives the status, standard output and standard error.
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

/// The roots of a directory of this test: the directory itself is `case`, and
/// its folder `std` is `std`, which holds the prelude and `fixed_integers`
/// (`lang.md` 2.9). The deepest root names a file, so the files of `std` are
/// `std.prelude` and `std.fixed_integers`, and the others are under `case`.
fn roots(dir: &Path) -> Vec<String> {
    vec![
        "--root".to_string(),
        format!("case={}", dir.display()),
        "--root".to_string(),
        format!("std={}", dir.join("std").display()),
    ]
}

/// Runs `check` over the files of a directory, with its two roots, and writes
/// the paths of this machine back the way the test names them, so that a
/// snapshot holds no absolute path.
fn check(dir: &Path, before: &[&str]) -> (u8, String, String) {
    let path = dir.to_string_lossy().into_owned();
    let mut args = vec!["check".to_string()];
    args.extend(before.iter().map(|arg| (*arg).to_string()));
    args.extend(roots(dir));
    args.push(path.clone());
    let borrowed: Vec<&str> = args.iter().map(String::as_str).collect();
    let (status, out, err) = call(&borrowed);
    let short = |text: String| text.replace(&format!("{path}/"), "");
    (status, short(out), short(err))
}

/// Runs a dump of one file of a directory, with its two roots.
fn dump(what: &str, dir: &Path, file: &str) -> (u8, String, String) {
    let mut args = vec!["dump".to_string(), what.to_string()];
    args.extend(roots(dir));
    args.push(dir.join(file).to_string_lossy().into_owned());
    let borrowed: Vec<&str> = args.iter().map(String::as_str).collect();
    call(&borrowed)
}

/// An empty directory of this test, under the directory Cargo gives the test
/// binary. Each test uses its own name, so they do not meet.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", dir.display()));
    dir
}

/// Writes a file and the directories above it.
fn write(path: &Path, text: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .unwrap_or_else(|error| panic!("cannot make {}: {error}", parent.display()));
    }
    fs::write(path, text)
        .unwrap_or_else(|error| panic!("cannot write {}: {error}", path.display()));
}

/// Where the snapshots of the command live.
fn snapshot_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/snapshots/cli")
        .join(name)
}

#[test]
fn a_type_error_is_reported_in_text_form() {
    let dir = scratch("check_text");
    lus_testkit::copy_program!("a_type_error_is_reported_in_text_form", &dir);

    let (status, out, err) = check(&dir, &[]);
    assert_eq!(status, 1, "{err}");
    assert!(out.starts_with("error[LUS2001]"), "{out}");
    assert_eq!(err, "1 error\n", "{err}");
    snapshot(&snapshot_path("check_type_error.txt"), &out);
}

#[test]
fn a_type_error_is_reported_in_json_form() {
    let dir = scratch("check_json");
    lus_testkit::copy_program!("a_type_error_is_reported_in_json_form", &dir);

    let (status, out, err) = check(&dir, &["--format", "json"]);
    assert_eq!(status, 1, "{err}");
    // The JSON form prints no count: the objects are all there is.
    assert!(err.is_empty(), "{err}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 1, "{out}");
    let value: serde_json::Value =
        serde_json::from_str(lines[0]).unwrap_or_else(|error| panic!("{out}: {error}"));
    assert_eq!(value["code"].as_str(), Some("LUS2001"), "{out}");
    assert_eq!(value["file"].as_str(), Some("main.lus"), "{out}");
    snapshot(&snapshot_path("check_type_error.json"), &out);
}

#[test]
fn the_errors_of_the_two_phases_come_in_one_order() {
    let dir = scratch("check_order");
    lus_testkit::copy_program!("the_errors_of_the_two_phases_come_in_one_order", &dir);
    // `first` is a name of phase 1 (LUS1004, an unknown name) and `second` is
    // one of phase 2 (LUS2001). They stand in this order in the file, and the
    // run reports them in the order of their positions and not by phase.

    let (status, out, err) = check(&dir, &["--format", "json"]);
    assert_eq!(status, 1, "{err}");
    let codes: Vec<String> = out
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .map(|value| {
            format!(
                "{}:{}",
                value["start"]["line"].as_u64().unwrap_or_default(),
                value["code"].as_str().unwrap_or_default()
            )
        })
        .collect();
    assert_eq!(codes, vec!["1:LUS1004", "2:LUS2001", "3:LUS1004"], "{out}");
}

#[test]
fn a_definition_that_mentions_one_with_no_type_is_not_checked() {
    let dir = scratch("check_not_checked");
    lus_testkit::copy_program!(
        "a_definition_that_mentions_one_with_no_type_is_not_checked",
        &dir
    );
    // `broken` has no declared type and fails, so it leaves none behind and
    // `user` cannot be checked (`lang.md` section 8).

    let (status, out, err) = check(&dir, &[]);
    assert_eq!(status, 1, "{err}");
    assert!(out.contains("LUS1004"), "{out}");
    // The line goes to standard output, after the errors, and only the count
    // is left on standard error.
    assert!(
        out.ends_with("not checked: case.main.user (mentions broken)\n"),
        "{out}"
    );
    assert_eq!(err, "1 error\n", "{err}");

    // The JSON form puts the same on standard output, after the errors.
    let (status, out, err) = check(&dir, &["--format", "json"]);
    assert_eq!(status, 1, "{err}");
    assert!(err.is_empty(), "{err}");
    let last = out.lines().next_back().unwrap_or_default();
    let value: serde_json::Value =
        serde_json::from_str(last).unwrap_or_else(|error| panic!("{last}: {error}"));
    assert_eq!(
        value["not_checked"].as_str(),
        Some("case.main.user"),
        "{out}"
    );
    assert_eq!(value["because"].as_str(), Some("broken"), "{out}");
}

#[test]
fn a_module_and_a_definition_that_are_not_checked_come_in_module_order() {
    let dir = scratch("check_both_kinds");
    lus_testkit::copy_program!(
        "a_module_and_a_definition_that_are_not_checked_come_in_module_order",
        &dir
    );
    // `broken` has a syntax error, `middle` reaches it, and `main` has a
    // definition of its own that leaves no type behind. The order of the
    // modules is `broken`, `main`, `middle`: a module comes after the ones it
    // reaches, and the rest is the order of the paths.

    let (_, out, err) = check(&dir, &[]);
    let lines: Vec<&str> = out
        .lines()
        .filter(|line| line.starts_with("not checked:"))
        .collect();
    assert_eq!(
        lines,
        vec![
            "not checked: case.main.user (mentions gone)",
            "not checked: case.middle (imports case.broken)",
        ],
        "{out}"
    );
    assert_eq!(err, "2 errors\n", "{err}");
}

#[test]
fn a_run_that_checks_prints_nothing_and_exits_with_zero() {
    let dir = scratch("check_clean");
    lus_testkit::copy_program!("a_run_that_checks_prints_nothing_and_exits_with_zero", &dir);
    // `Bit` is a `free type`, so `b` has class `free` and the `match` looks at a
    // value that is there at runtime (`lang.md` 1.2 and 2.6).

    for format in [&[][..], &["--format", "json"][..]] {
        let (status, out, err) = check(&dir, format);
        assert_eq!(status, 0, "{err}");
        assert!(out.is_empty(), "{out}");
        assert!(err.is_empty(), "{err}");
    }
}

#[test]
fn a_loop_state_that_a_match_reads_is_raised() {
    let dir = scratch("check_loop_state_read");
    lus_testkit::copy_program!("a_loop_state_that_a_match_reads_is_raised", &dir);
    // A state has the class of its type (`lang.md` 1.2 and 2.14). `b` starts
    // from the parameter `b`, a `Bit`, so it is `free`, and the `match` on it
    // reads a value that is there.

    let (status, out, err) = check(&dir, &[]);
    assert_eq!(status, 0, "{err}");
    assert!(out.is_empty(), "{out}");
    assert!(err.is_empty(), "{err}");
}

#[test]
fn a_loop_state_read_only_on_the_way_out_is_many() {
    let dir = scratch("check_loop_state_read_on_exit");
    lus_testkit::copy_program!("a_loop_state_read_only_on_the_way_out_is_many", &dir);
    // `kept` is read once when the loop leaves and not at all when it goes
    // around. No mark is inferred from the uses: a state has the class of its
    // type, and `Bit` is `free`, so any count is allowed (`lang.md` 1.2). The
    // binding `unused` is never used, and it is a `Bit` too, so it is `free`.

    let (status, out, err) = check(&dir, &[]);
    assert_eq!(status, 0, "{err}");
    assert!(out.is_empty(), "{out}");
    assert!(err.is_empty(), "{err}");

    let (status, out, err) = dump("core", &dir, "main.lus");
    assert_eq!(status, 0, "{err}");
    // The binding the state starts from, and the state itself, which the
    // dump names apart from it.
    assert!(out.contains("kept: free Bit = c"), "{out}");
    assert!(out.contains("kept'1: free Bit)"), "{out}");
    assert!(out.contains("unused: free Bit = "), "{out}");
}

#[test]
fn an_owned_loop_state_dropped_on_a_path_stays_one_and_names_the_path() {
    let dir = scratch("check_loop_state_owned_dropped");
    lus_testkit::copy_program!(
        "an_owned_loop_state_dropped_on_a_path_stays_one_and_names_the_path",
        &dir
    );
    // `b` is `linear` outside and its state says `linear`, so its first value is
    // consumed once, and the path that drops it is the error (`lang.md` 1.2
    // and 2.14).

    let (status, out, err) = check(&dir, &[]);
    assert_eq!(status, 1, "{out}{err}");
    let all = format!("{out}{err}");
    assert!(all.contains("error[LUS4001]"), "{all}");
    assert!(all.contains("= path: b\n"), "{all}");
    assert!(all.contains("= mark: linear\n"), "{all}");
    assert!(all.contains("main.lus:5:19"), "{all}");
    assert!(all.contains("1 error"), "{all}");
}

#[test]
fn the_same_run_twice_gives_the_same_bytes() {
    let dir = scratch("check_twice");
    lus_testkit::copy_program!("the_same_run_twice_gives_the_same_bytes", &dir);

    for format in [&[][..], &["--format", "json"][..]] {
        assert_eq!(check(&dir, format), check(&dir, format));
    }
    let file = dir.join("main.lus").to_string_lossy().into_owned();
    let root = dir.to_string_lossy().into_owned();
    let dump = ["dump", "core", "--root", &root, &file];
    assert_eq!(call(&dump), call(&dump));
}

#[test]
fn dump_core_writes_every_definition_of_the_file() {
    let dir = scratch("dump_core");
    lus_testkit::copy_program!("dump_core_writes_every_definition_of_the_file", &dir);

    let (status, out, err) = dump("core", &dir, "main.lus");
    assert_eq!(status, 0, "{err}");
    assert!(err.is_empty(), "{err}");
    snapshot(&snapshot_path("dump_core.txt"), &out);
    // The one that has no body writes its type alone, with the word that
    // declares it. `flip` is a `ghost function`, erased whatever its result
    // (`lang.md` 1.2).
    assert!(out.contains("flip erased : "), "{out}");
    assert!(out.contains("external outside : "), "{out}");
    assert!(!out.contains("outside ="), "{out}");
}

#[test]
fn dump_core_reports_the_errors_on_standard_error() {
    let dir = scratch("dump_core_error");
    lus_testkit::copy_program!("dump_core_reports_the_errors_on_standard_error", &dir);

    let (status, out, err) = dump("core", &dir, "main.lus");
    assert_eq!(status, 1);
    // A definition that failed keeps its declared type and has no body.
    assert!(out.contains("wrong : Unit\n"), "{out}");
    assert!(!out.contains("wrong ="), "{out}");
    assert!(err.contains("error[LUS2001]"), "{err}");
    // The count is for `check` only; a dump does not print it.
    assert!(!err.contains("1 error\n"), "{err}");
}

#[test]
fn dump_core_on_a_file_that_is_not_there_gives_one_line_and_status_two() {
    let dir = scratch("dump_core_missing");
    let missing = dir.join("no_such_file.lus").to_string_lossy().into_owned();

    let (status, out, err) = call(&["dump", "core", &missing]);
    assert_eq!(status, 2);
    assert!(out.is_empty(), "{out}");
    assert!(err.starts_with(&format!("lus: {missing}: ")), "{err}");
}

#[test]
fn a_definition_nested_twenty_thousand_deep_gives_an_error_and_no_crash() {
    let dir = scratch("check_deep");
    lus_testkit::copy_program!(
        "a_definition_nested_twenty_thousand_deep_gives_an_error_and_no_crash",
        &dir
    );
    // The stack of the run is 1 GiB, so the depth counters of the core and
    // the parser are what stops this, not the machine. Whether the parser's
    // limit of 256 (LUS0007) or the core's of 10,000 (LUS9002) speaks first
    // is the parser's to decide; what matters is that one of them does. A
    // block groups (`lang.md` 2.1), so the nesting is of blocks.
    let mut text = String::from("deep: Unit = ");
    let depth = 20_000;
    for _ in 0..depth {
        text.push_str("{ ");
    }
    text.push_str(".unit");
    for _ in 0..depth {
        text.push_str(" }");
    }
    text.push_str(";\n");
    write(&dir.join("main.lus"), &text);

    let (status, out, err) = check(&dir, &[]);
    assert_eq!(status, 1, "{err}");
    assert!(
        out.contains("LUS0007") || out.contains("LUS9002"),
        "expected the depth of the parser or of the core, found:\n{out}"
    );
    assert!(
        err.ends_with("error\n") || err.ends_with("errors\n"),
        "{err}"
    );
}

/// The value of `--root` for the real library.
fn library_root() -> String {
    format!("std={}", lus_testkit::repo_root().join("std").display())
}

#[test]
fn a_run_of_the_real_prelude_and_machine_reports_no_error() {
    // `lus check --root std=std std/prelude.lus std/fixed_integers.lus`
    // reports nothing: the standard library the checker ships with is itself
    // well-typed, every recursion goes down, and every lemma comes out erased
    // (`lang.md` 1.2).
    let root = lus_testkit::repo_root();
    let library = library_root();
    let prelude = root.join("std/prelude.lus").to_string_lossy().into_owned();
    let machine = root
        .join("std/fixed_integers.lus")
        .to_string_lossy()
        .into_owned();
    let (status, out, err) = call(&["check", "--root", &library, &prelude, &machine]);
    assert!(!out.lines().any(|line| line.starts_with("error[")), "{out}");
    assert_eq!(status, 0, "{err}");
    assert_eq!(err, "", "{err}");
}

#[test]
fn dump_core_of_the_prelude_is_the_last_step_of_the_ladder() {
    // The last step of the ladder is the whole prelude, so the command and
    // the suite of `lus_elab` print the same bytes for it.
    let root = lus_testkit::repo_root();
    let library = library_root();
    let prelude = root.join("std/prelude.lus").to_string_lossy().into_owned();
    let (status, out, err) = call(&["dump", "core", "--root", &library, &prelude]);
    assert_eq!(status, 0, "{err}");
    assert!(err.is_empty(), "{err}");
    let ladder = root.join("compiler/tests/elab/ladder/step8_list.core");
    let kept = fs::read_to_string(&ladder)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", ladder.display()));
    assert_eq!(out, kept);
}

// ---- holes that stay open ---------------------------------------------------

/// Writes the library of `with_le/` under `std/`, and a file: a prelude
/// that states `NaturalLessOrEqual`, so that a hole of it is one the checker
/// owes (`lang.md` section 3), and an empty `fixed_integers`. `NaturalLessOrEqual`
/// has to be in the module `std.prelude` and nowhere else for the checker to
/// know it by name (`lang.md` 2.11). `Natural` is a type of class `free`, so
/// a `Natural` runs and a function over it is a runtime callee.
fn with_le(name: &str, main: &str) -> PathBuf {
    let dir = scratch(name);
    lus_testkit::copy_program!("with_le/lib", &dir.join("std"));
    write(&dir.join("main.lus"), main);
    dir
}

/// A directory with that prelude and the file with one hole.
fn with_a_hole(name: &str) -> PathBuf {
    with_le(name, &lus_testkit::program!("with_le/one_hole"))
}

/// Runs `check` over a directory with the environment given, and writes the
/// paths of this machine back the way the test names them. The environment
/// is passed and never set: one process runs every test of this binary.
fn check_with(dir: &Path, settings: lus_cli::Settings) -> (u8, String, String) {
    let path = dir.to_string_lossy().into_owned();
    let mut args = vec!["check".to_string()];
    args.extend(roots(dir));
    args.push(path.clone());
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run_with(&args, settings, &mut out, &mut err);
    let short = |text: Vec<u8>| String::from_utf8_lossy(&text).replace(&format!("{path}/"), "");
    (status, short(out), short(err))
}

#[test]
fn a_hole_the_checker_decides_is_no_error() {
    let dir = with_a_hole("decided_hole");
    let (status, out, err) = check_with(&dir, lus_cli::Settings::default());
    assert_eq!(status, 0, "{out}{err}");
    assert!(out.is_empty(), "{out}");
    assert!(err.is_empty(), "{err}");
}

#[test]
fn a_hole_the_checker_cannot_decide_is_an_error_with_a_counterexample() {
    // Nothing in scope ties `a` to `b`, so the goal has an assignment that
    // breaks it and the error shows it (`lang.md` 3.1).
    let dir = with_le(
        "undecided_hole",
        &lus_testkit::program!("with_le/no_hypothesis"),
    );
    let (status, out, err) = check_with(&dir, lus_cli::Settings::default());
    assert_eq!(status, 1, "{out}{err}");
    assert!(out.contains("error[LUS3001]"), "{out}");
    assert!(out.contains("goal: a <= b"), "{out}");
    assert!(out.contains("counterexample: "), "{out}");
    assert!(out.contains("a = 1"), "{out}");
    assert!(out.contains("b = 0"), "{out}");
    assert_eq!(err, "1 error\n");
}

#[test]
fn dump_holes_says_that_a_decided_hole_is_decided() {
    let dir = with_a_hole("decided_hole_dump");
    let (status, out, err) = dump("holes", &dir, "main.lus");
    assert_eq!(status, 0, "{err}");
    assert!(out.contains("  goal a <= b"), "{out}");
    assert!(out.contains("  hypothesis known: a <= b"), "{out}");
    assert!(out.contains("  decided\n"), "{out}");
}

#[test]
fn dump_holes_writes_every_hole_of_the_file() {
    let dir = with_a_hole("dump_holes");
    let root = dir.to_string_lossy().into_owned();

    let (status, out, err) = dump("holes", &dir, "main.lus");
    assert_eq!(status, 0, "{err}");
    assert!(err.is_empty(), "{err}");
    let out = out.replace(&format!("{root}/"), "");
    snapshot(&snapshot_path("dump_holes.txt"), &out);
}

#[test]
fn dump_holes_of_a_file_with_no_hole_writes_nothing() {
    let dir = with_le(
        "dump_holes_none",
        &lus_testkit::program!("with_le/dump_holes_of_a_file_with_no_hole_writes_nothing"),
    );

    let (status, out, err) = dump("holes", &dir, "main.lus");
    assert_eq!(status, 0, "{err}");
    assert!(out.is_empty(), "{out}");
}
#[test]
fn dump_holes_gives_the_same_bytes_twice() {
    let dir = with_a_hole("dump_holes_twice");
    let file = dir.join("main.lus").to_string_lossy().into_owned();
    let root = dir.to_string_lossy().into_owned();
    let args = ["dump", "holes", "--root", &root, &file];
    assert_eq!(call(&args), call(&args));
}

#[test]
fn the_real_prelude_and_machine_leave_no_hole_open() {
    // The library has holes, and the checker decides every one of them
    // (`lang.md` 3.1): the last line of each hole `dump holes` writes is
    // `decided`, where an open one has its error.
    let root = lus_testkit::repo_root();
    let library = library_root();
    for name in ["std/prelude.lus", "std/fixed_integers.lus"] {
        let file = root.join(name).to_string_lossy().into_owned();
        let (status, out, err) = call(&["dump", "holes", "--root", &library, &file]);
        assert_eq!(status, 0, "{name}: {err}");
        let mut holes = Vec::new();
        for line in out.lines() {
            if line.starts_with("hole ") {
                holes.push(vec![line]);
            } else if let Some(hole) = holes.last_mut() {
                hole.push(line);
            } else {
                panic!("{name}: a line before the first hole: {out}");
            }
        }
        for hole in &holes {
            assert!(
                hole.last() == Some(&"  decided"),
                "{name} has an open hole: {}",
                hole.join("\n")
            );
        }
    }
}

// ---- a branch that never returns --------------------------------------------

/// Checks one file against the real library, and gives the status, what
/// `lus check` wrote and what `lus dump core` wrote of it.
fn check_on_the_library(name: &str, text: &str) -> (u8, String, String) {
    let dir = scratch(name);
    let file = dir.join("main.lus");
    write(&file, text);
    let library = library_root();
    let file = file.to_string_lossy().into_owned();
    let (status, out, err) = call(&["check", "--root", &library, &file]);
    let (_, dump, _) = call(&["dump", "core", "--root", &library, &file]);
    (status, format!("{out}{err}"), dump)
}

#[test]
fn a_value_read_once_on_each_path_is_one() {
    // Once on the path that returns and once on the one that gives the
    // `Exited` of `exit`: exactly one use on every path is `linear` (`lang.md`
    // 1.2).
    let text = &lus_testkit::program!("a_value_read_once_on_each_path_is_one");
    let (status, out, dump) = check_on_the_library("never_returns_read_on_both", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(dump.contains("flag: linear Flag = make(n)"), "{dump}");
}

#[test]
fn a_value_the_branch_that_never_returns_leaves_unused_stays_one() {
    // The `.No` path gives the `Exited` of `exit` and does not read `flag`:
    // that is the one thing such a branch is excused (`lang.md` 2.6), so the
    // join is the `.Yes` path alone, and `flag` is `linear`. This is the shape of
    // `.Some(value = cell) = found else { .None { .Error(reason = exit(status = 1)) } };`.
    let text =
        &lus_testkit::program!("a_value_the_branch_that_never_returns_leaves_unused_stays_one");
    let (status, out, dump) = check_on_the_library("never_returns_leaves_unused", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(dump.contains("flag: linear Flag = make(n)"), "{dump}");
}

// ---- the fields a pattern binds ------------------------------------------------

#[test]
fn a_payload_read_in_a_copyable_position_makes_its_binding_many() {
    // `x` is a binding, so the field `.Some(value = v)` binds is a path of it
    // (`lang.md` 2.6). `==` reads `v` in a `free` position, which is more than
    // once, and `x` is an `Option(u64)`, of class `free`, so that is allowed.
    // `x` holds the input, so the `match` computes something at runtime
    // (`lang.md` 2.15).
    let text =
        &lus_testkit::program!("a_payload_read_in_a_copyable_position_makes_its_binding_many");
    let (status, out, dump) = check_on_the_library("pattern_payload_compared", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(
        dump.contains("x: free Option(u64) = Some(u64, n)"),
        "{dump}"
    );
}

#[test]
fn a_payload_that_a_pattern_drops_makes_its_binding_many() {
    // `.Some` leaves the payload out, which is a field left unused: it stays
    // in `x`, and `x` is `free`, so it may be dropped (`lang.md` 2.6).
    let text = &lus_testkit::program!("a_payload_that_a_pattern_drops_makes_its_binding_many");
    let (status, out, dump) = check_on_the_library("pattern_payload_dropped", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(
        dump.contains("x: free Option(u64) = Some(u64, n)"),
        "{dump}"
    );
}

#[test]
fn a_field_used_once_in_every_branch_leaves_its_binding_one() {
    // The payload is consumed once in `.Some`, and `.None` has no field: taking
    // the value apart is its one use there. So the binding is `linear`
    // (`lang.md` 2.6).
    let text = &lus_testkit::program!("a_field_used_once_in_every_branch_leaves_its_binding_one");
    let (status, out, dump) = check_on_the_library("pattern_field_once", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(
        dump.contains("held: linear Option(Flag) = pick(n)"),
        "{dump}"
    );
}

#[test]
fn a_copyable_payload_of_an_owned_parameter_may_be_read_twice() {
    // A parameter of type `linear Option(u64)` is taken apart at `linear`, and its
    // field of type `u64` comes into scope at `linear x *`, which is `free`: a `free`
    // field of an owned value is copyable (`lang.md` 2.4 and 2.6). So `==`
    // may read it in a `free` position.
    let text = &lus_testkit::program!("a_copyable_payload_of_an_owned_parameter_may_be_read_twice");
    let (status, out, _) = check_on_the_library("pattern_parameter_payload", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

#[test]
fn a_tuple_field_of_class_one_read_twice_is_refused_at_the_second_read() {
    // `(a, b) = pair(n)` takes apart a value of class `linear`, and no mark is
    // inferred from the uses (`lang.md` 1.2): `a` has the class its field
    // writes, `linear`. `a == a` reads it twice, and the error stands on the
    // second read (`lang.md` 1.1). `b` is used once on each path, and `once`
    // uses each field once, so they are no error.
    let text = &lus_testkit::program!(
        "a_tuple_field_of_class_one_read_twice_is_refused_at_the_second_read"
    );
    let (status, out, _) = check_on_the_library("pattern_tuple_field_twice", text);
    assert_eq!(status, 1, "{out}");
    assert!(out.contains("error[LUS4001]"), "{out}");
    assert!(
        out.contains("`a` is used more than once, and its binder says `linear`"),
        "{out}"
    );
    assert!(out.contains("main.lus:9:16"), "{out}");
    assert!(out.ends_with("1 error\n"), "{out}");
}

#[test]
fn a_nested_field_of_class_one_read_twice_is_refused_at_the_second_read() {
    // `.Some(value = (index = index))` is a `match` on the payload inside the
    // branch of `.Some` (`lang.md` 2.6). No mark is inferred from the uses
    // (`lang.md` 1.2): `index` has the class its field writes, `linear`, so
    // `index == index` reads it twice and the error stands on the second
    // read (`lang.md` 1.1). In `once` it is read once, which is no error.
    let text = &lus_testkit::program!(
        "a_nested_field_of_class_one_read_twice_is_refused_at_the_second_read"
    );
    let (status, out, _) = check_on_the_library("pattern_nested", text);
    assert_eq!(status, 1, "{out}");
    assert!(out.contains("error[LUS4001]"), "{out}");
    assert!(
        out.contains("`index` is used more than once, and its binder says `linear`"),
        "{out}"
    );
    assert!(out.contains("main.lus:11:28"), "{out}");
    assert!(out.ends_with("1 error\n"), "{out}");
}

#[test]
fn a_binding_taken_apart_inside_a_loop_body_is_inferred_there() {
    // The binding and its `match` both stand in the body of the loop, so the
    // payload read twice makes it `free` on each turn (`lang.md` 2.6 and 2.14).
    let text = &lus_testkit::program!("a_binding_taken_apart_inside_a_loop_body_is_inferred_there");
    let (status, out, dump) = check_on_the_library("pattern_in_a_loop", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(
        dump.contains("x: free Option(u64) = Some(u64, i'1)"),
        "{dump}"
    );
}

// ---- a loop state not used once on every path --------------------------------

/// Two data states: `a` is read on the way out only, `b` on the way around
/// only, where it becomes the next `a`. Neither is used once on every path,
/// so both are `free` when their values fit `free` (`lang.md` 1.2), and they do:
/// `start`, `x` and `7` are data, and `b` is `free` itself.
#[test]
fn two_data_states_that_feed_each_other_are_both_many() {
    let text = &lus_testkit::program!("two_data_states_that_feed_each_other_are_both_many");
    let (status, out, dump) = check_on_the_library("loop_state_spread_ok", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(dump.contains("a'1: free u64, b'1: free u64"), "{dump}");
}

/// `w` starts from the owned `world` and is dropped on the way around, where
/// `puts(world, ..)` goes in its place. At `free` its values would need `world`
/// many times, so `w` stays `linear`, and its error says it is not used on the
/// way around. `world` is also used more than once, by the first value and
/// by the body that runs many times; `lus check` shows the first error of the
/// definition in source order (`lang.md` section 8), which is the one of `w`.
#[test]
fn an_owned_state_dropped_on_the_way_around_stays_one_and_names_that_path() {
    let text = &lus_testkit::program!(
        "an_owned_state_dropped_on_the_way_around_stays_one_and_names_that_path"
    );
    let (status, out, dump) = check_on_the_library("loop_state_dropped_around", text);
    assert_eq!(status, 1, "{out}");
    assert!(
        out.contains("`w` is used 0 times, and its binder says `linear`"),
        "{out}"
    );
    assert!(out.contains("= count: 0 times\n"), "{out}");
    assert!(out.ends_with("1 error\n"), "{out}");
    assert!(dump.contains("w: linear Flag"), "{dump}");
}

/// `b` starts from the owned parameter `x`, so it stays `linear`; `a` gets `b` on
/// the way around, a state at `linear`, so it stays `linear` too (`lang.md` 1.2). The
/// first error in source order is that of `b`, at the way out.
#[test]
fn a_state_fed_by_an_owned_parameter_keeps_both_states_at_one() {
    let text = &lus_testkit::program!("a_state_fed_by_an_owned_parameter_keeps_both_states_at_one");
    let (status, out, dump) = check_on_the_library("loop_state_spread", text);
    assert_eq!(status, 1, "{out}");
    assert!(
        out.contains("`b` is used 0 times, and its binder says `linear`"),
        "{out}"
    );
    assert!(out.ends_with("1 error\n"), "{out}");
    assert!(
        dump.contains("a'1: linear Flag, b'1: linear Flag"),
        "{dump}"
    );
}

/// `total` is read on the way out only, and its values are data, so it is
/// `free`; the binding that mentions it is never used, so it is `ghost`.
#[test]
fn a_data_state_read_on_the_way_out_only_is_many() {
    let text = &lus_testkit::program!("a_data_state_read_on_the_way_out_only_is_many");
    let (status, out, dump) = check_on_the_library("loop_state_total", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(dump.contains("total: free u64"), "{dump}");
}

/// A data loop inside a data loop: each has a state read on its way out only,
/// and the inner loop feeds the outer one. Both are decided at `free`.
#[test]
fn a_nested_data_loop_is_many_at_both_levels() {
    let text = &lus_testkit::program!("a_nested_data_loop_is_many_at_both_levels");
    let (status, out, dump) = check_on_the_library("loop_state_nested", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(dump.contains("kept: free u64"), "{dump}");
    assert!(dump.contains("seen: free u64"), "{dump}");
}

/// An owned `World` passed around and dropped on the way out: at `free` its
/// first value would need `world` many times, so it stays `linear`, and the error
/// stands at the way out, where it is not used.
#[test]
fn an_owned_state_dropped_on_the_way_out_stays_one_and_names_the_exit() {
    let text = &lus_testkit::program!(
        "an_owned_state_dropped_on_the_way_out_stays_one_and_names_the_exit"
    );
    let (status, out, dump) = check_on_the_library("loop_state_dropped_out", text);
    assert_eq!(status, 1, "{out}");
    assert!(
        out.contains("`w` is used 0 times, and its binder says `linear`"),
        "{out}"
    );
    assert!(out.contains("= count: 0 times\n"), "{out}");
    assert!(out.ends_with("1 error\n"), "{out}");
    assert!(dump.contains("w: linear Flag"), "{dump}");
}

/// The first value of `kept` is a binding whose own mark is not known yet.
/// At `free` the binding is needed many times, which its value, data, allows,
/// so the state is `free` and the program checks (`lang.md` 1.2).
#[test]
fn a_state_whose_first_value_is_a_binding_of_data_is_many() {
    let text = &lus_testkit::program!("a_state_whose_first_value_is_a_binding_of_data_is_many");
    let (status, out, dump) = check_on_the_library("loop_state_through_data", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(dump.contains("kept: free u64"), "{dump}");
}

// ---- a block that is the value of a pattern binding -----------------------------

/// A `match` that is the whole value of a binding runs before the pattern
/// takes its value apart, so a branch that never returns leaves nothing to
/// the rest of the block, as under a plain name (`lang.md` 2.6 and 2.7). The
/// scrutinee reads the input, so it is no closed computation (2.15). The
/// branch that never returns is a `match` with no branch on a call that
/// gives `Empty`, which has the type that is expected (`lang.md` 2.6).
#[test]
fn a_pattern_binds_a_match_whose_other_branch_never_returns() {
    let text = &lus_testkit::program!("a_pattern_binds_a_match_whose_other_branch_never_returns");
    let (status, out, _) = check_on_the_library("pattern_over_match", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

/// The same with an `else`: its branches run after the `match` gave its
/// value.
#[test]
fn a_pattern_with_exits_binds_a_match_whose_other_branch_never_returns() {
    let text = &lus_testkit::program!(
        "a_pattern_with_exits_binds_a_match_whose_other_branch_never_returns"
    );
    let (status, out, _) = check_on_the_library("pattern_with_exits_over_match", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- `ghost` on a type that holds nothing to erase ----------------------------------

/// `ghost` on a binder whose type is of class `ghost` says nothing (`lang.md` 1.2):
/// `Natural`, a proposition, and a list of copyable values are erased by their
/// class, on a parameter and on a binding alike.
#[test]
fn a_zero_mark_on_a_type_of_class_zero_is_refused() {
    for name in [
        "zero_on_nat",
        "zero_on_a_proposition",
        "zero_on_a_list_of_numbers",
        "zero_on_a_binding_of_nat",
    ] {
        let (status, out, _) = check_on_the_library(
            name,
            &lus_testkit::program!(&format!(
                "a_zero_mark_on_a_type_of_class_zero_is_refused_{name}"
            )),
        );
        assert_eq!(status, 1, "{name}: {out}");
        assert!(out.contains("error[LUS2018]"), "{name}: {out}");
        assert!(out.contains("the `ghost` says nothing"), "{name}: {out}");
        assert!(out.ends_with("1 error\n"), "{name}: {out}");
    }
}

/// The mark is written where it changes how the binder holds the value
/// (`lang.md` 1.2): on a type of class `free`, and on a list whose items are of
/// a class not known, which may be tokens at an instance.
#[test]
fn a_zero_mark_on_a_type_that_may_hold_something_is_accepted() {
    let text = &lus_testkit::program!("a_zero_mark_on_a_type_that_may_hold_something_is_accepted");
    let (status, out, _) = check_on_the_library("zero_where_it_says_something", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- a declared value in the program ---------------------------------------------

/// A declared value in the program is an address, which the linker gives
/// (`lang.md` 2.2): one of any other type of class `free` would be a load from
/// a symbol at each mention.
#[test]
fn a_declared_value_in_the_program_that_is_no_address_is_refused() {
    for name in ["declared_number", "declared_record", "declared_option"] {
        let (status, out, _) = check_on_the_library(
            name,
            &lus_testkit::program!(&format!(
                "a_declared_value_in_the_program_that_is_no_address_is_refused_{name}"
            )),
        );
        assert_eq!(status, 1, "{name}: {out}");
        assert!(out.contains("error[LUS2031]"), "{name}: {out}");
        assert!(out.contains("declare its address"), "{name}: {out}");
        assert!(out.ends_with("1 error\n"), "{name}: {out}");
    }
}

/// The address of what a symbol holds, an erased constant and a function
/// are what a declaration gives (`lang.md` 2.2).
#[test]
fn a_declared_address_an_erased_constant_and_a_function_are_accepted() {
    let text =
        &lus_testkit::program!("a_declared_address_an_erased_constant_and_a_function_are_accepted");
    let (status, out, _) = check_on_the_library("declared_address", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- `.pointer` of a name that is an address ------------------------------------------

/// The name of a cell of static memory is a constant whose value is the
/// address of the cell, so `.pointer` of it is the address of a word of
/// read-only static data that holds that address (`lang.md` 2.15). The
/// word is read through its `Frozen`, and the cell is written through the
/// address read.
#[test]
fn the_address_of_the_name_of_a_static_cell_is_a_word_that_holds_its_address() {
    let text = &lus_testkit::program!(
        "the_address_of_the_name_of_a_static_cell_is_a_word_that_holds_its_address"
    );
    let (status, out, dump) = check_on_the_library("ref_of_a_static_cell", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(
        dump.contains("at: free Pointer(Pointer(u64)) = counter.pointer"),
        "{dump}"
    );
}

/// The same for a declared value of type `Pointer(T)`.
#[test]
fn the_address_of_a_declared_value_is_a_word_that_holds_its_address() {
    let text =
        &lus_testkit::program!("the_address_of_a_declared_value_is_a_word_that_holds_its_address");
    let (status, out, dump) = check_on_the_library("ref_of_a_declared_value", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(
        dump.contains("at: free Pointer(Pointer(u64)) = UART0.pointer"),
        "{dump}"
    );
}

/// The word is read-only: a write through its address finds no access.
#[test]
fn the_word_that_holds_the_address_of_a_static_cell_is_not_written() {
    let text =
        &lus_testkit::program!("the_word_that_holds_the_address_of_a_static_cell_is_not_written");
    let (status, out, _) = check_on_the_library("ref_of_a_static_cell_written", text);
    assert_eq!(status, 1, "{out}");
    assert!(out.ends_with("1 error\n"), "{out}");
}

// ---- a call the checker runs on a path it does not decide -------------------------

/// A function the checker runs is called on a path the checker decides
/// (`lang.md` 2.15): a branch of a `match` on a value of the program is
/// none, and a branch of a `match` on a key is one.
#[test]
fn a_call_the_checker_runs_in_a_branch_on_a_value_of_the_program_is_refused() {
    let text = &lus_testkit::program!(
        "a_call_the_checker_runs_in_a_branch_on_a_value_of_the_program_is_refused"
    );
    let (status, out, _) = check_on_the_library("checker_call_in_a_branch", text);
    assert_eq!(status, 1, "{out}");
    assert!(out.contains("error[LUS2034]"), "{out}");
    assert!(
        out.contains("a branch of a `match` on a value of the program"),
        "{out}"
    );
    assert!(out.ends_with("1 error\n"), "{out}");
}

#[test]
fn a_call_the_checker_runs_before_the_match_or_in_a_branch_on_a_key_is_accepted() {
    let text = &lus_testkit::program!(
        "a_call_the_checker_runs_before_the_match_or_in_a_branch_on_a_key_is_accepted"
    );
    let (status, out, _) = check_on_the_library("checker_call_on_a_decided_path", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- a local constant ------------------------------------------------------------

/// A local of type `constant T` given the name of a top-level constant is that
/// constant's value, a key form as it is written (`lang.md` 2.15): its
/// value is known where it stands, so a read of a place inside it and the
/// types after it name that value. A record written out is named at any
/// depth, its array field the list of the contents of its cells, so a read
/// at an index that is not known is of a full cell (`lang.md` 2.10).
#[test]
fn a_local_constant_given_a_constant_by_its_name_is_its_value() {
    let text = &lus_testkit::program!("a_local_constant_given_a_constant_by_its_name_is_its_value");
    let (status, out, _) = check_on_the_library("local_constant_by_name", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- the hypothesis of a branch ------------------------------------------------

/// The hypothesis of a branch is read before the branch refines the
/// scrutinee, so `Equal(d, .Some(g))` names the value `d` had (`lang.md` 2.6).
/// That value holds a closure whose body binds a call that is no term,
/// which no copy of it would be (rule 6 of `lang.md` 1.3), and only its name
/// says it; inside the branch `d` is `.Some(g)`.
#[test]
fn a_hypothesis_names_the_value_a_binding_had() {
    let text = &lus_testkit::program!("a_hypothesis_names_the_value_a_binding_had");
    let (status, out, _) = check_on_the_library("hypothesis_value_had", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- a call through a function value ---------------------------------------------

/// A value of a tracked function type is of class `ghost`, so a parameter of
/// that type is held at `ghost`, and a call through it is no mention of an
/// action (rule 6 of `lang.md` 1.3): `step` is no action, in the checker and
/// in the kernel alike.
#[test]
fn a_call_through_a_tracked_function_value_makes_no_action() {
    let text = &lus_testkit::program!("a_call_through_a_tracked_function_value_makes_no_action");
    let (status, out, _) = check_on_the_library("tracked_function_value", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- what is chosen at compile time ------------------------------------------------

/// A key stands on a definition at the top level, which is compiled once
/// per value (`lang.md` 2.15). A function type with a key is written as the
/// type of a field, and a value of it is read through a key, where the call
/// is direct, or held at `ghost`, where a lambda with a key runs nothing. In a
/// function the checker runs, a binder written `constant T` is no key, and a
/// local function may have one.
#[test]
fn a_key_on_a_definition_or_on_a_function_type_held_out_of_the_program_is_accepted() {
    let text = &lus_testkit::program!(
        "a_key_on_a_definition_or_on_a_function_type_held_out_of_the_program_is_accepted"
    );
    let (status, out, _) = check_on_the_library("chosen_on_a_definition", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

/// A `Type` binder of a function type of class `ghost` is chosen nowhere, so a
/// lemma that takes one, or one that takes a family of types, may be given
/// to a function that runs and holds it at `ghost` (`lang.md` 2.15).
#[test]
fn a_type_binder_on_an_erased_function_value_is_accepted() {
    let text = &lus_testkit::program!("a_type_binder_on_an_erased_function_value_is_accepted");
    let (status, out, _) = check_on_the_library("chosen_on_an_erased_function", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- the class of a top-level array ------------------------------------------------

/// An array has the class of its items (`lang.md` 2.10), so an array of
/// numbers at the top level is a constant of class `free`, and an array of a
/// `linear type` is a value of class `linear` from nothing (`lang.md` 2.2).
#[test]
fn a_top_level_array_has_the_class_of_its_items() {
    let text = &lus_testkit::program!("a_top_level_array_has_the_class_of_its_items");
    let (status, out, _) = check_on_the_library("top_level_array_of_numbers", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    let text = &lus_testkit::program!("a_top_level_array_has_the_class_of_its_items_2");
    let (status, out, _) = check_on_the_library("top_level_array_of_resources", text);
    assert_eq!(status, 1, "{out}");
    assert!(out.contains("error[LUS2031]"), "{out}");
    assert!(out.ends_with("1 error\n"), "{out}");
}

// ---- an atomic update --------------------------------------------------------------

/// The holder of an `AtomicUpdate` takes it apart and builds it again with
/// the state, any number of times, and confirms once through its trade
/// (`lang.md` 4.9). The `Done` comes only from the trade.
#[test]
fn an_atomic_update_is_given_up_and_then_confirmed() {
    let text = &lus_testkit::program!("an_atomic_update_is_given_up_and_then_confirmed");
    let (status, out, _) = check_on_the_library("atomic_update_confirmed", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    let unconfirmed = &lus_testkit::program!("an_atomic_update_is_given_up_and_then_confirmed_2");
    let (status, out, _) = check_on_the_library("atomic_update_not_confirmed", unconfirmed);
    assert_eq!(status, 1, "{out}");
    assert!(out.contains("error[LUS4018]"), "{out}");
}

/// `f1(x0 = in3, x1 = in5)` is a term, so the last `match` reduces it though
/// its arguments are not closed, as any body reduces (`lang.md` 2.15). The
/// equations of `^` hold `pattern(k2)`, a `natural_total_remainder` by `2^32` of a closed number
/// on a negative `i32`, and `natural_total_remainder` of closed numbers computes in binary
/// (`lang.md` 2.11), not by its body one unit at a time.
#[test]
fn a_scrutinee_over_a_call_of_values_that_are_not_closed_is_checked() {
    let text =
        &lus_testkit::program!("a_scrutinee_over_a_call_of_values_that_are_not_closed_is_checked");
    let (status, out, _) = check_on_the_library("scrutinee_over_a_call_not_closed", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- a recursion whose fuel the checker makes -------------------------------

/// A function whose measure the checker finds is the declared function around
/// an inner one that takes the fuel (`lang.md` 2.14), and the body of the
/// inner one reaches the token of a parameter through its own binder only.
#[test]
fn an_access_taken_by_a_recursion_whose_measure_is_found_is_used_once() {
    let text = &lus_testkit::program!(
        "an_access_taken_by_a_recursion_whose_measure_is_found_is_used_once"
    );
    let (status, out, _) = check_on_the_library("access_under_a_found_measure", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

/// The name a body calls itself by is no value and names a known function
/// (`lang.md` 2.8): a call of it is a term where its type makes it one, and
/// a pattern on its result reads the binding as that call (rule 6 of 1.3).
#[test]
fn a_pattern_on_a_call_of_the_function_itself_reads_the_call() {
    let text = &lus_testkit::program!("a_pattern_on_a_call_of_the_function_itself_reads_the_call");
    let (status, out, _) = check_on_the_library("pattern_on_a_self_call", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

/// A call of a function that takes the `Heap` is an action by its type, so
/// its binding is a new value (rule 6 of `lang.md` 1.3), and a pattern on it
/// owes an equation on that value. A call of `self` is bound by the
/// statement that takes it apart, not in front of it as an action called by
/// its name is. The tree is the shape of a binary tree made node by node.
#[test]
fn a_pattern_on_a_call_of_itself_that_is_an_action_reads_a_new_value() {
    let text =
        &lus_testkit::program!("a_pattern_on_a_call_of_itself_that_is_an_action_reads_a_new_value");
    let (status, out, _) = check_on_the_library("pattern_on_a_self_call_that_acts", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- a token in a tuple that names its content ------------------------------

/// An array in a field written `ghost` is nothing at runtime, so a tuple that
/// holds one is no local with an address (`lang.md` 2.10): a pattern takes
/// the tokens out of it once each. The loop swaps its two blocks at each
/// turn, and its result names the content of each by an erased field.
#[test]
fn a_token_taken_out_of_a_tuple_with_an_erased_array_is_used_once() {
    let text =
        &lus_testkit::program!("a_token_taken_out_of_a_tuple_with_an_erased_array_is_used_once");
    let (status, out, dump) =
        check_on_the_library("token_out_of_a_tuple_with_an_erased_array", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(!dump.contains("move_out("), "{dump}");
}

/// A loop whose measure the checker finds has a fuel whose type holds that
/// measure until the end of the definition. The `_` of a lemma bound in the
/// body is decided where the request for the state needs it, as it is under
/// a written fuel: the measure holds nothing back (`lang.md` 3.1, "When").
#[test]
fn a_hole_of_a_lemma_is_decided_where_a_loop_with_a_found_measure_needs_it() {
    let text = &lus_testkit::program!(
        "a_hole_of_a_lemma_is_decided_where_a_loop_with_a_found_measure_needs_it"
    );
    let (status, out, _) = check_on_the_library("hole_under_a_found_measure", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- a product by a number the scope says is a literal ----------------------

/// A row of a matrix of a width given as a parameter, with the equation
/// that it is 128: the product of the row and the width is the product by
/// 128 (`lang.md` 3.1), so the overflow of `i * dim`, the bound of the index
/// and the full cell of the read are all decided.
#[test]
fn a_read_at_a_product_by_a_width_equal_to_a_literal_is_decided() {
    let text =
        &lus_testkit::program!("a_read_at_a_product_by_a_width_equal_to_a_literal_is_decided");
    let (status, out, _) = check_on_the_library("product_by_a_width_equal_to_a_literal", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- a token in the value of a loop -----------------------------------------

/// A loop that writes through the access of its state and reads through an
/// access it captures gives its value and the captured access in a hidden
/// tuple, and its binding takes the value out of it (`lang.md` 2.7 and
/// 2.14). The constructor after the loop finds the access in the value as
/// a field of `done` (`lang.md` 4.6), so it is used once, and the kernel
/// accepts the term too.
#[test]
fn a_token_in_the_value_of_a_loop_that_captures_is_found_under_its_binding() {
    let text = &lus_testkit::program!(
        "a_token_in_the_value_of_a_loop_that_captures_is_found_under_its_binding"
    );
    let (status, out, dump) = check_on_the_library("a_token_in_the_value_of_a_loop", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(dump.contains("done.stored)"), "{dump}");
}

// ---- a type under a stuck `match` -------------------------------------------

/// A spawn's request holds a task, whose mail is typed by the kind of its
/// request: `MailOf(kind)` opens to a `match` stuck on the field `kind`, and
/// one branch names the spawn's mail, which holds the spawn's request again.
/// So the request, its mail and the task are one cycle, and the type stands
/// in a branch where a field may: the checker and the kernel accept it
/// (`lang.md` 2.4).
#[test]
fn a_cycle_through_the_mail_of_a_kind_is_positive() {
    let text = &lus_testkit::program!("a_cycle_through_the_mail_of_a_kind_is_positive");
    let (status, out, _) = check_on_the_library("cycle_through_the_mail_of_a_kind", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

/// A field typed by a `match` on the field before it holds the type itself
/// in one branch. A call on that field types once a `match` on `kind` has
/// refined its type to `Tree`, and it is a piece of the parameter as any
/// field a pattern binds (`lang.md` 2.4, 2.6 and 2.8).
#[test]
fn a_type_in_a_branch_of_a_field_typed_by_a_match_is_positive_and_recursed_on() {
    let text = &lus_testkit::program!(
        "a_type_in_a_branch_of_a_field_typed_by_a_match_is_positive_and_recursed_on"
    );
    let (status, out, _) =
        check_on_the_library("type_in_a_branch_of_a_field_typed_by_a_match", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

// ---- the fixes of the errors of spelling ------------------------------------

#[test]
fn an_error_of_spelling_shows_its_edit_and_fix_applies_it() {
    let dir = scratch("check_fix_applies_the_edit");
    lus_testkit::copy_program!(
        "an_error_of_spelling_shows_its_edit_and_fix_applies_it",
        &dir
    );
    let file = dir.join("main.lus");
    let (status, out, _) = check(&dir, &[]);
    assert_eq!(status, 1, "{out}");
    assert!(out.contains("error[LUS2052]"), "{out}");
    assert!(
        out.contains("= edit: main.lus:10:11: delete `, T = Two`"),
        "{out}"
    );
    let (status, out, err) = check(&dir, &["--fix"]);
    assert_eq!(status, 0, "{out}{err}");
    assert!(err.contains("main.lus (1 edit)"), "{err}");
    let fixed = fs::read_to_string(&file).unwrap_or_default();
    assert!(fixed.contains("    open(b)\n"), "{fixed}");
    assert!(fixed.contains("choose(t = .A)"), "{fixed}");
}

#[test]
fn positional_takes_found_off_a_binder_every_call_writes() {
    let dir = scratch("check_fix_positional");
    lus_testkit::copy_program!(
        "positional_takes_found_off_a_binder_every_call_writes",
        &dir
    );
    let file = dir.join("main.lus");
    let (status, out, err) = check(&dir, &["--fix", "--positional"]);
    assert_eq!(status, 0, "{out}{err}");
    let fixed = fs::read_to_string(&file).unwrap_or_default();
    assert!(
        fixed.contains("choose = function (t: Two) -> Is(t)"),
        "{fixed}"
    );
    assert!(fixed.contains("made = choose(.A);"), "{fixed}");
    assert!(
        fixed.contains("open = function (T: Type = _, b: Box(T))"),
        "{fixed}"
    );
}

/// A binder keeps its `= _` where one place leaves it out, whatever the
/// calls write: a lambda of its function type, a pattern on an erased
/// value, a tuple value of one entry, and a name written unapplied, which
/// is a call the checker writes.
#[test]
fn positional_keeps_found_where_a_place_leaves_the_binder_out() {
    for name in [
        "positional_keeps_found_where_a_lambda_leaves_the_binder_out",
        "positional_keeps_found_where_a_pattern_leaves_the_field_out",
        "positional_keeps_found_where_a_tuple_value_of_one_entry_leaves_the_field_out",
        "positional_keeps_found_where_a_name_stands_unapplied",
    ] {
        let dir = scratch(&format!("check_{name}"));
        lus_testkit::copy_program!(name, &dir);
        let file = dir.join("main.lus");
        let before = fs::read_to_string(&file).unwrap_or_default();
        let (status, out, err) = check(&dir, &["--fix", "--positional"]);
        assert_eq!(status, 0, "{name}: {out}{err}");
        let after = fs::read_to_string(&file).unwrap_or_default();
        assert_eq!(after, before, "{name}");
    }
}

/// A lambda that binds the binder by name, and a pattern that takes the
/// field by name, write it: they are written again with it in its place.
#[test]
fn positional_writes_again_the_lambdas_and_patterns_that_bind_by_name() {
    let name = "positional_writes_again_the_lambdas_and_patterns_that_bind_by_name";
    let dir = scratch("check_positional_writes_again");
    lus_testkit::copy_program!(name, &dir);
    let file = dir.join("main.lus");
    let (status, out, err) = check(&dir, &["--fix", "--positional"]);
    assert_eq!(status, 0, "{out}{err}");
    let fixed = fs::read_to_string(&file).unwrap_or_default();
    for written in [
        "f: function (b: ghost Bit, is: Is(b)) -> Bit",
        "f(b = .on, is = .Is)",
        "apply(f = function (seen, is) { .on }, x)",
        "Step(old: Bit, new: Bit): Self(old, new)",
        ".Step(was, now) { now }",
        "taken(.Step(a, b))",
    ] {
        assert!(fixed.contains(written), "{written}\n{fixed}");
    }
    let (status, out, _) = check(&dir, &[]);
    assert_eq!(status, 0, "{out}");
}

#[test]
fn fix_only_leaves_the_errors_of_other_codes() {
    let dir = scratch("check_fix_only");
    lus_testkit::copy_program!("fix_only_leaves_the_errors_of_other_codes", &dir);
    let file = dir.join("main.lus");
    let before = fs::read_to_string(&file).unwrap_or_default();
    let (status, out, _) = check(&dir, &["--fix-only", "LUS2054"]);
    assert_eq!(status, 1, "{out}");
    assert_eq!(fs::read_to_string(&file).unwrap_or_default(), before);
}
