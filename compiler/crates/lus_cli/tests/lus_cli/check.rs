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
/// its folder `std` is `std`, which holds the prelude and `machine`
/// (`lang.md` 2.9). The deepest root names a file, so the files of `std` are
/// `std.prelude` and `std.machine`, and the others are under `case`.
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

/// A prelude of its own for these tests: two types and nothing else, so that
/// what a case reports comes from the case. Both are `free type`, so a value of
/// either runs and a `match` on it is a runtime `match` (`lang.md` 2.4).
const PRELUDE: &str = "\
public Unit = free type { public unit };
public Bit = free type { public off, public on };
";

/// Where the snapshots of the command live.
fn snapshot_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/snapshots/cli")
        .join(name)
}

/// Writes the prelude and an empty `machine` in the folder `std`, which every
/// module has in scope without saying so (`lang.md` 2.9).
fn write_lib(dir: &Path) {
    write(&dir.join("std/prelude.lus"), PRELUDE);
    write(&dir.join("std/machine.lus"), "");
}

#[test]
fn a_type_error_is_reported_in_text_form() {
    let dir = scratch("check_text");
    write_lib(&dir);
    write(&dir.join("main.lus"), "wrong: Unit = Bit.on;\n");

    let (status, out, err) = check(&dir, &[]);
    assert_eq!(status, 1, "{err}");
    assert!(out.starts_with("error[LUS2001]"), "{out}");
    assert_eq!(err, "1 error\n", "{err}");
    snapshot(&snapshot_path("check_type_error.txt"), &out);
}

#[test]
fn a_type_error_is_reported_in_json_form() {
    let dir = scratch("check_json");
    write_lib(&dir);
    write(&dir.join("main.lus"), "wrong: Unit = Bit.on;\n");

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
    write_lib(&dir);
    // `first` is a name of phase 1 (LUS1004, an unknown name) and `second` is
    // one of phase 2 (LUS2001). They stand in this order in the file, and the
    // run reports them in the order of their positions and not by phase.
    write(
        &dir.join("main.lus"),
        "first: Unit = nowhere;\nsecond: Unit = Bit.on;\nthird: Unit = missing;\n",
    );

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
    write_lib(&dir);
    // `broken` has no declared type and fails, so it leaves none behind and
    // `user` cannot be checked (`lang.md` section 8).
    write(
        &dir.join("main.lus"),
        "broken = nowhere;\nuser: Unit = broken;\n",
    );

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
    write_lib(&dir);
    // `broken` has a syntax error, `middle` reaches it, and `main` has a
    // definition of its own that leaves no type behind. The order of the
    // modules is `broken`, `main`, `middle`: a module comes after the ones it
    // reaches, and the rest is the order of the paths.
    write(&dir.join("broken.lus"), "x = (1,);\n");
    write(&dir.join("middle.lus"), "broken = case.broken;\n");
    write(
        &dir.join("main.lus"),
        "gone = nowhere;\nuser: Unit = gone;\n",
    );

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
    write_lib(&dir);
    // `Bit` is a `free type`, so `b` has class `free` and the `match` looks at a
    // value that is there at runtime (`lang.md` 1.2 and 2.6).
    write(
        &dir.join("main.lus"),
        "public flip = function (b: Bit) -> Bit {\n    match b {\n        .off { .on }\n        .on { .off }\n    }\n};\n",
    );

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
    write_lib(&dir);
    // A state has the class of its type (`lang.md` 1.2 and 2.14). `b` starts
    // from the parameter `b`, a `Bit`, so it is `free`, and the `match` on it
    // reads a value that is there.
    write(
        &dir.join("main.lus"),
        "public last = function (b: Bit) -> Bit {\n    loop (b) unbounded {\n        match b {\n            .off { .off }\n            .on { self(b = .off) }\n        }\n    }\n};\n",
    );

    let (status, out, err) = check(&dir, &[]);
    assert_eq!(status, 0, "{err}");
    assert!(out.is_empty(), "{out}");
    assert!(err.is_empty(), "{err}");
}

#[test]
fn a_loop_state_read_only_on_the_way_out_is_many() {
    let dir = scratch("check_loop_state_read_on_exit");
    write_lib(&dir);
    // `kept` is read once when the loop leaves and not at all when it goes
    // around. No mark is inferred from the uses: a state has the class of its
    // type, and `Bit` is `free`, so any count is allowed (`lang.md` 1.2). The
    // binding `unused` is never used, and it is a `Bit` too, so it is `free`.
    write(
        &dir.join("main.lus"),
        "public last = function (b: Bit, c: Bit) -> Bit {\n    loop (b, kept: Bit = c) unbounded {\n        match b {\n            .off { kept }\n            .on {\n                unused = match kept {\n                    .off { b }\n                    .on { b }\n                };\n                self(b = .off, kept = .on)\n            }\n        }\n    }\n};\n",
    );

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
    write_lib(&dir);
    // `b` is `linear` outside and its state says `linear`, so its first value is
    // consumed once, and the path that drops it is the error (`lang.md` 1.2
    // and 2.14).
    write(
        &dir.join("main.lus"),
        "public lost = function (b: linear Bit, c: Bit) -> Bit {\n    loop (b: linear Bit, n: Bit = c) unbounded {\n        match n {\n            .off { b }\n            .on { self(b = c, n = .off) }\n        }\n    }\n};\n",
    );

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
    write_lib(&dir);
    write(
        &dir.join("main.lus"),
        "a: Unit = on;\nb = nowhere;\nc: Unit = b;\npublic d = function (x: Bit) -> Bit { x; };\n",
    );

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
    write_lib(&dir);
    write(
        &dir.join("main.lus"),
        "public flip = ghost function (b: Bit) -> Bit {\n    match b {\n        .off { .on }\n        .on { .off }\n    }\n};\npublic external outside: function (b: Bit) -> Bit;\n",
    );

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
    write_lib(&dir);
    write(&dir.join("main.lus"), "wrong: Unit = Bit.on;\n");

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
    write_lib(&dir);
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
    // `lus check --root std=std std/prelude.lus std/machine.lus`
    // reports nothing: the standard library the checker ships with is itself
    // well-typed, every recursion goes down, and every lemma comes out erased
    // (`lang.md` 1.2).
    let root = lus_testkit::repo_root();
    let library = library_root();
    let prelude = root.join("std/prelude.lus").to_string_lossy().into_owned();
    let machine = root.join("std/machine.lus").to_string_lossy().into_owned();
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

/// A prelude that states `NaturalLessOrEqual`, so that a hole of it is one the checker owes
/// (`lang.md` section 3). `NaturalLessOrEqual` has to be in the module `std.prelude` and
/// nowhere else for the checker to know it by name (`lang.md` 2.11). `Natural`
/// is a type of class `free`, so a `Natural` runs and a function over it is a
/// runtime callee.
const LE_PRELUDE: &str = "\
public Natural = free type { public Zero, public Successor(before: Self) };
public NaturalLessOrEqual = type (m: Natural, n: Natural) {
    public view_less_or_equal_is_reflexive: Self(m, m),
};
";

/// A file with one hole that arithmetic owes, and one hypothesis in scope.
/// The proof is a binder of class `ghost` of a runtime callee, so the call leaves
/// it out and the checker decides it (`lang.md` 2.3).
const ONE_HOLE: &str = "\
public external needs_le: function (a: Natural, b: Natural, proof: a <= b) -> Natural;
public probe = function (a: Natural, b: Natural, known: a <= b) -> Natural {
    needs_le(a, b)
};
";

/// The same hole with nothing in scope that decides it.
const NO_HYPOTHESIS: &str = "\
public external needs_le: function (a: Natural, b: Natural, proof: a <= b) -> Natural;
public probe = function (a: Natural, b: Natural) -> Natural {
    needs_le(a, b)
};
";

/// Writes that prelude, an empty `machine` and a file.
fn with_le(name: &str, main: &str) -> PathBuf {
    let dir = scratch(name);
    write(&dir.join("std/prelude.lus"), LE_PRELUDE);
    write(&dir.join("std/machine.lus"), "");
    write(&dir.join("main.lus"), main);
    dir
}

/// A directory with that prelude and the file with one hole.
fn with_a_hole(name: &str) -> PathBuf {
    with_le(name, ONE_HOLE)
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
    let dir = with_le("undecided_hole", NO_HYPOTHESIS);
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
        "public external next: function (n: Natural) -> Natural;\n",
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
    for name in ["std/prelude.lus", "std/machine.lus"] {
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

/// A resource with two constructors and a function that consumes one of its
/// values, so that a use of it is one use at `linear` (`lang.md` 1.1 and 2.4).
/// `make` takes its input from its caller, so that a call of it computes
/// something at runtime (`lang.md` 2.15).
const FLAG: &str = "\
(Event, Host, puts, exit, Exited) = std.effects;
Flag = linear type { up, down };
make = function (n: u64) -> Flag {
    match equal(a = n, b = 3) {
        .Yes { .up }
        .No { .down }
    }
};
spend = function (done: List(Event), host: Host(done), flag: Flag) -> (host: Host(append(_, done))) {
    match flag {
        .up { puts(text = \"up\"); }
        .down { puts(text = \"down\"); }
    }
};
";

#[test]
fn a_value_read_once_on_each_path_is_one() {
    // Once on the path that returns and once on the one that gives the
    // `Exited` of `exit`: exactly one use on every path is `linear` (`lang.md`
    // 1.2).
    let text = format!(
        "{FLAG}run = function (done: List(Event), host: Host(done), n: u64) -> Result((host: Host(append(_, done))), Exited) {{
    flag = make(n);
    .Yes = less(a = n, b = 9) else {{
        .No {{
            spend(flag);
            .Error(reason = exit(status = 1))
        }}
    }};
    spend(flag);
    .Ok(value = {{ }})
}};
"
    );
    let (status, out, dump) = check_on_the_library("never_returns_read_on_both", &text);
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
    let text = format!(
        "{FLAG}run = function (done: List(Event), host: Host(done), n: u64) -> Result((host: Host(append(_, done))), Exited) {{
    flag = make(n);
    .Yes = less(a = n, b = 9) else {{
        .No {{ .Error(reason = exit(status = 1)) }}
    }};
    spend(flag);
    .Ok(value = {{ }})
}};
"
    );
    let (status, out, dump) = check_on_the_library("never_returns_leaves_unused", &text);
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
    let text = "\
check = function (n: u64) -> u64 {
    x: Option(u64) = .Some(value = n);
    match x {
        .Some(value = v) {
            match v == 3 {
                .Yes { 1 }
                .No { n }
            }
        }
        .None { 0 }
    }
};
";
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
    let text = "\
check = function (n: u64) -> u64 {
    x: Option(u64) = .Some(value = n);
    match x {
        .Some { 1 }
        .None { 0 }
    }
};
";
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
    let text = format!(
        "{FLAG}pick = function (n: u64) -> Option(Flag) {{
    .Some(value = make(n))
}};
run = function (done: List(Event), host: Host(done), n: u64) -> (host: Host(append(_, done))) {{
    held = pick(n);
    match held {{
        .Some(value = flag) {{ spend(flag); }}
        .None {{ }}
    }}
}};
"
    );
    let (status, out, dump) = check_on_the_library("pattern_field_once", &text);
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
    let text = "\
check = function (x: linear Option(u64)) -> u64 {
    match x {
        .Some(value = v) {
            match v == 3 {
                .Yes { 1 }
                .No { 0 }
            }
        }
        .None { 0 }
    }
};
";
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
    let text = "\
pair = function (n: u64) -> (a: linear u64, b: linear u64) {
    (a = n, b = n)
};
keep = function (value: linear u64) -> u64 {
    value
};
check = function (n: u64) -> u64 {
    (a, b) = pair(n);
    match a == a {
        .Yes { keep(value = b) }
        .No { keep(value = b) }
    }
};
once = function (n: u64) -> (a: linear u64, b: linear u64) {
    (a, b) = pair(n);
    (a = keep(value = a), b = keep(value = b))
};
";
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
    let text = "\
make = function (n: u64) -> Option((index: linear u64, other: u64)) {
    .Some(value = (index = n, other = n))
};
keep = function (value: linear u64) -> u64 {
    value
};
twice = function (n: u64) -> u64 {
    found = make(n);
    match found {
        .Some(value = (index = index)) {
            match index == index {
                .Yes { 1 }
                .No { 0 }
            }
        }
        .None { 0 }
    }
};
once = function (n: u64) -> u64 {
    kept = make(n);
    match kept {
        .Some(value = (index = index)) { keep(value = index) }
        .None { 0 }
    }
};
";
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

/// A resource with two constructors and a function that makes one, with no
/// import: the loop tests below keep the library out of the run, so that the
/// errors they read are the program's own.
const OWNED: &str = "\
Flag = linear type { up, down };
make = function (n: u64) -> Flag {
    match n == 3 {
        .Yes { .up }
        .No { .down }
    }
};
";

#[test]
fn a_binding_taken_apart_inside_a_loop_body_is_inferred_there() {
    // The binding and its `match` both stand in the body of the loop, so the
    // payload read twice makes it `free` on each turn (`lang.md` 2.6 and 2.14).
    let text = "\
count = function (n: u64) -> u64 {
    loop (i: u64 = 0, found: u64 = 0) {
        .Yes(proof = below) = i < n else {
            .No { found }
        };
        x: Option(u64) = .Some(value = i);
        match x {
            .Some(value = v) {
                match v == 3 {
                    .Yes { self(i = i + 1, found = v) }
                    .No { self(i = i + 1, found) }
                }
            }
            .None { self(i = i + 1, found) }
        }
    }
};
";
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
    let text = "\
public spread_ok = function (x: u64, start: u64) -> u64 {
    loop (i: u64 = 0, a: u64 = start, b: u64 = x) {
        .Yes(proof = going) = i < 4 else {
            .No { a }
        };
        self(i = i + 1, a = b, b = 7)
    }
};
";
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
    let text = format!(
        "{OWNED}dropped_around = function (n: u64, flag: Flag) -> Flag {{
    loop (i: u64 = 0, w: Flag = flag) {{
        .Yes(proof = going) = i < 4 else {{
            .No {{ w }}
        }};
        self(i = i + 1, w = make(n))
    }}
}};
"
    );
    let (status, out, dump) = check_on_the_library("loop_state_dropped_around", &text);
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
    let text = format!(
        "{OWNED}spread = function (n: u64, x: Flag, start: Flag) -> Flag {{
    loop (i: u64 = 0, a: Flag = start, b: Flag = x) {{
        .Yes(proof = going) = i < 4 else {{
            .No {{ a }}
        }};
        self(i = i + 1, a = b, b = make(n = i))
    }}
}};
"
    );
    let (status, out, dump) = check_on_the_library("loop_state_spread", &text);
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
    let text = "\
public count = function (start: u64) -> u64 {
    loop (i: u64 = 0, total: u64 = start) {
        .Yes(proof = going) = i < 4 else {
            .No { total }
        };
        unused: u64 = match total < i {
            .Yes { i }
            .No { i }
        };
        self(i = i + 1, total = 161)
    }
};
";
    let (status, out, dump) = check_on_the_library("loop_state_total", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    assert!(dump.contains("total: free u64"), "{dump}");
}

/// A data loop inside a data loop: each has a state read on its way out only,
/// and the inner loop feeds the outer one. Both are decided at `free`.
#[test]
fn a_nested_data_loop_is_many_at_both_levels() {
    let text = "\
public nested = function (start: u64) -> u64 {
    loop outer(i: u64 = 0, kept: u64 = start) {
        .Yes(proof = going) = i < 4 else {
            .No { kept }
        };
        found: u64 = loop (j: u64 = 0, seen: u64 = i) {
            .Yes(proof = more) = j < 4 else {
                .No { seen }
            };
            self(j = j + 1, seen = j)
        };
        outer(i = i + 1, kept = found)
    }
};
";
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
    let text = format!(
        "{OWNED}dropped_out = function (n: u64, flag: Flag) -> u64 {{
    loop (i: u64 = 0, w: Flag = flag) {{
        .Yes(proof = going) = i < 4 else {{
            .No {{ n }}
        }};
        self(i = i + 1, w)
    }}
}};
"
    );
    let (status, out, dump) = check_on_the_library("loop_state_dropped_out", &text);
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
    let text = "\
public through = function (start: u64) -> u64 {
    held = start / 2;
    loop (i: u64 = 0, kept: u64 = held) {
        .Yes(proof = going) = i < 4 else {
            .No { kept }
        };
        self(i = i + 1, kept = i)
    }
};
";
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
    let text = "\
(Event, Host, exit, Exited) = std.effects;
external halt: function (done: List(Event), host: Host(done)) -> Empty;
pair = function (n: u64) -> (a: u64, b: u64) { (a = n, b = n) };
go = function (done: List(Event), host: Host(done), n: u64) -> Exited {
    (a = x) = match less(a = n, b = 9) {
        .Yes { pair(n) }
        .No { match halt() { } }
    };
    exit(status = x)
};
";
    let (status, out, _) = check_on_the_library("pattern_over_match", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

/// The same with an `else`: its branches run after the `match` gave its
/// value.
#[test]
fn a_pattern_with_exits_binds_a_match_whose_other_branch_never_returns() {
    let text = "\
(Event, Host, exit, Exited) = std.effects;
external halt: function (done: List(Event), host: Host(done)) -> Empty;
find = function (n: u64) -> Option(u64) { .Some(value = n) };
go = function (done: List(Event), host: Host(done), n: u64) -> Exited {
    .Some(value = x) = match less(a = n, b = 9) {
        .Yes { find(n) }
        .No { match halt() { } }
    } else {
        .None { exit(status = 2) }
    };
    exit(status = x)
};
";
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
    for (name, text) in [
        (
            "zero_on_nat",
            "public f = function (n: ghost Natural, x: u64) -> u64 { x };\n",
        ),
        (
            "zero_on_a_proposition",
            "public f = function (x: u64, small: ghost { natural(x) < 9 }) -> u64 { x };\n",
        ),
        (
            "zero_on_a_list_of_numbers",
            "public f = function (items: ghost List(u64), x: u64) -> u64 { x };\n",
        ),
        (
            "zero_on_a_binding_of_nat",
            "public f = function (x: u64) -> u64 {\n    n: ghost Natural = natural(x);\n    x\n};\n",
        ),
    ] {
        let (status, out, _) = check_on_the_library(name, text);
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
    let text = "\
public f = function (held: ghost u64, x: u64, same: x == held) -> u64 { x };
public g = function (T: Type, items: ghost List(T), x: u64) -> u64 { x };
public h = function (n: Natural, items: List(u64), x: u64) -> u64 {
    m: Natural = .Successor(n);
    x
};
";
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
    for (name, text) in [
        ("declared_number", "public external ticks: u64;\n"),
        (
            "declared_record",
            "public external both: (first: u64, second: u64);\n",
        ),
        ("declared_option", "public external maybe: Option(u64);\n"),
    ] {
        let (status, out, _) = check_on_the_library(name, text);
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
    let text = "\
(Pointer) = std.memory;
public external ticks: Pointer(u64);
public external limit: Natural;
public external step: function (x: u64) -> u64;
public below = function (x: u64, small: x < limit) -> u64 { step(x) };
";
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
    let text = "\
memory = std.memory;
(Event, Host, exit, Exited) = std.effects;
public counter = memory.static(value = 40, T = u64);
public main = function (host: Host(.Nil)) -> Exited {
    at = counter.pointer;
    cell = at.dereference;
    mutable cell.dereference = 42;
    exit(status = counter.dereference)
};
";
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
    let text = "\
(Pointer) = std.memory;
(Event, Host, exit, Exited) = std.effects;
public external UART0: Pointer(u64);
public main = function (host: Host(.Nil)) -> Exited {
    at = UART0.pointer;
    port: Pointer(u64) = at.dereference;
    exit(status = 0)
};
";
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
    let text = "\
memory = std.memory;
(Event, Host, exit, Exited) = std.effects;
public counter = memory.static(value = 40, T = u64);
public other = memory.static(value = 1, T = u64);
public main = function (host: Host(.Nil)) -> Exited {
    at = counter.pointer;
    mutable at.dereference = other;
    exit(status = 0)
};
";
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
    let text = "\
half = function (n: constant u64) -> constant u64 { n / 2 };
public run = function (count: u64) -> u64 {
    match count == 3 {
        .Yes { half(n = 12) }
        .No { count }
    }
};
";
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
    let text = "\
half = function (n: constant u64) -> constant u64 { n / 2 };
public before = function (count: u64) -> u64 {
    six = half(n = 12);
    match count == 3 {
        .Yes { six }
        .No { count }
    }
};
public on_key = function (count: u64, n: constant u64) -> u64 {
    match constant { n == 3 } {
        .Yes { half(n = 12) }
        .No { count }
    }
};
";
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
    let text = "\
public Pair = free type { public Pair(first: u64, rest: Array(u64, 3)) };
public pair: Pair = .Pair(first = 1, rest = [2, 3, 4]);
public first = function () -> u64 { p: constant Pair = pair; p.first };
public unused = function () -> u64 { p: constant Pair = pair; 0 };
public second = function () -> u64 { p: constant Pair = pair; p.rest[1] };
public any = function (j: u64, inside: natural(j) < 3) -> u64 { p: constant Pair = pair; p.rest[j] };
public written = function (j: u64, inside: natural(j) < 3) -> u64 {
    p: constant Pair = .Pair(first = 1, rest = [2, 3, 4]);
    p.rest[j]
};
";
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
    let text = "\
Tok = linear type { Tok };
act = function (t: Tok) -> Tok { t };
pick = function (n: u64) -> u64 {
    d = Option.Some(value = function (t: Tok) -> Tok { x = act(t); x });
    match d {
        .Some(value = g) { 1 }
        .None { 0 }
    }
};
";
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
    let text = "\
Tok = tracked type { Tok };
step = tracked function (f: tracked function (tok: Tok) -> (tok: Tok)) -> u64 {
    (tok = t) = f(tok = .Tok);
    .Tok = t;
    0
};
";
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
    let text = "\
pick = function (x: u64, n: constant u64) -> u64 {
    match constant { n == 1 } {
        .Yes { x }
        .No { 0 }
    }
};
public both = function (y: u64) -> u64 {
    a = pick(x = y, n = 1);
    b = pick(x = y, n = 2);
    match a == b {
        .Yes { a }
        .No { b }
    }
};
public Runner = free type {
    public Runner(run: function (x: u64, n: constant u64) -> u64),
};
public runner: Runner = .Runner(run = pick);
public through = function (y: u64, r: constant Runner = runner) -> u64 {
    r.run(x = y, n = 2)
};
public direct = function (y: u64) -> u64 { through(y) };
public Pick = function (n: constant u64, y: u64) -> u64;
public erased = function (x: u64, f: ghost Pick) -> u64 { x };
public lambda = function (x: u64) -> u64 {
    erased(x, f = function (n: constant u64, y: u64) -> u64 { y })
};
first = function (n: constant u64) -> constant u64 {
    plus = function (m: constant u64, k: u64) -> u64 { m };
    plus(k = n, m = n)
};
public three: u64 = constant first(n = 3);
";
    let (status, out, _) = check_on_the_library("chosen_on_a_definition", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

/// A `Type` binder of a function type of class `ghost` is chosen nowhere, so a
/// lemma that takes one, or one that takes a family of types, may be given
/// to a function that runs and holds it at `ghost` (`lang.md` 2.15).
#[test]
fn a_type_binder_on_an_erased_function_value_is_accepted() {
    let text = "\
(Event, Host, exit, Exited) = std.effects;
external word_in: function () -> u64;
same = ghost function (T: Type, x: T) -> T { x };
on_type = function (a: u64, f: ghost function (T: Type, x: T) -> T) -> u64 {
    t: f(a, T = u64) == f(a, T = u64) = .Reflexivity;
    a
};
Word = function (n: u64) -> Type { u64 };
made = ghost function (F: function (n: u64) -> Type, x: F(0)) -> F(0) { x };
on_family = function (a: u64, f: ghost function (F: function (n: u64) -> Type, x: F(0)) -> F(0)) -> u64 {
    t: f(Word, a) == f(Word, a) = .Reflexivity;
    a
};
public main = function (host: Host(.Nil)) -> Exited {
    a = on_type(a = word_in(), f = same);
    exit(status = on_family(a, f = made))
};
";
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
    let text = "public table: Array(u64, 8) = [0; 8];\n";
    let (status, out, _) = check_on_the_library("top_level_array_of_numbers", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    let text = "\
public Fd = linear type { public Fd(raw: u64) };
public pair: Array(Fd, 2) = [.Fd(raw = 1), .Fd(raw = 2)];
";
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
    let text = "\
trade = std.trade;
(AtomicUpdate) = std.trade;
(Event, Host) = std.effects;

external Post: tracked Type;
external Done: tracked Type;
external change: tracked function (state: Host(.Nil)) -> (post: Post);

look = tracked function (update: AtomicUpdate(Host(.Nil), Post, Done)) -> (result: Done) {
    .Update(state = held, confirm = back) = update;
    again: AtomicUpdate(Host(.Nil), Post, Done) = .Update(state = held, confirm = back);
    .Update(state = later, confirm = last) = again;
    (post) = change(state = later);
    trade.use(trade = last, give = post);
};
";
    let (status, out, _) = check_on_the_library("atomic_update_confirmed", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
    let unconfirmed = text.replace("    trade.use(trade = last, give = post);\n", "");
    let (status, out, _) = check_on_the_library("atomic_update_not_confirmed", &unconfirmed);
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
    let text = "\
(Event, Host, puts) = std.effects;
memory = std.memory;
f1 = function (x0: i32, x1: i32) -> i32 {
    v2: i32 = { and(a = x1, b = x1).result };
    v3: i32 = match sub_checked(a = v2, b = 18) {
        .Ok(value = (diff = s3)) { s3 }
        .Error { x1 }
    };
    v3
};
run = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) {
    anchor: u64 = 0;
    zero_u64: u64 = { and(a = memory.address(at = anchor.pointer), b = 0).result };
    (to = zero_i32) = convert_wrap(x = zero_u64, sign = .Signed, width = .Bits32);
    k2: i32 = -1112667302;
    in3: i32 = { xor(a = zero_i32, b = k2).result };
    k4: i32 = 893459278;
    in5: i32 = { xor(a = zero_i32, b = k4).result };
    r = f1(x0 = in3, x1 = in5);
    match r == 893459260 {
        .Yes { }
        .No { puts(text = \"case 0\"); }
    };
};
";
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
    let text = "\
(Pointer, Access) = std.memory;
count = function (cell: Pointer(u64), access: Access(cell, .Initialized(7)), depth: u64) -> (access) {
    match depth == 0 {
        .Yes { (access) }
        .No { self(cell, depth = depth - 1) }
    }
};
";
    let (status, out, _) = check_on_the_library("access_under_a_found_measure", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}

/// The name a body calls itself by is no value and names a known function
/// (`lang.md` 2.8): a call of it is a term where its type makes it one, and
/// a pattern on its result reads the binding as that call (rule 6 of 1.3).
#[test]
fn a_pattern_on_a_call_of_the_function_itself_reads_the_call() {
    let text = "\
found = function (depth: u64) -> (n: u64) {
    match depth == 0 {
        .Yes { (n = 0) }
        .No { (n = m) = self(depth = depth - 1); (n = m) }
    }
};
outer = function (depth: u64) -> u64 {
    written = function (d: u64, fuel: Acc(NaturalLess, d) = wf_nat()) -> (n: u64) {
        match d == 0 {
            .Yes { (n = 0) }
            .No { (n = m) = self(d = d - 1, fuel = fuel.below(_)); (n = m) }
        }
    };
    (n = k) = written(d = depth);
    k
};
";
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
    let text = "\
memory = std.memory;
(Pointer, Access, Allocation, Heap) = std.memory;
Node = type {
    Node(left: Option(Pointer(Self)), right: Option(Pointer(Self))),
};
Holds = tracked type (root: Option(Pointer(Node))) {
    Leaf: Self(.None),
    Branch(
        p: ghost Pointer(Node),
        left: ghost Option(Pointer(Node)),
        right: ghost Option(Pointer(Node)),
        access: Access(p, .Node(left, right)),
        allocation: Allocation(p),
        lower: Self(left),
        upper: Self(right),
    ): Self(.Some(value = p)),
};
make = function (state: Heap, depth: u64) -> (state, tree: Option(Pointer(Node)), holds: Holds(tree)) {
    .Some(value = (at = p)) = memory.allocate(T = Node).made else {
        .None { (tree = .None, holds = .Leaf) }
    };
    match depth == 0 {
        .Yes {
            mutable p.dereference = .Node(left = .None, right = .None);
            (tree = .Some(value = p), holds = .Branch(lower = .Leaf, upper = .Leaf))
        }
        .No {
            (tree = l, holds = below_left) = self(depth = depth - 1);
            (tree = r, holds = below_right) = self(depth = depth - 1);
            mutable p.dereference = .Node(left = l, right = r);
            (tree = .Some(value = p), holds = .Branch(lower = below_left, upper = below_right))
        }
    }
};
";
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
    let text = "\
(Pointer, Access) = std.memory;
swapped = function (a0: Pointer(Array(u64, 4)), a0_access: Access(a0, [.Uninitialized; 4]),
                    b0: Pointer(Array(u64, 4)), b0_access: Access(b0, [.Uninitialized; 4]))
    -> (a: Pointer(Array(u64, 4)), b: Pointer(Array(u64, 4)), ac: ghost Array(u64, 4), a_access: Access(a, ac),
        bc: ghost Array(u64, 4), b_access: Access(b, bc)) {
    done: (
        a: Pointer(Array(u64, 4)),
        b: Pointer(Array(u64, 4)),
        ac: ghost Array(u64, 4),
        a_access: Access(a, ac),
        bc: ghost Array(u64, 4),
        b_access: Access(b, bc),
    ) = loop (
        r: u64 = 0,
        a = a0,
        b = b0,
        a_access: Access(a, [.Uninitialized; 4]) = a0_access,
        b_access: Access(b, [.Uninitialized; 4]) = b0_access,
    ) {
        .Yes = r < 10 else {
            .No { (a, b, ac = [.Uninitialized; 4], a_access = a_access, bc = [.Uninitialized; 4], b_access = b_access) }
        };
        self(r = r + 1, a = b, b = a, a_access = b_access, b_access = a_access)
    };
    (a, b, ac = ac, a_access = x, bc = bc, b_access = z) = done;
    (a, b, ac = ac, a_access = x, bc = bc, b_access = z)
};
";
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
    let text = "\
(Pointer, Access) = std.memory;
step_of = function (T: Type, item: T, k: Natural, next: Natural, grown: next == .Successor(k),
                    spare: Natural, rest: Natural, room: spare == .Successor(rest)) -> update(append(replicate(k, .Initialized(item)), replicate(spare, .Uninitialized)), k, .Initialized(item)) == append(replicate(next, .Initialized(item)), replicate(rest, .Uninitialized)) {
    .Reflexivity = grown;
    .Reflexivity = room;
    match k {
        .Zero { .Reflexivity }
        .Successor(k1) {
            prepend_same(self(item, .Reflexivity, .Reflexivity, k = k1, next = .Successor(k1), spare = .Successor(rest), rest = rest), head = .Initialized(item))
        }
    }
};
fill = function (n: Natural, buffer: Pointer(Array(u64, n)), access: Access(buffer, [.Uninitialized; n]),
                 count: u64, same: count == n, value: u64)
    -> (i: u64, i_ok: i <= n, access: Access(buffer, append([Content.Initialized(value); i], [.Uninitialized; sub(n, i)]))) {
    loop (
        i: u64 = 0,
        i_ok: i <= n,
        access: Access(buffer, append([Content.Initialized(value); i], [.Uninitialized; sub(n, i)])),
    ) {
        .Yes = i < count else { .No { (i) } };
        mutable buffer[i] = value;
        next = i + 1;
        step = step_of(value, _, _, k = i, next = next, spare = sub(n, i), rest = sub(n, next));
        self(i = next)
    }
};
";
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
    let text = "\
(Pointer, Access) = std.memory;
get = function (
    count: u64,
    count_ok: natural(count) == 16384,
    dim: u64,
    dim_ok: natural(dim) == 128,
    left: Pointer(Array(u64, count)),
    first: ghost Array(u64, count),
    first_filled: Filled(first),
    read_a: Access(left, first),
    i: u64,
    i_ok: natural(i) < 128,
    k: u64,
    k_ok: natural(k) < 128,
) -> (read_a, value: u64) {
    (value = left[i * dim + k])
};
";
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
    let text = "\
(Pointer, Access) = std.memory;
Held = tracked type (size: u64, data: Pointer(Array(u8, size))) {
    Held(cells: ghost Array(u8, size), full: Filled(cells), stored: Access(data, cells)),
};
copy = function (
    size: u64,
    data: Pointer(Array(u8, size)),
    open: Held(size, data),
    n: Natural,
    buffer: Pointer(Array(u8, n)),
    from: ghost Array(u8, n),
    access: Access(buffer, from),
    full: Filled(from),
    count: u64,
    within: count <= n,
    fits: natural(count) <= natural(size),
) -> (open, access) {
    .Held = open;
    done: (now: ghost Array(u8, size), filled: Filled(now), stored: Access(data, now)) = loop (
        i: u64 = 0,
        below: natural(i) <= natural(count),
        now: ghost Array(u8, size),
        filled: Filled(now) = _,
        stored: Access(data, now),
    ) {
        .Yes = i < count else {
            .No { }
        };
        byte = buffer[i];
        mutable data[i] = byte;
        self(i = i + 1)
    };
    (open = .Held)
};
";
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
    let text = "\
(Pointer, Access) = std.memory;
OperationKind = free type { Read, Spawn };
SpawnOperation: Type;
ReadOperation = type { Read(count: u64) };
ReadMail = type { Asked(operation: ReadOperation), Replied(count: u64) };
SpawnMail = type { Asked(operation: SpawnOperation), Replied(seat: u64) };
MailOf = function (kind: OperationKind) -> Type {
    match kind {
        .Read { ReadMail }
        .Spawn { SpawnMail }
    }
};
Stepped = type {
    Ended(value: u64),
    Wait(kind: OperationKind, box: Pointer(MailOf(kind)), access: Access(box, .Uninitialized)),
};
SpawnOperation = type { Spawn(first: Stepped) };
";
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
    let text = "\
Kind = free type { Leaf, Deep };
Tree = type {
    Tip,
    Fork(kind: Kind, below: match kind { .Leaf { u64 } .Deep { Self } }),
};
depth = function (tree: Tree) -> Natural {
    match tree {
        .Tip { .Zero }
        .Fork(kind, below) {
            match kind {
                .Leaf { .Successor(.Zero) }
                .Deep { .Successor(self(below)) }
            }
        }
    }
};
";
    let (status, out, _) =
        check_on_the_library("type_in_a_branch_of_a_field_typed_by_a_match", text);
    assert_eq!(status, 0, "{out}");
    assert!(out.is_empty(), "{out}");
}
