//! The kernel over every program the checker accepts: the library, the
//! examples, the programs that are built and run, the holes that are decided,
//! and the steps of the elaboration ladder. `lus check` runs the kernel on
//! every definition with no error, so a refusal is a LUS7001 in its output.
//!
//! A refusal here is a bug in the compiler (`lang.md` section 8, LUS7001),
//! so the kernel is to refuse nothing of it.

use std::path::{Path, PathBuf};

use serde_json::Value;

mod support;

/// One refusal of the kernel: the file it stands in, relative to the root of
/// the repository, and the definition it names.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Refused {
    file: String,
    definition: String,
}

/// One run of `lus check`: the directory that is the root `std`, and the
/// files given.
struct Run {
    /// The name of its test: the folder of its case under `compiler/tests`,
    /// or `std+examples` for the library.
    name: String,
    std: PathBuf,
    inputs: Vec<PathBuf>,
}

/// Runs `lus check --format json` with `std` and the examples as the roots,
/// as the programs that are built are checked, and gives the refusals of the
/// kernel it reports, or the other errors when the checker reports any: a
/// program the checker refuses is not one the kernel is asked about.
fn refusals(run: &Run) -> Result<Vec<Refused>, Vec<String>> {
    let repo = lus_testkit::repo_root();
    let mut args = vec![
        "check".to_string(),
        "--root".to_string(),
        format!("std={}", run.std.to_string_lossy()),
        "--root".to_string(),
        format!("examples={}", repo.join("examples").to_string_lossy()),
        "--format".to_string(),
        "json".to_string(),
    ];
    // A case of more than one file names its other files from the root
    // `case`, its own directory.
    for input in &run.inputs {
        let Some(dir) = input.parent() else {
            continue;
        };
        let sources = std::fs::read_dir(dir)
            .map(|files| {
                files
                    .filter_map(Result::ok)
                    .filter(|entry| entry.path().extension().is_some_and(|ext| ext == "lus"))
                    .count()
            })
            .unwrap_or(0);
        if sources > 1 && input.file_name().is_some_and(|file| file == "main.lus") {
            args.push("--root".to_string());
            args.push(format!("case={}", dir.to_string_lossy()));
        }
    }
    args.extend(
        run.inputs
            .iter()
            .map(|path| path.to_string_lossy().into_owned()),
    );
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
    let others: Vec<String> = out
        .lines()
        .filter(|line| line.contains("\"code\"") && !line.contains("LUS7001"))
        .map(str::to_string)
        .collect();
    match others.is_empty() {
        true => Ok(found),
        false => Err(others),
    }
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

/// A step of the ladder as the prelude it is a prefix of: the file
/// `prelude.lus` of a directory that is the root `std`, so that it is the
/// module `std.prelude` and imports nothing, as `lus_elab/tests/ladder.rs`
/// reads it.
fn ladder_step(step: &Path) -> Run {
    let name = step
        .file_stem()
        .map_or_else(String::new, |stem| stem.to_string_lossy().into_owned());
    let std = std::env::temp_dir()
        .join(format!("lus-kernel-ladder-{}-{name}", std::process::id()))
        .join("std");
    std::fs::create_dir_all(&std)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", std.display()));
    let prelude = std.join("prelude.lus");
    std::fs::copy(step, &prelude)
        .unwrap_or_else(|error| panic!("cannot copy {}: {error}", step.display()));
    Run {
        name: format!("elab/ladder/{name}"),
        std,
        inputs: vec![prelude],
    }
}

/// Every run of the corpus: the library with the examples, then each program
/// on its own.
fn corpus() -> Vec<Run> {
    let repo = lus_testkit::repo_root();
    let tests = repo.join("compiler").join("tests");
    let std = repo.join("std");
    let alone = |path: PathBuf| Run {
        name: path
            .parent()
            .and_then(|case| case.strip_prefix(&tests).ok())
            .map_or_else(String::new, |case| case.to_string_lossy().into_owned()),
        std: std.clone(),
        inputs: vec![path],
    };
    let mut runs = vec![Run {
        name: "std+examples".to_string(),
        std: std.clone(),
        inputs: vec![repo.join("std"), repo.join("examples")],
    }];
    runs.extend(
        each(&tests.join("build"), "main.lus")
            .into_iter()
            .map(alone),
    );
    runs.extend(
        each(&tests.join("holes").join("ok"), "main.lus")
            .into_iter()
            .map(alone),
    );
    runs.extend(
        sources(&tests.join("elab").join("ladder"))
            .iter()
            .map(|step| ladder_step(step)),
    );
    runs
}

/// The corpus holds the runs it is meant to: the test of each run asks the
/// kernel about it.
fn the_kernel_refuses_nothing_the_checker_accepts() {
    let runs = corpus();
    assert!(runs.len() > 60, "the corpus is {} runs", runs.len());
}

/// The checker accepts one run, and the kernel refuses nothing of it.
fn refuses_nothing_the_checker_accepts(run: Run) {
    let mut all: Vec<Refused> = Vec::new();
    lus_testkit::with_big_stack(|| match refusals(&run) {
        Ok(found) => all.extend(found),
        Err(errors) => panic!("{:?}:\n{}", run.inputs, errors.join("\n")),
    });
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

fn the_kernel_has_a_lap_of_its_own_and_the_library_checks_within_its_budget() {
    let repo = lus_testkit::repo_root();
    let std = repo.join("std").to_string_lossy().into_owned();
    let examples = repo.join("examples").to_string_lossy().into_owned();
    let std_root = format!("std={std}");
    let examples_root = format!("examples={examples}");
    let args: Vec<String> = [
        "check",
        "--root",
        &std_root,
        "--root",
        &examples_root,
        &std,
        &examples,
        "--timings",
    ]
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

/// A `type` that holds itself further on at each level never meets `Self`,
/// and the walk of what a field mentions reads it to the limit of `lang.md`
/// 3.6 (4.8). Each level is compared with every one still open, so that work
/// has to stay small for the declaration to be checked at once, by the
/// checker and by the kernel.
fn a_type_that_holds_itself_further_on_is_declared_at_once() {
    let repo = lus_testkit::repo_root();
    let std_root = format!("std={}", repo.join("std").to_string_lossy());
    let file = repo
        .join("compiler/tests/build/a_type_that_holds_itself_further_on_at_each_level/main.lus")
        .to_string_lossy()
        .into_owned();
    let args: Vec<String> = ["check", "--root", &std_root, &file, "--timings"]
        .iter()
        .map(|arg| (*arg).to_string())
        .collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_testkit::with_big_stack(|| lus_cli::run(&args, &mut out, &mut err));
    let err = String::from_utf8_lossy(&err).into_owned();
    assert_eq!(status, 0, "{}{err}", String::from_utf8_lossy(&out));
    let types = lap(&err, "types and holes");
    let kernel = lap(&err, "kernel");
    println!("types and holes {types:.1} ms, kernel {kernel:.1} ms");
    assert!(types < 10_000.0, "{err}");
    assert!(kernel < 10_000.0, "{err}");
}

/// A loop whose array state starts from a closed `[0; 256]`: its `Filled`
/// at the entry is a tuple 256 deep, which the read of the scope goes down
/// once. Both checkers take it at once.
fn a_loop_over_a_closed_array_is_checked_at_once() {
    let repo = lus_testkit::repo_root();
    let std_root = format!("std={}", repo.join("std").to_string_lossy());
    let file = repo
        .join("compiler/tests/holes/ok/a_loop_over_a_closed_array_of_256_cells/main.lus")
        .to_string_lossy()
        .into_owned();
    let args: Vec<String> = ["check", "--root", &std_root, &file, "--timings"]
        .iter()
        .map(|arg| (*arg).to_string())
        .collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_testkit::with_big_stack(|| lus_cli::run(&args, &mut out, &mut err));
    let err = String::from_utf8_lossy(&err).into_owned();
    assert_eq!(status, 0, "{}{err}", String::from_utf8_lossy(&out));
    let types = lap(&err, "types and holes");
    let kernel = lap(&err, "kernel");
    println!("types and holes {types:.1} ms, kernel {kernel:.1} ms");
    assert!(types < 10_000.0, "{err}");
    assert!(kernel < 10_000.0, "{err}");
}

/// The integer types of a library of a test, as `machine.lus` declares
/// them (`lang.md` 2.11): `u64` is a definition of `MachineInteger`, the declared
/// type the backend's table holds.
macro_rules! machine {
    () => {
        "public Sign = ghost type { public Unsigned, public Signed };\n\
         public Width = ghost type { public Bits8, public Bits16, public Bits32, public Bits64 };\n\
         public external MachineInteger: function (sign: Sign, width: Width) -> free Type;\n\
         public u64 = MachineInteger(.Unsigned, .Bits64);\n"
    };
}

/// The codes `lus check` reports on one file over a library of its own,
/// written under a fresh directory.
fn codes_of(name: &str, library: &[(&str, &str)], main: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("lus_{name}_{}", std::process::id()));
    let std = dir.join("std");
    std::fs::create_dir_all(&std).expect("a directory for the library");
    for (file, text) in library {
        std::fs::write(std.join(file), text).expect("a file of the library");
    }
    let path = dir.join("main.lus");
    std::fs::write(&path, main).expect("the file to check");
    let args = vec![
        "check".to_string(),
        "--root".to_string(),
        format!("std={}", std.to_string_lossy()),
        "--format".to_string(),
        "json".to_string(),
        path.to_string_lossy().into_owned(),
    ];
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run(&args, &mut out, &mut err);
    let out = String::from_utf8_lossy(&out).into_owned();
    assert!(status <= 1, "{args:?}: status {status}\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
    out.lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter_map(|diag| diag.get("code").and_then(Value::as_str).map(str::to_string))
        .collect()
}

/// A mark on a type of a class not known is read at each instance
/// (`lang.md` 1.2): `y: tracked T` with `T: Type` is a token at `T = Token`,
/// and at `T = Fact` the field holds a fact and nothing is counted. The
/// type of the result at each call is that tuple type with `T` replaced,
/// and it is no type that the source wrote.
fn the_kernel_reads_a_mark_at_each_instance() {
    let library = [
        ("prelude.lus", "public Unit = ghost type { public Unit };\n"),
        ("machine.lus", machine!()),
        (
            "tokens.lus",
            "public external Token: tracked Type;\n\
             public external Fact: ghost Type;\n\
             public external give: function (T: Type, x: tracked T) -> (y: tracked T);\n",
        ),
    ];
    let main = "(u64) = std.machine;\n\
         (Token, Fact, give) = std.tokens;\n\
         token = function (t: Token) -> (y: Token) {\n\
         \x20   (y = out) = give(x = t);\n\
         \x20   (y = out)\n\
         };\n\
         fact = function (t: Fact, x: u64) -> u64 {\n\
         \x20   (y = out) = give(x = t);\n\
         \x20   x\n\
         };\n";
    let codes = lus_testkit::with_big_stack(|| codes_of("marks", &library, main));
    assert_eq!(codes, Vec::<String>::new());
}

/// The body of a former that declares its sort is checked branch by branch
/// against the sort (rule 2 of `lang.md` 1.3): a fact and a token are both
/// members of `tracked Type`. The scrutinee is a call, which the core binds
/// in front of the `match`; on a variable the same `match` is accepted.
fn the_kernel_checks_a_match_on_a_call_branch_by_branch() {
    let library = [
        ("prelude.lus", "public Unit = ghost type { public Unit };\n"),
        ("machine.lus", machine!()),
        (
            "tokens.lus",
            "public external Token: tracked Type;\n\
             public external Fact: ghost Type;\n\
             public Side = ghost type { public Left, public Right };\n\
             public external side: function (x: u64) -> Side;\n",
        ),
    ];
    let main = "(u64) = std.machine;\n\
         (Token, Fact, Side, side) = std.tokens;\n\
         OnVariable = function (s: Side) -> tracked Type {\n\
         \x20   match s { .Left { Fact } .Right { Token } }\n\
         };\n\
         OnCall = function (x: u64) -> tracked Type {\n\
         \x20   match side(x) { .Left { Fact } .Right { Token } }\n\
         };\n";
    let codes = lus_testkit::with_big_stack(|| codes_of("branches", &library, main));
    assert_eq!(codes, Vec::<String>::new());
}

/// A hole of type `Objective(P)` is decided by looking at `P` (`lang.md`
/// 3.8), and its evidence says so: it is checked again by running the
/// judgment under the facts `Objective` the decision stored.
fn the_kernel_checks_a_hole_of_objective() {
    let library = [
        (
            "prelude.lus",
            "public Unit = ghost type { public Unit };\n\
             public external Objective: function (P: tracked Type) -> ghost Type;\n",
        ),
        ("machine.lus", machine!()),
        (
            "atomic.lus",
            "public external View: ghost Type;\n\
             public external Token: tracked Type;\n\
             public external At: function (P: tracked Type, v: View) -> tracked Type;\n\
             public external share: tracked function (P: tracked Type, objective: Objective(P), held: P)\n\
             \x20   -> (held: P);\n",
        ),
    ];
    let main = "(View, Token, At, share) = std.atomic;\n\
         stamped = tracked function (v: View, held: At(Token, v)) -> (held: At(Token, v)) {\n\
         \x20   share(held = held)\n\
         };\n\
         generic = tracked function (P: tracked Type, known: Objective(P), held: P) -> (held: P) {\n\
         \x20   share(held = held)\n\
         };\n";
    let codes = lus_testkit::with_big_stack(|| codes_of("objective", &library, main));
    assert_eq!(codes, Vec::<String>::new());
}

/// A trade, which records a bound as a `Mask` does and is what a field holds
/// of the two: a `Mask` is never stored (`lang.md` 4.8).
const TRADE: &str =
    "public external Trade: function (Give: Type, Get: Type, bound: Natural) -> tracked Type;\n";

/// A hole of type `NaturalLess(depth(P), level)` is decided as one `NaturalLess(bound, level)`
/// for each bound that `P` reaches (`lang.md` 3.6), and its evidence holds
/// one proof for each, in the order the type gives them.
fn the_kernel_checks_a_hole_on_depth() {
    let library = [
        (
            "prelude.lus",
            "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
             public Unit = ghost type { public Unit };\n\
             public NaturalLessOrEqual = type (m: Natural, n: Natural) {\n\
             \x20   public LessOrEqualReflexive: Self(m, m),\n\
             \x20   public LessOrEqualStep(k: Natural, rest: Self(m, k)): Self(m, .Successor(k)),\n\
             };\n\
             public NaturalLess = function (m: Natural, n: Natural) -> Type { .Successor(m) <= n };\n\
             public external depth: function (P: Type) -> Natural;\n",
        ),
        ("machine.lus", machine!()),
        ("trade.lus", TRADE),
        (
            "invariant.lus",
            "(Trade) = std.trade;\n\
             public external ThreadId: ghost Type;\n\
             public external Token: tracked Type;\n\
             public Bound = ghost type { public Top, public At(level: Natural) };\n\
             public external Mask: function (thread: ThreadId, bound: Bound) -> tracked Type;\n\
             public Both = tracked type (t: ThreadId) {\n\
             \x20   Both(token: Token, trade: Trade(Natural, Natural, 2)),\n\
             };\n\
             public external keep: tracked function (P: tracked Type, level: Natural,\n\
             \x20   deep: depth(P) < level, held: P) -> (held: P);\n",
        ),
    ];
    let main = "(ThreadId, Token, Mask, Both, keep) = std.invariant;\n\
         none = tracked function (held: Token) -> (held: Token) {\n\
         \x20   keep(level = 1, held = held)\n\
         };\n\
         fields = tracked function (t: ThreadId, held: Both(t)) -> (held: Both(t)) {\n\
         \x20   keep(level = 3, held = held)\n\
         };\n";
    let codes = lus_testkit::with_big_stack(|| codes_of("depth", &library, main));
    assert_eq!(codes, Vec::<String>::new());
}

/// A `type` that holds itself at other parameters reaches what it reaches
/// there (`lang.md` 3.6): `Far(t, 3)` holds a `Far(t, 9)`, so the evidence
/// holds a proof for the bound 3 and one for the bound 9, in that order, and
/// the kernel accepts it.
fn the_kernel_checks_the_depth_of_a_type_that_holds_itself() {
    let library = [
        (
            "prelude.lus",
            "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
             public Unit = ghost type { public Unit };\n\
             public NaturalLessOrEqual = type (m: Natural, n: Natural) {\n\
             \x20   public LessOrEqualReflexive: Self(m, m),\n\
             \x20   public LessOrEqualStep(k: Natural, rest: Self(m, k)): Self(m, .Successor(k)),\n\
             };\n\
             public NaturalLess = function (m: Natural, n: Natural) -> Type { .Successor(m) <= n };\n\
             public external depth: function (P: Type) -> Natural;\n",
        ),
        ("machine.lus", machine!()),
        ("trade.lus", TRADE),
        (
            "invariant.lus",
            "(Trade) = std.trade;\n\
             public external ThreadId: ghost Type;\n\
             public Bound = ghost type { public Top, public At(level: Natural) };\n\
             public external Mask: function (thread: ThreadId, bound: Bound) -> tracked Type;\n\
             public Far = tracked type (t: ThreadId, n: Natural) {\n\
             \x20   Halt,\n\
             \x20   Step(m: Trade(Natural, Natural, n), other: Self(t, 9)),\n\
             };\n\
             public external keep: tracked function (P: tracked Type, level: Natural,\n\
             \x20   deep: depth(P) < level, held: P) -> (held: P);\n",
        ),
    ];
    let main = "(ThreadId, Mask, Far, keep) = std.invariant;\n\
         far = tracked function (t: ThreadId, held: Far(t, 3)) -> (held: Far(t, 3)) {\n\
         \x20   keep(level = 10, held = held)\n\
         };\n";
    let codes = lus_testkit::with_big_stack(|| codes_of("depth_far", &library, main));
    assert_eq!(codes, Vec::<String>::new());
}

/// While the `Opened` of an `.Atomic` invariant is held, tracked calls, a
/// statement on an erased value, a binding with a pattern that one
/// constructor fits, one instruction and `resolve` stand (`lang.md` 4.8),
/// and what runs after the `close` is not under the invariant. The checker
/// and the kernel both walk the function, and both accept it. With a
/// second instruction before the `close` the checker gives LUS4024, and
/// the kernel is not asked about a definition with an error.
fn the_kernel_admits_what_stands_while_an_atomic_invariant_is_open() {
    let library = [
        (
            "prelude.lus",
            "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
             public Unit = ghost type { public Unit };\n\
             public Equal = proposition type (T: Type, left: T, right: T) {\n\
             \x20   public Reflexivity: Self(left, left),\n\
             };\n",
        ),
        (
            "machine.lus",
            concat!(
                machine!(),
                "public external work: function (a: u64) -> u64;\n"
            ),
        ),
        (
            "invariant.lus",
            "public external ThreadId: ghost Type;\n\
             public external Name: ghost Type;\n\
             public Kind = ghost type {\n\
             \x20   public Atomic,\n\
             \x20   public Local(thread: ThreadId),\n\
             \x20   public Sequential,\n\
             };\n\
             public external Token: tracked Type;\n\
             public Held = tracked type { public Held(token: Token) };\n\
             public Bound = ghost type { public Top, public At(level: Natural) };\n\
             public external Mask: function (thread: ThreadId, bound: Bound) -> tracked Type;\n\
             public external Invariant: function (name: Name, kind: Kind, level: Natural) -> ghost Type;\n\
             public external Opened: function (name: Name, kind: Kind, thread: ThreadId, bound: Bound)\n\
             \x20   -> tracked Type;\n\
             public external open: tracked function (\n\
             \x20   name: Name, kind: Kind, level: Natural, thread: ThreadId, bound: Bound,\n\
             \x20   handle: Invariant(name, kind, level), mask: Mask(thread, bound),\n\
             ) -> (inside: Token, opened: Opened(name, kind, thread, bound),\n\
             \x20     mask: Mask(thread, .At(level)));\n\
             public external close: tracked function (\n\
             \x20   name: Name, kind: Kind, level: Natural, thread: ThreadId, bound: Bound,\n\
             \x20   handle: Invariant(name, kind, level),\n\
             \x20   opened: Opened(name, kind, thread, bound),\n\
             \x20   inside: Token, mask: Mask(thread, .At(level)),\n\
             ) -> (mask: Mask(thread, bound));\n\
             public external step: tracked function (inside: Token) -> (inside: Token);\n\
             public external wrap: tracked function (inside: Token) -> (held: Held);\n",
        ),
        (
            "atomic.lus",
            "(Token) = std.invariant;\n\
             public external load: function (at: u64, inside: Token) -> (value: u64, inside: Token);\n\
             public external store: function (at: u64, value: u64, inside: Token)\n\
             \x20   -> (inside: Token);\n",
        ),
        (
            "prophecy.lus",
            "public external Prophecy: tracked Type;\n\
             public external resolve: function (value: u64, prophecy: Prophecy)\n\
             \x20   -> (prophecy: Prophecy);\n",
        ),
    ];
    let names = "(Natural, Equal) = std.prelude;\n\
         (u64, work) = std.machine;\n\
         (ThreadId, Name, Token, Held, Bound, Mask, Invariant, Opened, open, close, step, wrap)\n\
         \x20   = std.invariant;\n\
         (load, store) = std.atomic;\n\
         (Prophecy, resolve) = std.prophecy;\n";
    let read = |second: &str| {
        format!(
            "{names}\
             read = function (cell: u64, name: Name, level: Natural, thread: ThreadId, bound: Bound,\n\
             \x20   shared: Invariant(name, .Atomic, level), top: Mask(thread, bound),\n\
             \x20   same: cell == cell, prophecy: Prophecy)\n\
             \x20   -> (value: u64, told: Prophecy, mask: Mask(thread, bound)) {{\n\
             \x20   first = work(a = cell);\n\
             \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
             \x20   (inside = stepped) = step(inside = held);\n\
             \x20   .Reflexivity = same;\n\
             \x20   depth: Natural = level;\n\
             \x20   (held = wrapped) = wrap(inside = stepped);\n\
             \x20   .Held(token = inner) = wrapped;\n\
             \x20   (value = found, inside = after) = load(at = first, inside = inner);\n\
             \x20   (prophecy = known) = resolve(value = found, prophecy = prophecy);\n\
             {second}\
             \x20   (mask = back) = close(handle = shared, opened = key, inside = last, mask = low);\n\
             \x20   more = work(a = found);\n\
             \x20   (value = more, told = known, mask = back)\n\
             }};\n"
        )
    };
    let one = read("\x20   (inside = last) = step(inside = after);\n");
    let codes = lus_testkit::with_big_stack(|| codes_of("atomic_one", &library, &one));
    assert_eq!(codes, Vec::<String>::new());
    let two = read("\x20   (inside = last) = store(at = first, value = found, inside = after);\n");
    let codes = lus_testkit::with_big_stack(|| codes_of("atomic_two", &library, &two));
    assert_eq!(codes, vec!["LUS4024".to_string()]);
}

/// The library of a `main` that handles its mask (`lang.md` 4.8).
const MASKS: [(&str, &str); 4] = [
    ("machine.lus", machine!()),
    (
        "prelude.lus",
        "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
         public Unit = ghost type { public Unit };\n\
         public List = ghost type (T: Type) { public Nil, public Prepend(head: T, tail: Self(T)) };\n",
    ),
    (
        "effects.lus",
        "(List) = std.prelude;\n\
         public Event = ghost type { public Slept };\n\
         public external Host: function (done: List(Event)) -> tracked Type;\n",
    ),
    (
        "invariant.lus",
        "(Natural) = std.prelude;\n\
         public external ThreadId: ghost Type;\n\
         public external first: ThreadId;\n\
         public Bound = ghost type { public Top, public At(level: Natural) };\n\
         public external Mask: function (thread: ThreadId, bound: Bound) -> tracked Type;\n\
         public external pass: tracked function (thread: ThreadId, bound: Bound, mask: Mask(thread, bound))\n\
         \x20   -> (mask);\n",
    ),
];

/// The `Mask` of the first thread at `.Top` is in scope in `main` from its
/// first statement, and `main` may leave it (`lang.md` 4.2, 4.8): the one it
/// was given, and the one a call gives back.
fn the_kernel_lets_main_leave_the_mask_of_the_first_thread() {
    let names = "(Event, Host) = std.effects;\n\
         (pass) = std.invariant;\n";
    let untouched =
        format!("{names}main = function (host: Host(.Nil)) -> (host: Host(_)) {{\n}};\n");
    let codes = lus_testkit::with_big_stack(|| codes_of("root_left", &MASKS, &untouched));
    assert_eq!(codes, Vec::<String>::new());
    let given_back = format!(
        "{names}main = function (host: Host(.Nil)) -> (host: Host(_)) {{\n\
         \x20   pass();\n\
         }};\n"
    );
    let codes = lus_testkit::with_big_stack(|| codes_of("root_given_back", &MASKS, &given_back));
    assert_eq!(codes, Vec::<String>::new());
}

/// The codes `lus check` reports on one file over the library of the
/// repository.
fn codes_over_the_library(name: &str, main: &str) -> Vec<String> {
    let std = lus_testkit::repo_root().join("std");
    let dir = std::env::temp_dir().join(format!("lus_{name}_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the file");
    let path = dir.join("main.lus");
    std::fs::write(&path, main).expect("the file to check");
    let args = vec![
        "check".to_string(),
        "--root".to_string(),
        format!("std={}", std.to_string_lossy()),
        "--format".to_string(),
        "json".to_string(),
        path.to_string_lossy().into_owned(),
    ];
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run(&args, &mut out, &mut err);
    let out = String::from_utf8_lossy(&out).into_owned();
    assert!(status <= 1, "{args:?}: status {status}\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
    out.lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter_map(|diag| diag.get("code").and_then(Value::as_str).map(str::to_string))
        .collect()
}

/// The kernel accepts `main` over the library, as the checker does.
fn accepted_over_the_library(name: &'static str, main: &'static str) {
    let codes = lus_testkit::with_big_stack(move || codes_over_the_library(name, main));
    assert_eq!(codes, Vec::<String>::new());
}

/// A function of three hundred statements with a hole at each: every hole
/// holds the hypotheses its certificate names and is closed over the locals
/// they mention (`lang.md` section 3), so the kernel reads at each one what
/// that hole proves and not the scope around it.
fn the_kernel_checks_three_hundred_holes_of_one_function() {
    let mut main =
        String::from("steps = function (start: u64, small: natural(start) < 1000) -> u64 {\n");
    for at in 1..=300 {
        main.push_str(&format!("    p{at}: natural(start) < {} = _;\n", 1000 + at));
    }
    main.push_str("    start\n};\n");
    let codes =
        lus_testkit::with_big_stack(move || codes_over_the_library("three_hundred_holes", &main));
    assert_eq!(codes, Vec::<String>::new());
}

/// `natural(x)` and `integer(x)` of a literal are that literal as a `Natural` and as an
/// `Integer`, at every width and at either sign (`lang.md` 2.11): each equation
/// holds by `.Reflexivity`, for the kernel as for the checker.
fn the_kernel_reads_nat_and_int_of_a_literal() {
    accepted_over_the_library(
        "literal_values",
        "byte: natural(5, width = .Bits8) == 5 = .Reflexivity;\n\
         short: natural(65535, width = .Bits16) == 65535 = .Reflexivity;\n\
         word: natural(4294967295, width = .Bits32) == 4294967295 = .Reflexivity;\n\
         long: natural(18446744073709551615, width = .Bits64) == 18446744073709551615 = .Reflexivity;\n\
         minus: integer(-5, sign = .Signed, width = .Bits8) == -5 = .Reflexivity;\n\
         lowest: integer(-9223372036854775808, sign = .Signed, width = .Bits64) == integer_low(.Bits64)\n\
         \x20   = .Reflexivity;\n\
         plus: integer(7, sign = .Unsigned, width = .Bits16) == 7 = .Reflexivity;\n\
         same: integer(7, sign = .Unsigned, width = .Bits16) == .NonNeg(natural(7, width = .Bits16))\n\
         \x20   = .Reflexivity;\n",
    );
}

/// Closed numbers compute in binary (`lang.md` 2.11): `power_of_two` of the bits
/// of a width is one number, and a difference of two `Integer` far from zero
/// is one step.
fn the_kernel_computes_closed_numbers_in_binary() {
    accepted_over_the_library(
        "closed_numbers",
        "top: pow2(bits(.Bits64)) == 18446744073709551616 = .Reflexivity;\n\
         high: integer_high(.Bits64) == 9223372036854775808 = .Reflexivity;\n\
         far: integer_difference(.NonNeg(5), .NonNeg(18446744073709551616)) == .Neg(18446744073709551610) = .Reflexivity;\n\
         product: natural_product(40, 40) == 1600 = .Reflexivity;\n\
         quotient: div(1000, 3) == 333 = .Reflexivity;\n\
         remainder: rem(1000, 3) == 1 = .Reflexivity;\n\
         bits_of: bitwise(.Xor, 8, 202, 15) == 197 = .Reflexivity;\n",
    );
}

/// `equal` and `less` on two literals are one side of their `Decision` (`lang.md`
/// 2.11), so a `match` on one takes its branch: each way, and by the
/// values on a signed type.
fn the_kernel_takes_the_branch_of_a_comparison_of_two_literals() {
    accepted_over_the_library(
        "literal_comparisons",
        "zero = function (v: u8) -> Natural { match equal(a = v, b = 0) { .Yes { 1 } .No { 2 } } };\n\
         equal: zero(0) == 1 = .Reflexivity;\n\
         other: zero(3) == 2 = .Reflexivity;\n\
         negative = function (v: i8) -> Natural {\n\
         \x20   match less(a = v, b = 0) { .Yes { 1 } .No { 2 } }\n\
         };\n\
         below: negative(-1) == 1 = .Reflexivity;\n\
         above: negative(0) == 2 = .Reflexivity;\n",
    );
}

/// An operation on two literals of one type reduces to the value its
/// equation names (`lang.md` 2.11, 2.15): the sum, the product and the bits
/// are literals, and `.Reflexivity` proves what each is.
fn the_kernel_reduces_an_operation_on_two_literals() {
    accepted_over_the_library(
        "literal_operations",
        "sum = function (v: u8, w: u8, room: natural(v) + natural(w) < 256) -> Natural {\n\
         \x20   machine_integer_sum(a = v, b = w).sum\n\
         };\n\
         seven: sum(3, 4, _) == 7 = .Reflexivity;\n\
         product = function (v: u32, w: u32, room: v * w < pow2(32)) -> Natural {\n\
         \x20   machine_integer_product(a = v, b = w).product\n\
         };\n\
         million: product(1000, 1000, _) == 1000000 = .Reflexivity;\n\
         mixed = function (v: u8, w: u8) -> Natural { xor(a = v, b = w).result };\n\
         bits_of: mixed(202, 15) == 197 = .Reflexivity;\n",
    );
}

/// A checked form on two literals is `.Ok` of the value where it fits and
/// `.Error` where it does not (`lang.md` 2.15), so a `match` on one takes
/// its branch: each way, on a sum and on a division by zero.
fn the_kernel_takes_the_branch_of_a_checked_form_on_two_literals() {
    accepted_over_the_library(
        "literal_checked_forms",
        "sum = function (v: u8, w: u8) -> Natural {\n\
         \x20   match add_checked(a = v, b = w) { .Ok { 1 } .Error { 2 } }\n\
         };\n\
         fits: sum(200, 55) == 1 = .Reflexivity;\n\
         misses: sum(250, 15) == 2 = .Reflexivity;\n\
         quotient = function (v: i8, w: i8) -> Natural {\n\
         \x20   match div_checked(a = v, b = w) { .Ok { 1 } .Error { 2 } }\n\
         };\n\
         divides: quotient(-7, 2) == 1 = .Reflexivity;\n\
         by_zero: quotient(-7, 0) == 2 = .Reflexivity;\n\
         lowest: quotient(-128, -1) == 2 = .Reflexivity;\n",
    );
}

/// A literal whose length only a fact decides is cast to the array its place
/// asks (`lang.md` 3.4), and a type that names the cast names the literal
/// as the list of its cells, every one full (`lang.md` 2.10): by `cast`,
/// and by `cast_with` where the family names a value of a type variable.
/// Each local array is a cell of `memory.lus`, whose write the type of the
/// access names.
fn the_kernel_names_a_literal_through_its_cast() {
    accepted_over_the_library(
        "literal_cast",
        "memory = std.memory;\n\
         items = function (n: Natural, same: n == 2, a: u64) -> u64 {\n\
         \x20   cells: Array(u64, n) = [a, a];\n\
         \x20   a\n\
         };\n\
         repeated = function (n: Natural, same: n == 2, a: u64) -> u64 {\n\
         \x20   cells: Array(u64, n) = [a; 2];\n\
         \x20   a\n\
         };\n\
         Tag = type (T: Type, item: T) { Tag(width: u64) };\n\
         tagged = function (T: Type, item: ghost T, n: Natural, same: n == 2, t: Tag(item)) -> u64 {\n\
         \x20   cells: Array(Tag(item), n) = [t, t];\n\
         \x20   t.width\n\
         };\n",
    );
}

/// A sum of two integers owes that it is below `power_of_two` of the bits of its
/// width (`lang.md` 2.12). The kernel reads that bound as a closed number
/// at every width, and the `natural_operation` of the goal as the sum it names, so the
/// certificate of the hole checks: at 64 bits as at 8.
fn the_kernel_checks_that_a_sum_fits_at_every_width() {
    accepted_over_the_library(
        "sums_that_fit",
        "long = function (x: u64, y: u64, room: natural(x) + natural(y) < 100) -> u64 {\n\
         \x20   x + y\n\
         };\n\
         byte = function (x: u8, y: u8, room: natural(x) + natural(y) < 100) -> u8 {\n\
         \x20   x + y\n\
         };\n\
         gap = function (x: u64, y: u64, ordered: natural(y) <= natural(x)) -> u64 {\n\
         \x20   x - y\n\
         };\n",
    );
}

/// The order of a signed type is `MachineIntegerLess` of the two values (`lang.md`
/// 2.12), and `integer(x)` has the bounds of its type (`lang.md` 3.1). The
/// kernel reads the order where its call stands, and each `integer(x)` as one
/// unknown, so the certificates of the two laws of an order check, and so
/// does one that needs the bounds.
fn the_kernel_checks_the_order_of_a_signed_type() {
    accepted_over_the_library(
        "signed_order",
        "(Ord) = std.ord;\n\
         mine: Ord(i8) = .Ord(less = function (a, b) { a < b }, equal = function (a, b) { a == b });\n\
         chain = function (a: i32, b: i32, c: i32, ab: integer(a) < integer(b),\n\
         \x20   bc: integer(b) <= integer(c)) -> Unit {\n\
         \x20   ac: integer(a) < integer(c) = _;\n\
         \x20   .Unit\n\
         };\n\
         bounds = function (x: i64) -> Unit {\n\
         \x20   low: integer_low(.Bits64) <= x = _;\n\
         \x20   high: x < integer_high(.Bits64) = _;\n\
         \x20   .Unit\n\
         };\n\
         unsigned = function (x: u16) -> Unit {\n\
         \x20   same: integer(x) == .NonNeg(x) = _;\n\
         \x20   high: integer(x) < 65536 = _;\n\
         \x20   .Unit\n\
         };\n",
    );
}

/// A sum of two signed integers owes that it is not below the lowest value
/// of its type and is below one past the highest (`lang.md` 2.12). The
/// kernel reads the `integer_operation` of each goal as the sum it names, over the
/// two values and their hypotheses.
fn the_kernel_checks_that_a_signed_sum_fits() {
    accepted_over_the_library(
        "signed_sum",
        "sum = function (\n\
         \x20   x: i8, y: i8,\n\
         \x20   x_low: -10 <= integer(x), x_high: integer(x) <= 10,\n\
         \x20   y_low: -10 <= integer(y), y_high: integer(y) <= 10,\n\
         ) -> i8 {\n\
         \x20   x + y\n\
         };\n\
         scaled = function (x: i32, low: -1000 <= integer(x), high: integer(x) <= 1000) -> i32 {\n\
         \x20   by = x * -5;\n\
         \x20   bound: -5000 <= integer(by) = _;\n\
         \x20   by\n\
         };\n",
    );
}

/// A division by a literal is a quotient held between two multiples
/// (`lang.md` 3.1): rounded down on an unsigned type, towards zero on a
/// signed one, and down again for a shift right. What a signed division
/// owes is a hole of function type, decided under its parameter.
fn the_kernel_checks_a_quotient_by_a_literal() {
    accepted_over_the_library(
        "quotients",
        "half = function (x: u64) -> u64 {\n\
         \x20   h = x / 2;\n\
         \x20   below: natural(h) <= natural(x) = _;\n\
         \x20   h\n\
         };\n\
         third = function (x: u32) -> u32 {\n\
         \x20   q = x / 3;\n\
         \x20   below: 3 * q <= x = _;\n\
         \x20   q\n\
         };\n\
         rest = function (x: u32) -> u32 {\n\
         \x20   r = x % 8;\n\
         \x20   below: natural(r) < 8 = _;\n\
         \x20   r\n\
         };\n\
         signed_half = function (x: i16) -> i16 {\n\
         \x20   h = x / 2;\n\
         \x20   low: -16384 <= integer(h) = _;\n\
         \x20   high: integer(h) <= 16383 = _;\n\
         \x20   h\n\
         };\n\
         signed_third = function (x: i16) -> i16 {\n\
         \x20   q = x / -3;\n\
         \x20   low: -10922 <= integer(q) = _;\n\
         \x20   high: integer(q) <= 10922 = _;\n\
         \x20   q\n\
         };\n\
         signed_rest = function (x: i16) -> i16 {\n\
         \x20   r = x % 4;\n\
         \x20   low: -3 <= integer(r) = _;\n\
         \x20   high: integer(r) <= 3 = _;\n\
         \x20   r\n\
         };\n\
         shifted = function (x: i32) -> i32 {\n\
         \x20   (result = h) = shift_right(a = x, b = 3);\n\
         \x20   low: -268435456 <= integer(h) = _;\n\
         \x20   h\n\
         };\n\
         floored = function (x: Integer, at: -7 <= x) -> Unit {\n\
         \x20   low: -4 <= int_floor(x, 2) = _;\n\
         \x20   bit: int_mod(x, 2) < 2 = _;\n\
         \x20   whole: int_floor(x, 2) * 2 + .NonNeg(int_mod(x, 2)) == x = _;\n\
         \x20   .Unit\n\
         };\n",
    );
}

/// A difference of two `u64` and then a sum with it: the sum owes that it
/// fits, which the equation the difference left and the order of the two
/// give. The kernel reads the problem and ends.
fn the_kernel_checks_a_sum_with_a_difference() {
    accepted_over_the_library(
        "sum_with_difference",
        "back = function (lower: u64, upper: u64, low: natural(lower) < natural(upper)) -> u64 {\n\
         \x20   w = upper - lower;\n\
         \x20   lower + w\n\
         };\n\
         middle = function (lower: u64, upper: u64, low: natural(lower) < natural(upper)) -> u64 {\n\
         \x20   w = upper - lower;\n\
         \x20   m = lower + w / 2;\n\
         \x20   below: natural(m) < natural(upper) = _;\n\
         \x20   m\n\
         };\n",
    );
}

/// The parameters of a goal of function type are read off the goal, after
/// the hypotheses the decided hole holds (`lang.md` 3.1): a division owes
/// `NotZero`, and its parameter comes after the scope and after what the
/// checker makes of the scope.
fn the_kernel_reads_the_parameters_of_a_goal_after_the_hypotheses() {
    accepted_over_the_library(
        "parameters_of_a_goal",
        "public third = function (x: u16, small: natural(x) < 100) -> u16 { x / 3 };\n\
         public padded = function (x: u16, small: natural(x) < 100, pad: u16) -> u16 { x / 3 };\n\
         public differ = function (\n\
         \x20   x: u16, y: u16, d: u16, other: x != y, nz: natural(d) != 0,\n\
         ) -> u16 { x / d };\n\
         public equal = function (x: u16, y: u16, same: x == y, above: 0 < natural(y)) -> u16 {\n\
         \x20   7 / x\n\
         };\n\
         kept: function (n: Natural, p: n < 3) -> n < 5 = _;\n",
    );
}

/// Two `decided` terms with the same goal are the same term, wherever each
/// was decided (`lang.md` 3.1). The read decides its bound under the scope
/// of the result, and the `_` of `any_bound` is decided one line before,
/// under a scope with one name less: both prove `NaturalLess(natural(i),
/// length(items))`, and that is what closes `same`.
fn the_kernel_reads_two_holes_of_one_goal_under_two_scopes_as_one_term() {
    accepted_over_the_library(
        "one_goal_two_scopes",
        "(Pointer, Access) = std.memory;\n\
         \n\
         get = function (\n\
         \x20   T: free Type,\n\
         \x20   solid: Solid(T),\n\
         \x20   items: List(T),\n\
         \x20   values: Pointer(Array(T, length(items))),\n\
         \x20   read: Access(values, items, part = _),\n\
         \x20   i: u64,\n\
         \x20   ok: i < length(items),\n\
         ) -> (got: T, same: got == nth(items, i, ok), read) {\n\
         \x20   any_bound = element_ignores_bound_proof(items, i, ok, _);\n\
         \x20   (got = values[i])\n\
         };\n",
    );
}

/// Two holes whose goals differ are two terms (`lang.md` 3.1). The lemma is
/// stated at `j` and the read is at `i`: its bound proves another fact, so
/// nothing closes `same`, and the program is refused before the kernel is
/// asked (LUS3002).
fn two_holes_whose_goals_differ_close_nothing() {
    let codes = lus_testkit::with_big_stack(|| {
        codes_over_the_library(
            "two_goals_one_read",
            "(Pointer, Access) = std.memory;\n\
             \n\
             get = function (\n\
             \x20   T: free Type,\n\
             \x20   solid: Solid(T),\n\
         \x20   solid: Solid(T),\n\
             \x20   items: List(T),\n\
             \x20   values: Pointer(Array(T, length(items))),\n\
             \x20   read: Access(values, items, part = _),\n\
             \x20   i: u64,\n\
             \x20   j: u64,\n\
             \x20   ok: i < length(items),\n\
             \x20   other: j < length(items),\n\
             ) -> (got: T, same: got == nth(items, j, other), read) {\n\
             \x20   any_bound = element_ignores_bound_proof(items, j, other, _);\n\
             \x20   (got = values[i])\n\
             };\n",
        )
    });
    assert_eq!(codes, vec!["LUS3002".to_string()]);
}

/// A hole stands under what the `match`es around it refined (`lang.md` 2.6,
/// 3.1). The first read leaves a branch where `got` is the element it
/// read, and the hypothesis of that branch has its type only there. The
/// bound of the second read is decided under it.
fn the_kernel_reads_the_goal_of_a_hole_under_what_a_match_refined() {
    accepted_over_the_library(
        "two_reads_one_access",
        "(Pointer, Access) = std.memory;\n\
         \n\
         public two = function (\n\
         \x20   T: free Type,\n\
         \x20   solid: Solid(T),\n\
         \x20   items: List(T),\n\
         \x20   values: Pointer(Array(T, length(items))),\n\
         \x20   read: Access(values, items, part = _),\n\
         \x20   i: u64,\n\
         \x20   j: u64,\n\
         \x20   oki: i < length(items),\n\
         \x20   okj: j < length(items),\n\
         ) -> (first: T, second: T, read) {\n\
         \x20   (first = values[i], second = values[j])\n\
         };\n",
    );
}

/// A record with a parameter left out and an array behind one of its
/// fields, as `ArrayList` of the library is.
const STACK: &str = "\
(Pointer, Access) = std.memory;

public Stack = type (items: List(u64)) {
    Stack(
        count: u64,
        capacity: u64,
        buffer: Pointer(Array(u64, capacity)),
        length_ok: count == length(items),
        capacity_ok: natural(count) <= natural(capacity),
        buffer_access: Access(buffer, append(contents(items), [.Uninitialized; sub(capacity, count)])),
    ),
};
";

/// The erased fields of a record in scope are hypotheses (`lang.md` 3.1).
/// The cut of the access to a `Stack` gives the access to its block, whose
/// content is as long as the block only by `held.length_ok` and `held.capacity_ok`
/// (2.10): the kernel reads them through the path.
fn the_kernel_reads_the_erased_fields_of_a_record_in_scope() {
    let size = format!(
        "{STACK}\n\
         public size = function (s: Pointer(Stack), held: ghost Stack, read: Access(s, held, part = _))\n\
         \x20   -> (count: u64, read) {{\n\
         \x20   (count = s.count)\n\
         }};\n"
    );
    let clear = format!(
        "{STACK}\n\
         public clear = function (s: Pointer(Stack), held: ghost Stack, access: Access(s, held))\n\
         \x20   -> (after: ghost Stack(.Nil), access: Access(s, after)) {{\n\
         \x20   mutable s.count = 0;\n\
         }};\n"
    );
    for (name, main) in [("stack_size", size), ("stack_clear", clear)] {
        let codes = lus_testkit::with_big_stack(move || codes_over_the_library(name, &main));
        assert_eq!(codes, Vec::<String>::new());
    }
}

/// `alloca` is the cell of a local whose length runs (`lang.md` 4.2): bound
/// in front of its statement, by name, as a statement of its own, under a
/// path and in a branch, it ends at the `}` of its block, and an address of
/// it may outlive the cell. Both checkers accept each.
fn an_alloca_is_the_cell_of_a_local_that_ends_with_its_block() {
    accepted_over_the_library(
        "alloca_ends_with_its_block",
        "(alloca, Pointer) = std.memory;\n\
         public bound = function (n: u64) -> u64 {\n\
         \x20   (at, access) = alloca(count = n, T = u64);\n\
         \x20   n\n\
         };\n\
         public statement = function (n: u64) -> u64 {\n\
         \x20   alloca(count = n / 2, T = u64);\n\
         \x20   n\n\
         };\n\
         public written = function (n: u64, some: 0 < natural(n)) -> u64 {\n\
         \x20   (at) = alloca(count = n, T = u64);\n\
         \x20   mutable at[0] = 7;\n\
         \x20   at[0]\n\
         };\n\
         public branch = function (n: u64) -> u64 {\n\
         \x20   match n == 0 {\n\
         \x20       .Yes { 0 }\n\
         \x20       .No {\n\
         \x20           at = alloca(count = n, T = u64).at;\n\
         \x20           n\n\
         \x20       }\n\
         \x20   }\n\
         };\n\
         public outlives = function (n: u64) -> Pointer(Array(u64, n)) {\n\
         \x20   alloca(count = n, T = u64).at\n\
         };\n",
    );
}

/// The core of an `alloca` is the cell of a local of `Array(T, natural(count))`
/// and its end, and no call of the extern (`lang.md` 4.2).
fn the_core_of_an_alloca_is_a_cell_and_its_end() {
    let std = lus_testkit::repo_root().join("std");
    let dir = std::env::temp_dir().join(format!("lus_alloca_core_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the file");
    let path = dir.join("main.lus");
    let main = "(alloca) = std.memory;\n\
                public bound = function (n: u64) -> u64 {\n\
                \x20   (at, access) = alloca(count = n, T = u64);\n\
                \x20   n\n\
                };\n";
    std::fs::write(&path, main).expect("the file to check");
    let args = vec![
        "dump".to_string(),
        "core".to_string(),
        "--root".to_string(),
        format!("std={}", std.to_string_lossy()),
        path.to_string_lossy().into_owned(),
    ];
    let (status, core) = lus_testkit::with_big_stack(move || {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let status = lus_cli::run(&args, &mut out, &mut err);
        (status, String::from_utf8_lossy(&out).into_owned())
    });
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(status, 0, "{core}");
    assert!(
        core.contains("= cell(Array(u64, natural(Bits64, n)));"),
        "{core}"
    );
    assert!(
        core.contains("= end(alloca(count = n, T = u64).frame,"),
        "{core}"
    );
    assert!(!core.contains("= alloca("), "{core}");
}

/// An `alloca` in a loop body ends at the end of each turn, before
/// `self(...)`, as the cell of any block of the body does, so the frame
/// does not grow from turn to turn (`lang.md` 4.2).
fn an_alloca_in_a_loop_body_ends_at_each_turn() {
    accepted_over_the_library(
        "alloca_in_a_loop_body",
        "(alloca) = std.memory;\n\
         public turns = function (k: u64) -> u64 {\n\
         \x20   loop (i: u64 = k) unbounded {\n\
         \x20       alloca(count = 4, T = u64);\n\
         \x20       self(i)\n\
         \x20   }\n\
         };\n",
    );
}

/// The cell of an `alloca` ends as the cell of a local does: empty, it
/// ends whatever its type, and holding a value that cannot be dropped it
/// is LUS4006 (`lang.md` 2.10 and 4.2).
fn the_cell_of_an_alloca_ends_under_the_rules_of_a_local() {
    accepted_over_the_library(
        "alloca_empty",
        "(alloca) = std.memory;\n\
         public Lin = linear type { Lin(x: u64) };\n\
         public empty = function (n: u64) -> u64 {\n\
         \x20   (at, access) = alloca(count = n, T = Lin);\n\
         \x20   n\n\
         };\n",
    );
    let codes = lus_testkit::with_big_stack(|| {
        codes_over_the_library(
            "alloca_left_full",
            "(alloca) = std.memory;\n\
             public Lin = linear type { Lin(x: u64) };\n\
             public left = function (v: Lin) -> u64 {\n\
             \x20   (at) = alloca(count = 1, T = Lin);\n\
             \x20   mutable at[0] = v;\n\
             \x20   0\n\
             };\n",
        )
    });
    assert_eq!(codes, vec!["LUS4006".to_string()]);
}

/// An array parameter is in hand in the body, and so full, also where the
/// body calls itself: the self name of the definition binds nothing and
/// is no binder of the scope (`lang.md` 2.10).
fn an_array_parameter_is_in_hand_where_the_body_calls_itself() {
    accepted_over_the_library(
        "array_passed_to_self",
        "(Pointer) = std.memory;\n\
         public pick = function (values: Array(u64, 4), k: u64) -> u64 {\n\
         \x20   match k == 0 { .Yes { values[0] } .No { self(values, k = 0) } }\n\
         };\n",
    );
}

/// An array that is a state of a loop is in hand in the body, and its
/// cells are read at an index there, though the measure of the loop is
/// found only at the end of the definition (`lang.md` 2.10 and 2.14).
fn an_array_state_of_a_loop_is_read_at_an_index() {
    accepted_over_the_library(
        "array_state_of_a_loop",
        "(Event, Host, exit, Exited) = std.effects;\n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   total: u64 = loop (i: u64 = 0, sum: u64 = 0, values: Array(u64, 4) = [1; 4]) {\n\
         \x20       match i < 4 {\n\
         \x20           .Yes {\n\
         \x20               v = values[i];\n\
         \x20               (sum = next) = add_wrap(a = sum, b = v);\n\
         \x20               self(i = i + 1, sum = next, values)\n\
         \x20           }\n\
         \x20           .No { sum }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   exit(status = total)\n\
         };\n",
    );
}

/// A list given for an array in a field of a constructor of an erased
/// type carries the proof of its length, a hole decided at the end of the
/// definition from the facts in scope (`lang.md` 2.10): the body of a
/// function whose result is erased does not run, and its unknowns there
/// are erased.
fn a_list_given_for_an_array_in_an_erased_field_owes_its_length() {
    accepted_over_the_library(
        "list_for_an_array_in_a_constructor",
        "(Valid, Reads, whole, BoundedRep, OnCells) = std.bytes;\n\
         (size) = std.memory;\n\
         public read_cells_make_valid_array = function (\n\
         \x20   T: free Type, n: Natural, bytes: List(Content(Byte)), cells: List(Content(T)),\n\
         \x20   long: length(cells) == n,\n\
         \x20   keeps: whole(layout(Array(T, n))) == .Yes,\n\
         \x20   bytes_long: length(bytes) == size(Array(T, n)),\n\
         \x20   filled: FilledCells(cells),\n\
         \x20   bounded: OnCells(function (cell) { BoundedRep(layout(T), cell) }, rep_cells(cells)),\n\
         \x20   read: Reads(layout(Array(T, n)), rep_cells(cells), bytes, 0),\n\
         ) -> Valid(Array(T, n), bytes) {\n\
         \x20   .Valid(cells, keeps, bytes_long, filled, bounded, read)\n\
         };\n",
    );
}

/// The proof that a cell is full, left out of `move_out`, is decided once
/// the token is found, and stays decided when a later statement is
/// elaborated again: a write at an index after the whole array was moved
/// out goes back over what follows it (`lang.md` 3.1 and 4.6).
fn a_write_at_an_index_after_a_move_out_keeps_the_proof_of_the_move_out() {
    accepted_over_the_library(
        "write_at_after_move_out",
        "memory = std.memory;\n\
         public f = function () -> u64 {\n\
         \x20   arr: Array(u64, 3) = [1, 2, 3];\n\
         \x20   memory.move_out(at = arr.pointer);\n\
         \x20   memory.write_at(at = arr.pointer, i = 0, value = 9);\n\
         \x20   0\n\
         };\n",
    );
}

/// A proof bound in a block is a hypothesis under the type its binding
/// declares, and the kernel reads that type as the checker did, not the
/// type of the value alone (`lang.md` section 3, "The locals").
fn a_proof_bound_in_a_block_is_read_by_its_declared_type() {
    accepted_over_the_library(
        "proof_bound_in_a_block",
        "public f = function (k1: Natural, s: Natural, at: Natural, n: Natural, room: at + .Successor(k1) * s <= n)\n\
         \x20   -> at + s <= n {\n\
         \x20   step: .Successor(k1) * s == s + k1 * s = .Reflexivity;\n\
         \x20   _\n\
         };\n",
    );
}

/// A field of a value held at `ghost` is held at `ghost` too, and is no name in
/// hand (rule 5 of `lang.md` 1.3, and 2.10): the cells of an array in it
/// are not known full, whether the checker takes the value apart for a cut
/// or the program matches on it.
fn a_field_of_a_value_held_at_zero_is_not_in_hand() {
    let cut = lus_testkit::with_big_stack(|| {
        codes_over_the_library(
            "field_of_zero_cut",
            "memory = std.memory;\n\
             (Pointer, Access) = std.memory;\n\
             Buf = type { public Buf(capacity: u64, data: Array(u64, 4)) };\n\
             demo = function (p: Pointer(Buf), held: ghost Buf, access: Access(p, held)) -> (access, got: u64) {\n\
             \x20   a = p.data.pointer;\n\
             \x20   (got = g) = memory.read(at = a);\n\
             \x20   (got = 0)\n\
             };\n",
        )
    });
    assert_eq!(cut, vec!["LUS4005".to_string()]);
    let matched = lus_testkit::with_big_stack(|| {
        codes_over_the_library(
            "field_of_zero_match",
            "Buf = type { public Buf(capacity: u64, data: Array(u64, 4)) };\n\
             demo = function (held: ghost Buf) -> u64 {\n\
             \x20   match held {\n\
             \x20       .Buf(capacity, data) {\n\
             \x20           f: Filled(data) = _;\n\
             \x20           0\n\
             \x20       }\n\
             \x20   }\n\
             };\n",
        )
    });
    assert_eq!(matched, vec!["LUS4005".to_string()]);
}

/// A goal waits on an unknown only when it reads one: in itself, or in the
/// type of a binder it mentions. A local whose type still holds an unknown
/// holds back no goal that does not read it (`lang.md` 4.6).
fn a_goal_waits_only_on_an_unknown_it_reads() {
    accepted_over_the_library(
        "goal_waits_on_what_it_reads",
        "(Pointer, Access) = std.memory;\n\
         pick = function (T: free Type, n: u64) -> Option(T) { match n == 0 { .Yes { .None } .No { .None } } };\n\
         take = function (o: u64, k: u64) -> u64 { k };\n\
         get = function (v: Pointer(u64), w: Pointer(u64), same: Equal(v, w), x: ghost u64, access: Access(w, x), n: u64)\n\
         \x20   -> (y: u64, access: Access(w, x)) {\n\
         \x20   .Some(value = got) = pick(n) else { .None { (y = 0) } };\n\
         \x20   y = v.dereference;\n\
         \x20   z = take(o = got, k = y);\n\
         \x20   (y = z)\n\
         };\n",
    );
}

/// The value of a `constant` of an array type is named in the types after it
/// as any array written out is, the list of the contents of its cells
/// (`lang.md` 2.10 and 2.15): the cell of the local holds that list, which
/// the kernel reads as the array.
fn a_const_array_is_named_as_the_contents_of_its_cells() {
    accepted_over_the_library(
        "const_array_named",
        "(Event, Host) = std.effects;\n\
         make = function () -> Array(u64, 4) { [7; 4] };\n\
         g = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) { data: Array(u64, 4) = constant make(); };\n",
    );
}

/// A `constant` whose term is closed is computed where it stands, so a read
/// of the local it fills knows its value there: the copy of the array and
/// the read of a cell take it apart by that value (`lang.md` 2.10, 2.15).
fn a_const_array_is_read_where_it_is_computed() {
    accepted_over_the_library(
        "const_array_read",
        "(Pointer) = std.memory;\n\
         (Event, Host, exit, Exited) = std.effects;\n\
         make = function () -> Array(u64, 4) { [7; 4] };\n\
         copied = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) { data: Array(u64, 4) = constant make(); x = data; };\n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   data: Array(u64, 4) = constant make();\n\
         \x20   exit(status = data[3])\n\
         };\n",
    );
}

/// A function that gives nothing and takes no token is erased (`lang.md`
/// 1.2). A call in its body that gives an array is a value of the array
/// the binding declares, and not the list of its contents (`lang.md` 2.10).
fn a_call_that_gives_an_array_in_an_erased_function_is_that_array() {
    accepted_over_the_library(
        "array_call_in_erased_function",
        "make = function (k: u64) -> Array(u64, 4) { [k; 4] };\n\
         g = function (k: u64) { data: Array(u64, 4) = make(k); x: u64 = 1; };\n",
    );
}

/// A function whose measure the checker infers calls itself through the
/// loop of its fuel, and passes every key and every type unchanged
/// (`lang.md` 2.15): `k = .Successor(k)` and a larger `T` are LUS6004 at the
/// call, `k = k` is accepted by the checker and the kernel, and a key left
/// out is not inferred.
fn a_function_with_an_inferred_measure_passes_its_keys_unchanged() {
    let head = "Pair = type (T: free Type) { Pair(a: T, b: T) };\n\
                f: function (T: free Type, x: u64, k: constant Natural, v: T) -> T;\n\
                f = function (T: free Type, x: u64, k: constant Natural, v: T) -> T {\n\
                \x20   match x == 0 { .Yes { v } .No { CALL } }\n\
                };\n";
    let codes = |name: &str, call: &str| {
        let main = head.replace("CALL", call);
        let name = name.to_string();
        lus_testkit::with_big_stack(move || codes_over_the_library(&name, &main))
    };
    assert_eq!(
        codes("key_kept", "f(x = x - 1, v, k = k)"),
        Vec::<String>::new()
    );
    assert_eq!(
        codes("key_grown", "f(x = x - 1, v, k = .Successor(k))"),
        vec!["LUS6004"]
    );
    assert_eq!(codes("key_left_out", "f(x = x - 1, v)"), vec!["LUS2002"]);
    assert_eq!(
        codes(
            "type_grown",
            "f(x = x - 1, v = Pair.Pair(a = v, b = v), k = k).a"
        ),
        vec!["LUS6004"]
    );
}

/// A cell of an array in hand holds a content that no step brings to
/// `.Initialized`, and a read inside it asks that form: the proof that the content
/// is full is taken apart by `full_content_is_initialized_filled_value`, and the access is cast to `.Initialized`
/// of its value (`lang.md` 4.6). The read of a row, of a cell of a row at an
/// index that is not known, and of a field of a record in a cell each go
/// through it.
fn a_read_inside_a_cell_of_an_array_in_hand_opens_its_content() {
    accepted_over_the_library(
        "read_inside_a_cell_in_hand",
        "(Pointer) = std.memory;\n\
         public P = type { public P(x: u64, y: u64) };\n\
         public last = function (rows: Array(Array(u64, 4), 2)) -> u64 { rows[1][3] };\n\
         public at = function (i: u64, inside: natural(i) < 2, rows: Array(Array(u64, 4), 2)) -> u64 {\n\
         \x20   rows[i][3]\n\
         };\n\
         public second = function (ps: Array(P, 2)) -> u64 { ps[1].y };\n",
    );
}

/// A part that only the call fixes, by unifying `Mark(p)` with the type of
/// `m`, asks the access to be split (`lang.md` 4.6). The statement is undone
/// before the split, which unsolves `p`: the part the split asks is written
/// with what `p` was solved to, so the split is at 1/2 and the halves are
/// joined back into the whole access the function gives.
fn a_part_the_call_fixes_is_split_after_its_statement_is_undone() {
    accepted_over_the_library(
        "part_fixed_by_the_call",
        "(Pointer, Access, Part, part_half) = std.memory;\n\
         public Mark = type (p: Part) { public Mark };\n\
         peek = function (at: Pointer(u64), v: ghost u64, p: Part, mark: Mark(p), access: Access(at, .Initialized(v), p))\n\
         \x20   -> (got: u64, access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n\
         public f = function (at: Pointer(u64), v: ghost u64, access: Access(at, .Initialized(v))) -> (got: u64, access) {\n\
         \x20   m: Mark(part_half(1)) = .Mark;\n\
         \x20   (got) = peek(at, mark = m);\n\
         \x20   (got)\n\
         };\n",
    );
}

/// An index is a call of `std.memory`, so a file that writes one reaches
/// that module with no import (`lang.md` 2.9). The edge puts none of its
/// names in scope: `Pointer` written in a type is still an unknown name.
fn a_file_that_indexes_reaches_memory_with_no_name_in_scope() {
    accepted_over_the_library(
        "index_with_no_import",
        "public first = function (x: u64) -> u64 {\n\
         \x20   cells: Array(u64, 2) = [x, 2];\n\
         \x20   cells[0]\n\
         };\n",
    );
    let codes = lus_testkit::with_big_stack(|| {
        codes_over_the_library(
            "index_names_ref",
            "public first = function (x: u64, at: Pointer(u64)) -> u64 {\n\
             \x20   cells: Array(u64, 2) = [x, 2];\n\
             \x20   cells[0]\n\
             };\n",
        )
    });
    assert_eq!(codes, vec!["LUS1004".to_string()]);
}

/// A range at an `at_offset`, cut by hand at `k`, is given back whole: the
/// checker mends the two pieces at the range they were cut from, though no
/// token covers the array around it (`lang.md` 4.6).
fn a_range_based_at_an_offset_is_mended_where_it_is_asked() {
    accepted_over_the_library(
        "range_mended_at_an_offset",
        "(Pointer, Access, Part, at_offset) = std.memory;\n\
         memory = std.memory;\n\
         public again = tracked function (\n\
         \x20   T: linear Type, n: Natural, at: Pointer(Array(T, n)), i: Natural, m: Natural, k: Natural, within: k <= m,\n\
         \x20   x: ghost Array(T, m), p: Part,\n\
         \x20   left: Access(at_offset(at, i, count = m), x, p),\n\
         ) -> (left) {\n\
         \x20   (left = front, right = rest) = memory.cut(at = at_offset(at, i, count = m), cells = x, part = p, k = k, access = left);\n\
         };\n",
    );
}

/// A range at an `at_offset`, cut by hand at 1, is asked at its first two
/// cells: no piece covers them, so the checker mends the range they are a
/// range of and cuts it again at 2, as it does over a plain array. The
/// outermost array is held by nobody here, so it is not the one mended
/// (`lang.md` 4.6).
#[test]
fn a_range_of_a_range_cut_elsewhere_is_mended_and_cut_again() {
    accepted_over_the_library(
        "range_of_a_range_cut_again",
        "(Pointer, Access, Part, at_offset) = std.memory;\n\
         memory = std.memory;\n\
         look = tracked function (T: linear Type, at: Pointer(Array(T, 2)), x: ghost Array(T, 2), p: Part, access: Access(at, x, p))\n\
         \x20   -> (access: Access(at, x, p)) {};\n\
         public again = tracked function (\n\
         \x20   T: linear Type, n: Natural, at: Pointer(Array(T, n)), i: Natural, m: Natural, two: 2 <= m,\n\
         \x20   x: ghost Array(T, m), p: Part,\n\
         \x20   left: Access(at_offset(at, i, count = m), x, p),\n\
         ) -> (left) {\n\
         \x20   (left = front, right = rest) = memory.cut(at = at_offset(at, i, count = m), cells = x, part = p, k = 1, access = left);\n\
         \x20   look(at = at_offset(at_offset(at, i, count = m), 0, count = 2));\n\
         };\n",
    );
}

/// After writes at `i` and at `j`, the cell at `i` holds 2 where `i` is `j`
/// and 1 where it is not: each side holds a value, so the read is full by
/// cases, a `match` on the split with `.Full` in each branch (`lang.md`
/// 3.1).
fn a_read_whose_sides_hold_two_values_is_full() {
    accepted_over_the_library(
        "read_of_two_sides",
        "(Pointer, Access) = std.memory;\n\
         public two = function (\n\
         \x20   at: Pointer(Array(u64, 4)),\n\
         \x20   cells: ghost Array(u64, 4),\n\
         \x20   access: Access(at, cells),\n\
         \x20   i: u64, j: u64,\n\
         \x20   ii: natural(i) < 4, jj: natural(j) < 4,\n\
         ) -> (got: u64, now: ghost Array(u64, 4), access: Access(at, now)) {\n\
         \x20   mutable at[i] = 1;\n\
         \x20   mutable at[j] = 2;\n\
         \x20   got = at[i];\n\
         \x20   (got)\n\
         };\n",
    );
}

/// Two indices that are fields of tuples, with their bounds as fields
/// beside them: the steps of the contents read those bounds as the
/// hypotheses of a hole are read, through the fields (`lang.md` 3.1), and
/// the read at `a.i` holds on both sides of `Equal(a.i, b.i)`.
fn a_bound_in_a_field_is_a_fact_of_the_steps_of_the_contents() {
    accepted_over_the_library(
        "bound_in_a_field",
        "(Pointer, Access) = std.memory;\n\
         public two = function (\n\
         \x20   at: Pointer(Array(u64, 4)),\n\
         \x20   cells: ghost Array(u64, 4),\n\
         \x20   access: Access(at, cells),\n\
         \x20   a: (i: u64, ok: natural(i) < 4),\n\
         \x20   b: (i: u64, ok: natural(i) < 4),\n\
         ) -> (got: u64, now: ghost Array(u64, 4), access: Access(at, now)) {\n\
         \x20   mutable at[a.i] = 1;\n\
         \x20   mutable at[b.i] = 1;\n\
         \x20   got = at[a.i];\n\
         \x20   (got)\n\
         };\n",
    );
}

/// The access to an array of arrays is given back as it was after a read
/// inside one of its cells: the cell still holds the value the content was
/// brought to, so the mend gives the content as it was cut, whether the
/// content was a value in hand or `contents(items)` (`lang.md` 2.10, 4.6).
fn an_array_read_inside_a_cell_is_given_back_as_it_was() {
    accepted_over_the_library(
        "read_inside_a_cell_given_back",
        "(Pointer, Access) = std.memory;\n\
         public held = function (\n\
         \x20   cells: Array(Array(u64, 2), 2),\n\
         \x20   values: Pointer(Array(Array(u64, 2), 2)),\n\
         \x20   read: Access(values, cells),\n\
         ) -> (got: u64, read) {\n\
         \x20   got = values[1][0];\n\
         \x20   (got)\n\
         };\n\
         public listed = function (\n\
         \x20   items: List(Array(u64, 2)),\n\
         \x20   values: Pointer(Array(Array(u64, 2), length(items))),\n\
         \x20   read: Access(values, contents(items)),\n\
         \x20   big: 1 < length(items),\n\
         \x20   solid: Solid(Array(u64, 2)),\n\
         ) -> (got: u64, read) {\n\
         \x20   got = values[1][0];\n\
         \x20   (got)\n\
         };\n",
    );
}

/// The default of a binder goes in where the statement of its call ends,
/// after the hypothesis that answers a proposition of the call fixed the
/// binder: `k` makes `n` 5, and the default 0 is not taken (`lang.md` 2.3).
fn a_hypothesis_fixes_a_binder_before_its_default() {
    accepted_over_the_library(
        "hypothesis_before_default",
        "public P = ghost type (n: Natural) { Mk };\n\
         f = function (n: Natural = 0, h: P(n), x: u64) -> u64 { x };\n\
         g = function (k: P(5), x: u64) -> u64 { f(x) };\n",
    );
}

/// A token whose type is stuck on an unknown is asked after the
/// propositions of its call: `s` fixes `b`, and `held` is then `Unit`
/// (`lang.md` 2.3).
fn a_token_stuck_on_an_unknown_waits_for_the_propositions() {
    accepted_over_the_library(
        "token_after_propositions",
        "public Q = linear type { Q };\n\
         public Says = ghost type (b: Bool) { Mk };\n\
         external f5: function (b: Bool, held: tracked match b { .Yes { Q } .No { Unit } }, h: Says(b), x: u64) -> u64;\n\
         by_hypothesis = function (s: Says(.No), x: u64) -> u64 { f5(x) };\n",
    );
}

/// A content a call writes for an access is elaborated again with the call,
/// after the record cut by a write is mended where the access is asked: the
/// mend compares the cells with what the call writes, not with what an
/// undone reading of it solved (`lang.md` 2.10).
fn a_content_written_in_the_call_mends_the_record_it_asks() {
    accepted_over_the_library(
        "content_written_in_the_call",
        "(Access, Pointer) = std.memory;\n\
         Point = type { Point(x: u64, y: u64) };\n\
         touch = function (T: Type, at: Pointer(T), v: ghost T, access: Access(at, v)) -> (access) { };\n\
         poke = function (at: Pointer(Point), p: ghost Point, access: Access(at, p)) -> (access: Access(at, _)) {\n\
         \x20   mutable at.y = 9;\n\
         \x20   touch(at, v = .Point(x = p.x, y = 9));\n\
         };\n",
    );
}

/// The body of a function that calls itself is a function's body when the
/// checker reads it with a fuel: a call in it that binds in front of its
/// statement stands in code, not at the top level (`lang.md` 2.2 and 2.14).
fn a_call_in_the_body_of_a_recursive_function_stands_in_code() {
    accepted_over_the_library(
        "call_in_a_recursive_body",
        "(Pointer) = std.memory;\n\
         last = function (values: Array(u64, 2)) -> u64 { values[1] };\n\
         down: function (n: u64, values: Array(u64, 2)) -> u64;\n\
         down = function (n: u64, values: Array(u64, 2)) -> u64 {\n\
         \x20   .Yes = n == 0 else { .No { down(n = n - 1, values) } };\n\
         \x20   last(values)\n\
         };\n",
    );
}

/// A member of a cycle of forward declarations that turns out an action
/// makes the run again, wherever the definition that read it as no action
/// was declared: here `mid` is declared before `later` and defined after
/// it, so its calls of `later` are bound in front of their statements
/// (rule 6 of `lang.md` 1.3, 2.7), for either order of the declarations.
fn a_late_action_is_seen_by_a_member_declared_before_it() {
    let body = "external Token: tracked Type;\n\
                external make: tracked function () -> (token: Token);\n\
                external spend: function (token: Token, x: u64) -> u64;\n\
                pair = function (a: u64, b: u64) -> u64 { a };\n";
    let calls = "mid = function (x: u64) -> u64 {\n\
                 \x20   y = pair(a = later(x), b = later(x));\n\
                 \x20   match later(x = y) == 0 { .Yes { 1 } .No { 2 } }\n\
                 };\n\
                 later = function (x: u64) -> u64 { spend(x, token = make().token) };\n";
    let first: &'static str = Box::leak(
        format!("{body}mid: function (x: u64) -> u64;\nlater: function (x: u64) -> u64;\n{calls}")
            .into_boxed_str(),
    );
    let second: &'static str = Box::leak(
        format!("{body}later: function (x: u64) -> u64;\nmid: function (x: u64) -> u64;\n{calls}")
            .into_boxed_str(),
    );
    accepted_over_the_library("late_action_declared_after", first);
    accepted_over_the_library("late_action_declared_before", second);
}

/// The length of an erased array is known in a file that imports nothing:
/// `array_length` is in the prelude with `Array` (`lang.md` 2.10).
fn the_length_of_an_erased_array_is_known_with_no_import() {
    accepted_over_the_library(
        "array_length_with_no_import",
        "joined = function (n: Natural, cells: ghost Array(u64, n), m: Natural, a: ghost Array(u64, m)) -> Unit {\n\
         \x20   b: ghost Array(u64, n + m) = append(cells, a);\n\
         \x20   .Unit\n\
         };\n",
    );
}

/// Every binder of an erased function is held at `ghost`, so an array there is
/// the list of its contents, written `ghost` or not, and it has no cell
/// (`lang.md` 1.2 and 2.10).
fn an_array_in_an_erased_function_is_a_list_and_no_cell() {
    accepted_over_the_library(
        "array_in_an_erased_function",
        "(Pointer) = std.memory;\n\
         local = function () -> Unit {\n\
         \x20   x: Array(u64, 2) = [1, 2];\n\
         \x20   same: contents([1, 2], T = u64) == x = .Reflexivity;\n\
         \x20   .Unit\n\
         };\n\
         param = function (x: Array(u64, 2), given: x == [1, 2])\n\
         \x20   -> contents([1, 2], T = u64) == x {\n\
         \x20   .Reflexivity = given;\n\
         \x20   .Reflexivity\n\
         };\n",
    );
}

/// One test for each run of the corpus, named
/// `the_kernel_refuses_nothing_the_checker_accepts::<run>`, beside the tests
/// of their own.
fn main() {
    let mut trials = vec![
        support::plain(
            "the_kernel_refuses_nothing_the_checker_accepts",
            the_kernel_refuses_nothing_the_checker_accepts,
        ),
        support::plain(
            "a_loop_over_a_closed_array_is_checked_at_once",
            a_loop_over_a_closed_array_is_checked_at_once,
        ),
        support::plain(
            "a_type_that_holds_itself_further_on_is_declared_at_once",
            a_type_that_holds_itself_further_on_is_declared_at_once,
        ),
        support::plain(
            "the_kernel_has_a_lap_of_its_own_and_the_library_checks_within_its_budget",
            the_kernel_has_a_lap_of_its_own_and_the_library_checks_within_its_budget,
        ),
        support::plain(
            "the_kernel_reads_a_mark_at_each_instance",
            the_kernel_reads_a_mark_at_each_instance,
        ),
        support::plain(
            "the_kernel_checks_a_match_on_a_call_branch_by_branch",
            the_kernel_checks_a_match_on_a_call_branch_by_branch,
        ),
        support::plain(
            "the_kernel_checks_a_hole_of_objective",
            the_kernel_checks_a_hole_of_objective,
        ),
        support::plain(
            "the_kernel_checks_a_hole_on_depth",
            the_kernel_checks_a_hole_on_depth,
        ),
        support::plain(
            "the_kernel_checks_the_depth_of_a_type_that_holds_itself",
            the_kernel_checks_the_depth_of_a_type_that_holds_itself,
        ),
        support::plain(
            "the_kernel_admits_what_stands_while_an_atomic_invariant_is_open",
            the_kernel_admits_what_stands_while_an_atomic_invariant_is_open,
        ),
        support::plain(
            "the_kernel_lets_main_leave_the_mask_of_the_first_thread",
            the_kernel_lets_main_leave_the_mask_of_the_first_thread,
        ),
        support::plain(
            "the_kernel_checks_three_hundred_holes_of_one_function",
            the_kernel_checks_three_hundred_holes_of_one_function,
        ),
        support::plain(
            "the_kernel_reads_nat_and_int_of_a_literal",
            the_kernel_reads_nat_and_int_of_a_literal,
        ),
        support::plain(
            "the_kernel_computes_closed_numbers_in_binary",
            the_kernel_computes_closed_numbers_in_binary,
        ),
        support::plain(
            "the_kernel_takes_the_branch_of_a_comparison_of_two_literals",
            the_kernel_takes_the_branch_of_a_comparison_of_two_literals,
        ),
        support::plain(
            "the_kernel_reduces_an_operation_on_two_literals",
            the_kernel_reduces_an_operation_on_two_literals,
        ),
        support::plain(
            "the_kernel_takes_the_branch_of_a_checked_form_on_two_literals",
            the_kernel_takes_the_branch_of_a_checked_form_on_two_literals,
        ),
        support::plain(
            "the_kernel_names_a_literal_through_its_cast",
            the_kernel_names_a_literal_through_its_cast,
        ),
        support::plain(
            "the_kernel_checks_that_a_sum_fits_at_every_width",
            the_kernel_checks_that_a_sum_fits_at_every_width,
        ),
        support::plain(
            "the_kernel_checks_the_order_of_a_signed_type",
            the_kernel_checks_the_order_of_a_signed_type,
        ),
        support::plain(
            "the_kernel_checks_that_a_signed_sum_fits",
            the_kernel_checks_that_a_signed_sum_fits,
        ),
        support::plain(
            "the_kernel_checks_a_quotient_by_a_literal",
            the_kernel_checks_a_quotient_by_a_literal,
        ),
        support::plain(
            "the_kernel_checks_a_sum_with_a_difference",
            the_kernel_checks_a_sum_with_a_difference,
        ),
        support::plain(
            "the_kernel_reads_the_parameters_of_a_goal_after_the_hypotheses",
            the_kernel_reads_the_parameters_of_a_goal_after_the_hypotheses,
        ),
        support::plain(
            "the_kernel_reads_two_holes_of_one_goal_under_two_scopes_as_one_term",
            the_kernel_reads_two_holes_of_one_goal_under_two_scopes_as_one_term,
        ),
        support::plain(
            "two_holes_whose_goals_differ_close_nothing",
            two_holes_whose_goals_differ_close_nothing,
        ),
        support::plain(
            "the_kernel_reads_the_goal_of_a_hole_under_what_a_match_refined",
            the_kernel_reads_the_goal_of_a_hole_under_what_a_match_refined,
        ),
        support::plain(
            "the_kernel_reads_the_erased_fields_of_a_record_in_scope",
            the_kernel_reads_the_erased_fields_of_a_record_in_scope,
        ),
        support::plain(
            "an_alloca_is_the_cell_of_a_local_that_ends_with_its_block",
            an_alloca_is_the_cell_of_a_local_that_ends_with_its_block,
        ),
        support::plain(
            "the_core_of_an_alloca_is_a_cell_and_its_end",
            the_core_of_an_alloca_is_a_cell_and_its_end,
        ),
        support::plain(
            "an_alloca_in_a_loop_body_ends_at_each_turn",
            an_alloca_in_a_loop_body_ends_at_each_turn,
        ),
        support::plain(
            "the_cell_of_an_alloca_ends_under_the_rules_of_a_local",
            the_cell_of_an_alloca_ends_under_the_rules_of_a_local,
        ),
        support::plain(
            "an_array_parameter_is_in_hand_where_the_body_calls_itself",
            an_array_parameter_is_in_hand_where_the_body_calls_itself,
        ),
        support::plain(
            "an_array_state_of_a_loop_is_read_at_an_index",
            an_array_state_of_a_loop_is_read_at_an_index,
        ),
        support::plain(
            "a_list_given_for_an_array_in_an_erased_field_owes_its_length",
            a_list_given_for_an_array_in_an_erased_field_owes_its_length,
        ),
        support::plain(
            "a_write_at_an_index_after_a_move_out_keeps_the_proof_of_the_move_out",
            a_write_at_an_index_after_a_move_out_keeps_the_proof_of_the_move_out,
        ),
        support::plain(
            "a_proof_bound_in_a_block_is_read_by_its_declared_type",
            a_proof_bound_in_a_block_is_read_by_its_declared_type,
        ),
        support::plain(
            "a_field_of_a_value_held_at_zero_is_not_in_hand",
            a_field_of_a_value_held_at_zero_is_not_in_hand,
        ),
        support::plain(
            "a_goal_waits_only_on_an_unknown_it_reads",
            a_goal_waits_only_on_an_unknown_it_reads,
        ),
        support::plain(
            "a_const_array_is_named_as_the_contents_of_its_cells",
            a_const_array_is_named_as_the_contents_of_its_cells,
        ),
        support::plain(
            "a_const_array_is_read_where_it_is_computed",
            a_const_array_is_read_where_it_is_computed,
        ),
        support::plain(
            "a_call_that_gives_an_array_in_an_erased_function_is_that_array",
            a_call_that_gives_an_array_in_an_erased_function_is_that_array,
        ),
        support::plain(
            "a_function_with_an_inferred_measure_passes_its_keys_unchanged",
            a_function_with_an_inferred_measure_passes_its_keys_unchanged,
        ),
        support::plain(
            "a_read_inside_a_cell_of_an_array_in_hand_opens_its_content",
            a_read_inside_a_cell_of_an_array_in_hand_opens_its_content,
        ),
        support::plain(
            "a_part_the_call_fixes_is_split_after_its_statement_is_undone",
            a_part_the_call_fixes_is_split_after_its_statement_is_undone,
        ),
        support::plain(
            "a_file_that_indexes_reaches_memory_with_no_name_in_scope",
            a_file_that_indexes_reaches_memory_with_no_name_in_scope,
        ),
        support::plain(
            "a_range_based_at_an_offset_is_mended_where_it_is_asked",
            a_range_based_at_an_offset_is_mended_where_it_is_asked,
        ),
        support::plain(
            "a_read_whose_sides_hold_two_values_is_full",
            a_read_whose_sides_hold_two_values_is_full,
        ),
        support::plain(
            "a_bound_in_a_field_is_a_fact_of_the_steps_of_the_contents",
            a_bound_in_a_field_is_a_fact_of_the_steps_of_the_contents,
        ),
        support::plain(
            "an_array_read_inside_a_cell_is_given_back_as_it_was",
            an_array_read_inside_a_cell_is_given_back_as_it_was,
        ),
        support::plain(
            "a_hypothesis_fixes_a_binder_before_its_default",
            a_hypothesis_fixes_a_binder_before_its_default,
        ),
        support::plain(
            "a_token_stuck_on_an_unknown_waits_for_the_propositions",
            a_token_stuck_on_an_unknown_waits_for_the_propositions,
        ),
        support::plain(
            "a_content_written_in_the_call_mends_the_record_it_asks",
            a_content_written_in_the_call_mends_the_record_it_asks,
        ),
        support::plain(
            "a_call_in_the_body_of_a_recursive_function_stands_in_code",
            a_call_in_the_body_of_a_recursive_function_stands_in_code,
        ),
        support::plain(
            "a_late_action_is_seen_by_a_member_declared_before_it",
            a_late_action_is_seen_by_a_member_declared_before_it,
        ),
        support::plain(
            "the_length_of_an_erased_array_is_known_with_no_import",
            the_length_of_an_erased_array_is_known_with_no_import,
        ),
        support::plain(
            "an_array_in_an_erased_function_is_a_list_and_no_cell",
            an_array_in_an_erased_function_is_a_list_and_no_cell,
        ),
    ];
    let runs = corpus()
        .into_iter()
        .map(|run| (run.name.clone(), run))
        .collect();
    trials.extend(support::each(
        "the_kernel_refuses_nothing_the_checker_accepts",
        runs,
        refuses_nothing_the_checker_accepts,
    ));
    support::run(trials)
}
