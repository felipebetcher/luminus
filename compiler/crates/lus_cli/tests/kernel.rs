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

/// The codes `lus check` reports on `main.lus` of a program of several
/// files over the library under its `lib/`, written under a fresh directory.
fn codes_of(name: &str, files: &[(String, String)]) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("lus_{name}_{}", std::process::id()));
    for (file, text) in files {
        let path = dir.join(file);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("a directory for the program");
        }
        std::fs::write(&path, text).expect("a file of the program");
    }
    let std = dir.join("lib");
    let path = dir.join("main.lus");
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
    let main = &lus_testkit::program_files!("the_kernel_reads_a_mark_at_each_instance");
    let codes = lus_testkit::with_big_stack(|| codes_of("marks", main));
    assert_eq!(codes, Vec::<String>::new());
}

/// The body of a former that declares its sort is checked branch by branch
/// against the sort (rule 2 of `lang.md` 1.3): a fact and a token are both
/// members of `tracked Type`. The scrutinee is a call, which the core binds
/// in front of the `match`; on a variable the same `match` is accepted.
fn the_kernel_checks_a_match_on_a_call_branch_by_branch() {
    let main = &lus_testkit::program_files!("the_kernel_checks_a_match_on_a_call_branch_by_branch");
    let codes = lus_testkit::with_big_stack(|| codes_of("branches", main));
    assert_eq!(codes, Vec::<String>::new());
}

/// A hole of type `Objective(P)` is decided by looking at `P` (`lang.md`
/// 3.8), and its evidence says so: it is checked again by running the
/// judgment under the facts `Objective` the decision stored.
fn the_kernel_checks_a_hole_of_objective() {
    let main = &lus_testkit::program_files!("the_kernel_checks_a_hole_of_objective");
    let codes = lus_testkit::with_big_stack(|| codes_of("objective", main));
    assert_eq!(codes, Vec::<String>::new());
}

/// A hole of type `NaturalLess(depth(P), level)` is decided as one `NaturalLess(bound, level)`
/// for each bound that `P` reaches (`lang.md` 3.6), and its evidence holds
/// one proof for each, in the order the type gives them.
fn the_kernel_checks_a_hole_on_depth() {
    let main = &lus_testkit::program_files!("the_kernel_checks_a_hole_on_depth");
    let codes = lus_testkit::with_big_stack(|| codes_of("depth", main));
    assert_eq!(codes, Vec::<String>::new());
}

/// A `type` that holds itself at other parameters reaches what it reaches
/// there (`lang.md` 3.6): `Far(t, 3)` holds a `Far(t, 9)`, so the evidence
/// holds a proof for the bound 3 and one for the bound 9, in that order, and
/// the kernel accepts it.
fn the_kernel_checks_the_depth_of_a_type_that_holds_itself() {
    let main =
        &lus_testkit::program_files!("the_kernel_checks_the_depth_of_a_type_that_holds_itself");
    let codes = lus_testkit::with_big_stack(|| codes_of("depth_far", main));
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
    let one = lus_testkit::program_files!(
        "the_kernel_admits_what_stands_while_an_atomic_invariant_is_open"
    );
    let codes = lus_testkit::with_big_stack(|| codes_of("atomic_one", &one));
    assert_eq!(codes, Vec::<String>::new());
    let two = lus_testkit::program_files!(
        "the_kernel_admits_what_stands_while_an_atomic_invariant_is_open_2"
    );
    let codes = lus_testkit::with_big_stack(|| codes_of("atomic_two", &two));
    assert_eq!(codes, vec!["LUS4024".to_string()]);
}

/// The `Mask` of the first thread at `.Top` is in scope in `main` from its
/// first statement, and `main` may leave it (`lang.md` 4.2, 4.8): the one it
/// was given, and the one a call gives back.
fn the_kernel_lets_main_leave_the_mask_of_the_first_thread() {
    let untouched =
        &lus_testkit::program_files!("the_kernel_lets_main_leave_the_mask_of_the_first_thread");
    let codes = lus_testkit::with_big_stack(|| codes_of("root_left", untouched));
    assert_eq!(codes, Vec::<String>::new());
    let given_back =
        &lus_testkit::program_files!("the_kernel_lets_main_leave_the_mask_of_the_first_thread_2");
    let codes = lus_testkit::with_big_stack(|| codes_of("root_given_back", given_back));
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
fn accepted_over_the_library(name: &str, main: &str) {
    let codes = lus_testkit::with_big_stack(move || codes_over_the_library(name, main));
    assert_eq!(codes, Vec::<String>::new());
}

/// A function of three hundred statements with a hole at each: every hole
/// holds the hypotheses its certificate names and is closed over the locals
/// they mention (`lang.md` section 3), so the kernel reads at each one what
/// that hole proves and not the scope around it.
fn the_kernel_checks_three_hundred_holes_of_one_function() {
    let main = lus_testkit::program!("the_kernel_checks_three_hundred_holes_of_one_function");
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
        &lus_testkit::program!("the_kernel_reads_nat_and_int_of_a_literal"),
    );
}

/// Closed numbers compute in binary (`lang.md` 2.11): `power_of_two` of the bits
/// of a width is one number, and a difference of two `Integer` far from zero
/// is one step.
fn the_kernel_computes_closed_numbers_in_binary() {
    accepted_over_the_library(
        "closed_numbers",
        &lus_testkit::program!("the_kernel_computes_closed_numbers_in_binary"),
    );
}

/// `equal` and `less` on two literals are one side of their `Decision` (`lang.md`
/// 2.11), so a `match` on one takes its branch: each way, and by the
/// values on a signed type.
fn the_kernel_takes_the_branch_of_a_comparison_of_two_literals() {
    accepted_over_the_library(
        "literal_comparisons",
        &lus_testkit::program!("the_kernel_takes_the_branch_of_a_comparison_of_two_literals"),
    );
}

/// An operation on two literals of one type reduces to the value its
/// equation names (`lang.md` 2.11, 2.15): the sum, the product and the bits
/// are literals, and `.Reflexivity` proves what each is.
fn the_kernel_reduces_an_operation_on_two_literals() {
    accepted_over_the_library(
        "literal_operations",
        &lus_testkit::program!("the_kernel_reduces_an_operation_on_two_literals"),
    );
}

/// A checked form on two literals is `.Ok` of the value where it fits and
/// `.Error` where it does not (`lang.md` 2.15), so a `match` on one takes
/// its branch: each way, on a sum and on a division by zero.
fn the_kernel_takes_the_branch_of_a_checked_form_on_two_literals() {
    accepted_over_the_library(
        "literal_checked_forms",
        &lus_testkit::program!("the_kernel_takes_the_branch_of_a_checked_form_on_two_literals"),
    );
}

/// A literal whose length only a fact decides is cast to the array its place
/// asks (`lang.md` 3.4), and a type that names the cast names the literal
/// as the list of its cells, every one full (`lang.md` 2.10), where the
/// family names a value of a type variable too.
/// Each local array is a cell of `memory.lus`, whose write the type of the
/// access names.
fn the_kernel_names_a_literal_through_its_cast() {
    accepted_over_the_library(
        "literal_cast",
        &lus_testkit::program!("the_kernel_names_a_literal_through_its_cast"),
    );
}

/// A sum of two integers owes that it is below `power_of_two` of the bits of its
/// width (`lang.md` 2.12). The kernel reads that bound as a closed number
/// at every width, and the `natural_operation` of the goal as the sum it names, so the
/// certificate of the hole checks: at 64 bits as at 8.
fn the_kernel_checks_that_a_sum_fits_at_every_width() {
    accepted_over_the_library(
        "sums_that_fit",
        &lus_testkit::program!("the_kernel_checks_that_a_sum_fits_at_every_width"),
    );
}

/// The order of a signed type is `FixedIntegerLess` of the two values (`lang.md`
/// 2.12), and `integer(x)` has the bounds of its type (`lang.md` 3.1). The
/// kernel reads the order where its call stands, and each `integer(x)` as one
/// unknown, so the certificates of the two laws of an order check, and so
/// does one that needs the bounds.
fn the_kernel_checks_the_order_of_a_signed_type() {
    accepted_over_the_library(
        "signed_order",
        &lus_testkit::program!("the_kernel_checks_the_order_of_a_signed_type"),
    );
}

/// A sum of two signed integers owes that it is not below the lowest value
/// of its type and is below one past the highest (`lang.md` 2.12). The
/// kernel reads the `integer_operation` of each goal as the sum it names, over the
/// two values and their hypotheses.
fn the_kernel_checks_that_a_signed_sum_fits() {
    accepted_over_the_library(
        "signed_sum",
        &lus_testkit::program!("the_kernel_checks_that_a_signed_sum_fits"),
    );
}

/// A division by a literal is a quotient held between two multiples
/// (`lang.md` 3.1): rounded down on an unsigned type, towards zero on a
/// signed one, and down again for a shift right. What a signed division
/// owes is a hole of function type, decided under its parameter.
fn the_kernel_checks_a_quotient_by_a_literal() {
    accepted_over_the_library(
        "quotients",
        &lus_testkit::program!("the_kernel_checks_a_quotient_by_a_literal"),
    );
}

/// A difference of two `u64` and then a sum with it: the sum owes that it
/// fits, which the equation the difference left and the order of the two
/// give. The kernel reads the problem and ends.
fn the_kernel_checks_a_sum_with_a_difference() {
    accepted_over_the_library(
        "sum_with_difference",
        &lus_testkit::program!("the_kernel_checks_a_sum_with_a_difference"),
    );
}

/// The parameters of a goal of function type are read off the goal, after
/// the hypotheses the decided hole holds (`lang.md` 3.1): a division owes
/// `NotZero`, and its parameter comes after the scope and after what the
/// checker makes of the scope.
fn the_kernel_reads_the_parameters_of_a_goal_after_the_hypotheses() {
    accepted_over_the_library(
        "parameters_of_a_goal",
        &lus_testkit::program!("the_kernel_reads_the_parameters_of_a_goal_after_the_hypotheses"),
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
        &lus_testkit::program!(
            "the_kernel_reads_two_holes_of_one_goal_under_two_scopes_as_one_term"
        ),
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
            &lus_testkit::program!("two_holes_whose_goals_differ_close_nothing"),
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
        &lus_testkit::program!("the_kernel_reads_the_goal_of_a_hole_under_what_a_match_refined"),
    );
}

/// The erased fields of a record in scope are hypotheses (`lang.md` 3.1).
/// The cut of the access to a `Stack` gives the access to its block, whose
/// content is as long as the block only by `held.length_ok` and `held.capacity_ok`
/// (2.10): the kernel reads them through the path.
fn the_kernel_reads_the_erased_fields_of_a_record_in_scope() {
    for name in ["size", "clear"] {
        let main = lus_testkit::program!(&format!(
            "the_kernel_reads_the_erased_fields_of_a_record_in_scope_{name}"
        ));
        let name = format!("stack_{name}");
        let codes = lus_testkit::with_big_stack(move || codes_over_the_library(&name, &main));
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
        &lus_testkit::program!("an_alloca_is_the_cell_of_a_local_that_ends_with_its_block"),
    );
}

/// The core of an `alloca` is the cell of a local of `Array(T, natural(count))`
/// and its end, and no call of the extern (`lang.md` 4.2).
fn the_core_of_an_alloca_is_a_cell_and_its_end() {
    let std = lus_testkit::repo_root().join("std");
    let dir = std::env::temp_dir().join(format!("lus_alloca_core_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the file");
    let path = dir.join("main.lus");
    let main = lus_testkit::program!("the_core_of_an_alloca_is_a_cell_and_its_end");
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
        core.contains("= end(alloca(T = u64, count = n).frame,"),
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
        &lus_testkit::program!("an_alloca_in_a_loop_body_ends_at_each_turn"),
    );
}

/// The cell of an `alloca` ends as the cell of a local does: empty, it
/// ends whatever its type, and holding a value that cannot be dropped it
/// is LUS4006 (`lang.md` 2.10 and 4.2).
fn the_cell_of_an_alloca_ends_under_the_rules_of_a_local() {
    accepted_over_the_library(
        "alloca_empty",
        &lus_testkit::program!("the_cell_of_an_alloca_ends_under_the_rules_of_a_local"),
    );
    let codes = lus_testkit::with_big_stack(|| {
        codes_over_the_library(
            "alloca_left_full",
            &lus_testkit::program!("the_cell_of_an_alloca_ends_under_the_rules_of_a_local_2"),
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
        &lus_testkit::program!("an_array_parameter_is_in_hand_where_the_body_calls_itself"),
    );
}

/// An array that is a state of a loop is in hand in the body, and its
/// cells are read at an index there, though the measure of the loop is
/// found only at the end of the definition (`lang.md` 2.10 and 2.14).
fn an_array_state_of_a_loop_is_read_at_an_index() {
    accepted_over_the_library(
        "array_state_of_a_loop",
        &lus_testkit::program!("an_array_state_of_a_loop_is_read_at_an_index"),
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
        &lus_testkit::program!("a_list_given_for_an_array_in_an_erased_field_owes_its_length"),
    );
}

/// The proof that a cell is full, left out of `move_out`, is decided once
/// the token is found, and stays decided when a later statement is
/// elaborated again: a write at an index after the whole array was moved
/// out goes back over what follows it (`lang.md` 3.1 and 4.6).
fn a_write_at_an_index_after_a_move_out_keeps_the_proof_of_the_move_out() {
    accepted_over_the_library(
        "write_at_after_move_out",
        &lus_testkit::program!(
            "a_write_at_an_index_after_a_move_out_keeps_the_proof_of_the_move_out"
        ),
    );
}

/// A proof bound in a block is a hypothesis under the type its binding
/// declares, and the kernel reads that type as the checker did, not the
/// type of the value alone (`lang.md` section 3, "The locals").
fn a_proof_bound_in_a_block_is_read_by_its_declared_type() {
    accepted_over_the_library(
        "proof_bound_in_a_block",
        &lus_testkit::program!("a_proof_bound_in_a_block_is_read_by_its_declared_type"),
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
            &lus_testkit::program!("a_field_of_a_value_held_at_zero_is_not_in_hand"),
        )
    });
    assert_eq!(cut, vec!["LUS4005".to_string()]);
    let matched = lus_testkit::with_big_stack(|| {
        codes_over_the_library(
            "field_of_zero_match",
            &lus_testkit::program!("a_field_of_a_value_held_at_zero_is_not_in_hand_2"),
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
        &lus_testkit::program!("a_goal_waits_only_on_an_unknown_it_reads"),
    );
}

/// The value of a `constant` of an array type is named in the types after it
/// as any array written out is, the list of the contents of its cells
/// (`lang.md` 2.10 and 2.15): the cell of the local holds that list, which
/// the kernel reads as the array.
fn a_const_array_is_named_as_the_contents_of_its_cells() {
    accepted_over_the_library(
        "const_array_named",
        &lus_testkit::program!("a_const_array_is_named_as_the_contents_of_its_cells"),
    );
}

/// A `constant` whose term is closed is computed where it stands, so a read
/// of the local it fills knows its value there: the copy of the array and
/// the read of a cell take it apart by that value (`lang.md` 2.10, 2.15).
fn a_const_array_is_read_where_it_is_computed() {
    accepted_over_the_library(
        "const_array_read",
        &lus_testkit::program!("a_const_array_is_read_where_it_is_computed"),
    );
}

/// Each test and each comparison of floats on literals computes to `.Yes`
/// or `.No` with the claim of `floats.lus` computed at the literals as its
/// proof (`lang.md` 2.11, 3.1): at zeros of both signs, infinities, NaNs and
/// subnormal numbers of both precisions, the kernel admits each proof the
/// checker computed, and each answer is the one IEEE-754 gives.
fn a_float_test_on_literals_is_its_claim_computed() {
    accepted_over_the_library(
        "float_test_on_literals",
        &lus_testkit::program!("a_float_test_on_literals_is_its_claim_computed"),
    );
}

/// A function that gives nothing and takes no token is erased (`lang.md`
/// 1.2). A call in its body that gives an array is a value of the array
/// the binding declares, and not the list of its contents (`lang.md` 2.10).
fn a_call_that_gives_an_array_in_an_erased_function_is_that_array() {
    accepted_over_the_library(
        "array_call_in_erased_function",
        &lus_testkit::program!("a_call_that_gives_an_array_in_an_erased_function_is_that_array"),
    );
}

/// The instance binders of a cycle of forward declarations take finitely
/// many values (`lang.md` 2.15): a key passed on, swapped with another or
/// given a closed value is accepted by the checker and the kernel, and so is
/// a key computed from one that never flows back into it. A key that grows,
/// through another definition or by `k / 2` at each turn, and a type that
/// grows through another definition, are LUS6004 at the call, with a
/// written fuel as with an inferred one.
fn instance_binders_of_a_cycle_take_finitely_many_values() {
    let codes = |name: &str| {
        let main = lus_testkit::program!(&format!(
            "instance_binders_of_a_cycle_take_finitely_many_values_{name}"
        ));
        let name = format!("instances_{name}");
        lus_testkit::with_big_stack(move || codes_over_the_library(&name, &main))
    };
    for kept in ["copy", "swap", "closed", "apart"] {
        assert_eq!(codes(kept), Vec::<String>::new(), "{kept}");
    }
    for grown in ["key_grown", "key_shrunk", "type_grown"] {
        assert_eq!(codes(grown), vec!["LUS6004"], "{grown}");
    }
}

/// A function whose measure the checker infers calls itself through the
/// loop of its fuel, and passes every key and every type unchanged, since
/// the function the checker makes is compiled once per instance of the
/// definition (`lang.md` 2.15): `k = .Successor(k)` and a larger `T` are
/// LUS6004 at the call, `k = k` is accepted by the checker and the kernel,
/// and a key left out is not inferred: it is LUS2054 at its declaration and
/// LUS2002 at the call.
fn a_function_with_an_inferred_measure_passes_its_keys_unchanged() {
    // `f` calls itself with the arguments of each case.
    let codes = |name: &str| {
        let main = lus_testkit::program!(&format!(
            "a_function_with_an_inferred_measure_passes_its_keys_unchanged_{name}"
        ));
        let name = name.to_string();
        lus_testkit::with_big_stack(move || codes_over_the_library(&name, &main))
    };
    assert_eq!(codes("key_kept"), Vec::<String>::new());
    assert_eq!(codes("key_grown"), vec!["LUS6004"]);
    assert_eq!(codes("key_left_out"), vec!["LUS2002", "LUS2054"]);
    assert_eq!(codes("type_grown"), vec!["LUS6004"]);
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
        &lus_testkit::program!("a_read_inside_a_cell_of_an_array_in_hand_opens_its_content"),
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
        &lus_testkit::program!("a_part_the_call_fixes_is_split_after_its_statement_is_undone"),
    );
}

/// An index is a call of `std.memory`, so a file that writes one reaches
/// that module with no import (`lang.md` 2.9). The edge puts none of its
/// names in scope: `Pointer` written in a type is still an unknown name.
fn a_file_that_indexes_reaches_memory_with_no_name_in_scope() {
    accepted_over_the_library(
        "index_with_no_import",
        &lus_testkit::program!("a_file_that_indexes_reaches_memory_with_no_name_in_scope"),
    );
    let codes = lus_testkit::with_big_stack(|| {
        codes_over_the_library(
            "index_names_ref",
            &lus_testkit::program!("a_file_that_indexes_reaches_memory_with_no_name_in_scope_2"),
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
        &lus_testkit::program!("a_range_based_at_an_offset_is_mended_where_it_is_asked"),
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
        &lus_testkit::program!("a_range_of_a_range_cut_elsewhere_is_mended_and_cut_again"),
    );
}

/// After writes at `i` and at `j`, the cell at `i` holds 2 where `i` is `j`
/// and 1 where it is not: each side holds a value, so the read is full by
/// cases, a `match` on the split with `.Full` in each branch (`lang.md`
/// 3.1).
fn a_read_whose_sides_hold_two_values_is_full() {
    accepted_over_the_library(
        "read_of_two_sides",
        &lus_testkit::program!("a_read_whose_sides_hold_two_values_is_full"),
    );
}

/// Two indices that are fields of tuples, with their bounds as fields
/// beside them: the steps of the contents read those bounds as the
/// hypotheses of a hole are read, through the fields (`lang.md` 3.1), and
/// the read at `a.i` holds on both sides of `Equal(a.i, b.i)`.
fn a_bound_in_a_field_is_a_fact_of_the_steps_of_the_contents() {
    accepted_over_the_library(
        "bound_in_a_field",
        &lus_testkit::program!("a_bound_in_a_field_is_a_fact_of_the_steps_of_the_contents"),
    );
}

/// The access to an array of arrays is given back as it was after a read
/// inside one of its cells: the cell still holds the value the content was
/// brought to, so the mend gives the content as it was cut, whether the
/// content was a value in hand or `contents(items)` (`lang.md` 2.10, 4.6).
fn an_array_read_inside_a_cell_is_given_back_as_it_was() {
    accepted_over_the_library(
        "read_inside_a_cell_given_back",
        &lus_testkit::program!("an_array_read_inside_a_cell_is_given_back_as_it_was"),
    );
}

/// The default of a binder goes in where the statement of its call ends,
/// after the hypothesis that answers a proposition of the call fixed the
/// binder: `k` makes `n` 5, and the default 0 is not taken (`lang.md` 2.3).
fn a_hypothesis_fixes_a_binder_before_its_default() {
    accepted_over_the_library(
        "hypothesis_before_default",
        &lus_testkit::program!("a_hypothesis_fixes_a_binder_before_its_default"),
    );
}

/// A token whose type is stuck on an unknown is asked after the
/// propositions of its call: `s` fixes `b`, and `held` is then `Unit`
/// (`lang.md` 2.3).
fn a_token_stuck_on_an_unknown_waits_for_the_propositions() {
    accepted_over_the_library(
        "token_after_propositions",
        &lus_testkit::program!("a_token_stuck_on_an_unknown_waits_for_the_propositions"),
    );
}

/// A content a call writes for an access is elaborated again with the call,
/// after the record cut by a write is mended where the access is asked: the
/// mend compares the cells with what the call writes, not with what an
/// undone reading of it solved (`lang.md` 2.10).
fn a_content_written_in_the_call_mends_the_record_it_asks() {
    accepted_over_the_library(
        "content_written_in_the_call",
        &lus_testkit::program!("a_content_written_in_the_call_mends_the_record_it_asks"),
    );
}

/// The body of a function that calls itself is a function's body when the
/// checker reads it with a fuel: a call in it that binds in front of its
/// statement stands in code, not at the top level (`lang.md` 2.2 and 2.14).
fn a_call_in_the_body_of_a_recursive_function_stands_in_code() {
    accepted_over_the_library(
        "call_in_a_recursive_body",
        &lus_testkit::program!("a_call_in_the_body_of_a_recursive_function_stands_in_code"),
    );
}

/// A member of a cycle of forward declarations that turns out an action
/// makes the run again, wherever the definition that read it as no action
/// was declared: here `mid` is declared before `later` and defined after
/// it, so its calls of `later` are bound in front of their statements
/// (rule 6 of `lang.md` 1.3, 2.7), for either order of the declarations.
fn a_late_action_is_seen_by_a_member_declared_before_it() {
    // `mid` and `later` are declared ahead, in either order.
    let first = lus_testkit::program!("a_late_action_is_seen_by_a_member_declared_before_it");
    let second = lus_testkit::program!("a_late_action_is_seen_by_a_member_declared_before_it_2");
    accepted_over_the_library("late_action_declared_after", &first);
    accepted_over_the_library("late_action_declared_before", &second);
}

/// The length of an erased array is known in a file that imports nothing:
/// `array_length` is in the prelude with `Array` (`lang.md` 2.10).
fn the_length_of_an_erased_array_is_known_with_no_import() {
    accepted_over_the_library(
        "array_length_with_no_import",
        &lus_testkit::program!("the_length_of_an_erased_array_is_known_with_no_import"),
    );
}

/// Every binder of an erased function is held at `ghost`, so an array there is
/// the list of its contents, written `ghost` or not, and it has no cell
/// (`lang.md` 1.2 and 2.10).
fn an_array_in_an_erased_function_is_a_list_and_no_cell() {
    accepted_over_the_library(
        "array_in_an_erased_function",
        &lus_testkit::program!("an_array_in_an_erased_function_is_a_list_and_no_cell"),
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
            "a_float_test_on_literals_is_its_claim_computed",
            a_float_test_on_literals_is_its_claim_computed,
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
            "instance_binders_of_a_cycle_take_finitely_many_values",
            instance_binders_of_a_cycle_take_finitely_many_values,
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
