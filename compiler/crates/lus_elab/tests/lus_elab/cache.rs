//! The cache of checking, as the driver hands it to the elaborator: a run
//! given one keeps what a later run of the same sources takes, and that run
//! makes what a run with no cache makes, a program refused included. Under
//! `verify` a run takes nothing and finds no difference from what it would
//! have taken.

use std::path::{Path, PathBuf};
use std::rc::Rc;

use lus_diag::codes;
use lus_diag::diagnostic::Diagnostic;
use lus_elab::kept::{Cache, identity};
use lus_elab::{dump, passes, top};

use crate::elab_lib;
use crate::std_lib;

/// A program over the library: an example of the repository, with loops
/// that are elaborated again with a fuel, matches and calls of the library.
fn main_text() -> String {
    let path = lus_testkit::repo_root().join("examples/binary_search.lus");
    std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// A store of its own for one test, empty.
fn store_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lus-cache-test-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

/// The cache over `dir` in `mode`.
fn cache(dir: &Path, mode: lus_cache::Mode) -> Option<Rc<Cache>> {
    Cache::open(&lus_cache::Config {
        mode,
        dir: dir.to_path_buf(),
        identity: identity(),
        read_only: Vec::new(),
        say: false,
    })
}

/// What one run over the library and `main.lus` left: its errors, each
/// with its places, and the dump of the core of `main.lus`.
#[derive(Debug, PartialEq, Eq)]
struct Made {
    diagnostics: Vec<Diagnostic>,
    dump: String,
}

/// Elaborates `main` beside the library, given the cache over a directory
/// in a mode or none, and runs the passes over its core: what it made, the
/// differences a run under `verify` found, and whether the store holds
/// entries after it.
fn run(main: &str, dir: Option<(PathBuf, lus_cache::Mode)>) -> (Made, Vec<String>, bool) {
    run_beside(&[], main, dir)
}

/// The same with more modules beside the library: each is a path under
/// `lib/` and its text.
fn run_beside(
    beside: &[(&str, String)],
    main: &str,
    dir: Option<(PathBuf, lus_cache::Mode)>,
) -> (Made, Vec<String>, bool) {
    let mut files = std_lib::library();
    files.extend(
        beside
            .iter()
            .map(|(path, text)| (path.to_string(), text.clone())),
    );
    files.push(("main.lus".to_string(), main.to_string()));
    lus_testkit::with_big_stack(move || {
        let files: Vec<(&str, &str)> = files
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_str()))
            .collect();
        let session = elab_lib::session(&files);
        let cache = dir.and_then(|(dir, mode)| cache(&dir, mode));
        let mut run = top::elaborate_each(&session, cache.clone(), &mut |_, _, _| {});
        let dump = match session.module_by_name("main") {
            Some(module) => dump::print_module(&mut run, module),
            None => String::new(),
        };
        let mut diagnostics = run.diagnostics().to_vec();
        diagnostics.extend(passes::run(&mut run));
        let made = Made { diagnostics, dump };
        let differences = cache
            .as_ref()
            .map(|cache| cache.take_differences())
            .unwrap_or_default();
        let kept = cache
            .as_ref()
            .is_some_and(|cache| cache.store().has_rows(lus_cache::Table::Statement));
        (made, differences, kept)
    })
}

#[test]
fn a_run_again_with_the_cache_makes_what_a_run_with_none_makes() {
    let dir = store_dir("again");
    let main = main_text();
    let (none, _, _) = run(&main, None);
    assert_eq!(none.diagnostics, Vec::new(), "{}", none.dump);
    let (first, _, kept) = run(&main, Some((dir.clone(), lus_cache::Mode::On)));
    assert!(kept, "the first run kept nothing");
    assert_eq!(first, none);
    let (again, _, _) = run(&main, Some((dir.clone(), lus_cache::Mode::On)));
    assert_eq!(again, none);
    // Under `verify` the run takes nothing, and what it makes is what the
    // cache would have given.
    let (verified, differences, _) = run(&main, Some((dir.clone(), lus_cache::Mode::Verify)));
    assert_eq!(verified, none);
    assert_eq!(differences, Vec::<String>::new());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_program_with_an_error_is_refused_again_with_the_cache() {
    let dir = store_dir("refused");
    let main = main_text();
    let wrong = main.replacen("count = 9,", "count = true,", 1);
    assert_ne!(wrong, main);
    let (none, _, _) = run(&wrong, None);
    assert!(!none.diagnostics.is_empty(), "the program is accepted");
    let _ = run(&main, Some((dir.clone(), lus_cache::Mode::On)));
    let (first, _, _) = run(&wrong, Some((dir.clone(), lus_cache::Mode::On)));
    assert_eq!(first, none);
    let (again, _, _) = run(&wrong, Some((dir.clone(), lus_cache::Mode::On)));
    assert_eq!(again, none);
    let (verified, differences, _) = run(&wrong, Some((dir.clone(), lus_cache::Mode::Verify)));
    assert_eq!(verified, none);
    assert_eq!(differences, Vec::<String>::new());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_universe_cycle_is_shown_again_where_it_closes() {
    let dir = store_dir("cycle");
    // `Big` is `Type` itself, and `same`, of type `Big`, is `Big`: a level
    // one above itself (`lang.md` 1.4). The cycle is found once every
    // statement is made, and a run that takes the statement shows it at
    // the places a run that elaborates it does.
    let main = "bad = { Big = Type; same: Big = Big; same };\n";
    let (none, _, _) = run(main, None);
    assert!(
        none.diagnostics
            .iter()
            .any(|diag| diag.code == codes::UNIVERSE_CYCLE),
        "{:?}",
        none.diagnostics
    );
    let (first, _, _) = run(main, Some((dir.clone(), lus_cache::Mode::On)));
    assert_eq!(first, none);
    let (again, _, _) = run(main, Some((dir.clone(), lus_cache::Mode::On)));
    assert_eq!(again, none);
    let (verified, differences, _) = run(main, Some((dir.clone(), lus_cache::Mode::Verify)));
    assert_eq!(verified, none);
    assert_eq!(differences, Vec::<String>::new());
    let _ = std::fs::remove_dir_all(&dir);
}

/// Runs `main` beside `before` with the cache, then beside `after`, the
/// same modules with one edited, which a run with no cache refuses with
/// `code`: the run that takes what it can from the first refuses it so.
fn edited(
    name: &str,
    before: &[(&str, String)],
    after: &[(&str, String)],
    main: &str,
    code: lus_diag::codes::Code,
) {
    let dir = store_dir(name);
    let (first, _, _) = run_beside(before, main, Some((dir.clone(), lus_cache::Mode::On)));
    assert_eq!(first.diagnostics, Vec::new(), "{}", first.dump);
    let (none, _, _) = run_beside(after, main, None);
    assert_eq!(
        none.diagnostics
            .iter()
            .map(|diag| diag.code)
            .collect::<Vec<_>>(),
        vec![code],
        "{:?}",
        none.diagnostics
    );
    let (again, _, _) = run_beside(after, main, Some((dir.clone(), lus_cache::Mode::On)));
    assert_eq!(again, none);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn what_never_reduces_is_read_again_through_what_a_proof_mentions() {
    // `k` calls an `extern` with no equation, so it never reduces, and so
    // do `h` and `g`, which mention it in a proof, and `e`, which calls `g`:
    // `e(x = 3)` is no closed computation. Once `k` reduces, it is one, and
    // takes `const` (`lang.md` 2.15). No statement but `k`'s is edited, and
    // the one that reads what `e` is, two modules away from `h`, is read
    // again.
    let k = |body: &str| {
        format!(
            "public external tick: function (x: u64) -> u64;\n\
             public k = function (x: u64) -> u64 {{ {body} }};\n"
        )
    };
    let rest = [
        (
            "lib/closed_b.lus",
            "public h = function (x: u64) -> u64 {\n\
             same: std.closed_a.k == std.closed_a.k = .Reflexivity;\n x\n};\n"
                .to_string(),
        ),
        (
            "lib/closed_c.lus",
            "public g = function (x: u64) -> u64 {\n\
             same: std.closed_b.h == std.closed_b.h = .Reflexivity;\n x\n};\n"
                .to_string(),
        ),
        (
            "lib/closed_d.lus",
            "public e = function (x: u64) -> u64 { std.closed_c.g(x) };\n".to_string(),
        ),
    ];
    let main = "f = function (x: u64) -> u64 {\n y = std.closed_d.e(x = 3);\n x\n};\n";
    let with = |a: String| {
        let mut files = vec![("lib/closed_a.lus", a)];
        files.extend(rest.iter().cloned());
        files
    };
    edited(
        "closed",
        &with(k("tick(x)")),
        &with(k("x")),
        main,
        codes::CLOSED_COMPUTATION_WITHOUT_CONST,
    );
}

#[test]
fn a_body_a_later_statement_gives_is_read_again() {
    // `g` is declared, then given its body by a later statement. `main`
    // reads that body through `r.g` and `c.k`, and names neither module
    // of `g`: what it read is the body, which is no part of the statement
    // that declared `g`.
    let b = |body: &str| {
        format!(
            "public g: function (x: u64) -> u64;\n\
             other = function (x: u64) -> u64 {{ x }};\n\
             public g = function (x: u64) -> u64 {{ {body} }};\n"
        )
    };
    let rest = [
        ("lib/later_r.lus", "public g = std.later_b.g;\n".to_string()),
        (
            "lib/later_c.lus",
            "public k = function (x: u64) -> u64 { std.later_r.g(x) };\n".to_string(),
        ),
    ];
    let main = "p: std.later_c.k(x = 1) == 1 = .Reflexivity;\n";
    let with = |b: String| {
        let mut files = vec![("lib/later_b.lus", b)];
        files.extend(rest.iter().cloned());
        files
    };
    edited(
        "later",
        &with(b("x")),
        &with(b("2")),
        main,
        codes::TYPE_MISMATCH,
    );
}

#[test]
fn a_parameter_renamed_is_read_by_a_call_by_its_name_and_by_a_copy() {
    // The hash of a type does not hold the names of its parameters, so a
    // call that gives its arguments by place does not read them. `g` is
    // `f` and takes its type with the names of its parameters, and `main`
    // calls `g` by one: renaming it in `f` refuses `main`, through `g`,
    // whose own text does not change.
    let a = |param: &str| format!("public f = function ({param}: u64) -> u64 {{ {param} }};\n");
    let rest = [("lib/copy_b.lus", "public g = std.copy_a.f;\n".to_string())];
    let main = "y = function (n: u64) -> u64 { std.copy_b.g(x = n) };\n";
    let with = |a: String| {
        let mut files = vec![("lib/copy_a.lus", a)];
        files.extend(rest.iter().cloned());
        files
    };
    edited(
        "copied",
        &with(a("x")),
        &with(a("z")),
        main,
        codes::NO_IMPLICIT_PARAMETER,
    );
}
