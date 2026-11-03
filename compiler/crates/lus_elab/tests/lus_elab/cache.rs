//! The cache of checking, as the driver hands it to the elaborator: a run
//! given one keeps what a later run of the same sources takes, and that run
//! makes what a run with no cache makes, a program refused included. Under
//! `verify` a run takes nothing and finds no difference from what it would
//! have taken.

use std::path::{Path, PathBuf};
use std::rc::Rc;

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

/// What one run over the library and `main.lus` left: the codes of its
/// errors and the dump of the core of `main.lus`.
#[derive(Debug, PartialEq, Eq)]
struct Made {
    codes: Vec<String>,
    dump: String,
}

/// Elaborates `main` beside the library, given the cache over a directory
/// in a mode or none, and runs the passes over its core: what it made, the
/// differences a run under `verify` found, and whether the store holds
/// entries after it.
fn run(main: &str, dir: Option<(PathBuf, lus_cache::Mode)>) -> (Made, Vec<String>, bool) {
    let mut files = std_lib::library();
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
        let made = Made {
            codes: diagnostics
                .iter()
                .map(|diag| diag.code.to_string())
                .collect(),
            dump,
        };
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
    assert_eq!(none.codes, Vec::<String>::new(), "{}", none.dump);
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
    assert!(!none.codes.is_empty(), "the program is accepted");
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
