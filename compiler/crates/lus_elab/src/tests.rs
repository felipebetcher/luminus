//! The tests of `load`: the roots, the modules they hold, the order, and the
//! two errors of the graph. Every one but the last builds its files in memory.

use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::FileId;

use crate::files::{DiskFiles, Files, MemoryFiles, ReadError};
use crate::graph::load;
use crate::session::{Because, ModuleState, Session};

/// The two modules every file imports without saying so, empty, in a root of
/// their own.
const LIB: &[(&str, &str)] = &[("lib/prelude.lus", ""), ("lib/machine.lus", "")];

/// A run over files in memory, with no `prelude` and no `machine`.
fn bare(files: &[(&str, &str)], roots: &[&str], inputs: &[&str]) -> Session {
    let memory = MemoryFiles::with(files);
    load(&memory, &rooted(&texts(roots)), &texts(inputs))
}

/// A run over files in memory, with `lib` as the last root, so that `prelude`
/// and `machine` are found there.
fn run(files: &[(&str, &str)], roots: &[&str], inputs: &[&str]) -> Session {
    let mut memory = MemoryFiles::with(LIB);
    for (path, text) in files {
        memory.insert(path, text);
    }
    let mut roots = texts(roots);
    roots.push("lib".to_string());
    load(&memory, &rooted(&roots), &texts(inputs))
}

/// Each root named for the tests: `lib`, which holds the two silent modules,
/// is the root `std`, and any other root is named by its directory.
fn rooted(dirs: &[String]) -> Vec<(String, String)> {
    dirs.iter()
        .map(|dir| {
            let name = if dir == "lib" { "std" } else { dir.as_str() };
            (
                name.rsplit('/').next().unwrap_or(name).to_string(),
                dir.clone(),
            )
        })
        .collect()
}

fn texts(names: &[&str]) -> Vec<String> {
    names.iter().map(|name| (*name).to_string()).collect()
}

/// The modules in the order of the session.
fn names(session: &Session) -> Vec<&str> {
    session
        .modules()
        .iter()
        .map(|module| module.name.as_str())
        .collect()
}

/// The code of each error, in the order the run reports them.
fn codes(session: &Session) -> Vec<String> {
    session
        .diagnostics()
        .iter()
        .map(|diag| diag.code.to_string())
        .collect()
}

/// One data field of an error as plain text, and its entries when it is a list.
fn field(diag: &Diagnostic, key: &str) -> Vec<String> {
    let Some((_, value)) = diag.data.iter().find(|(name, _)| *name == key) else {
        return Vec::new();
    };
    match value {
        Data::Str(text) => vec![text.clone()],
        Data::List(items) => items
            .iter()
            .map(|item| match item {
                Data::Str(text) => text.clone(),
                other => format!("{other:?}"),
            })
            .collect(),
        other => vec![format!("{other:?}")],
    }
}

/// The state of the module of that name.
fn state(session: &Session, name: &str) -> ModuleState {
    session
        .module_by_name(name)
        .and_then(|id| session.module(id))
        .map_or(ModuleState::Ok, |module| module.state.clone())
}

/// The module that a module is not checked because of.
fn because(session: &Session, name: &str) -> String {
    match state(session, name) {
        ModuleState::NotChecked {
            because: Because::Module(id),
        } => session.name_of(id).to_string(),
        ModuleState::NotChecked {
            because: Because::NotFound(name),
        } => name,
        other => format!("{other:?}"),
    }
}

/// The names a module imports, in order.
fn imports(session: &Session, name: &str) -> Vec<String> {
    session
        .module_by_name(name)
        .and_then(|id| session.module(id))
        .map(|module| {
            module
                .imports
                .iter()
                .map(|import| import.module.clone())
                .collect()
        })
        .unwrap_or_default()
}

#[test]
#[ignore = "LATER: M1"]
fn the_first_root_that_has_the_module_wins() {
    let session = run(
        &[
            ("one/x.lus", ""),
            ("two/x.lus", ""),
            ("main.lus", "import x;\n"),
        ],
        &["one", "two"],
        &["main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    let x = session
        .module_by_name("x")
        .and_then(|id| session.module(id));
    assert_eq!(
        x.map(|module| session.sources.path(module.file)),
        Some("one/x.lus")
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_module_reached_twice_is_one_module() {
    let session = run(
        &[("src/a.lus", "import b;\n"), ("src/b.lus", "")],
        &["src"],
        &["src/a.lus", "src/b.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(names(&session), vec!["prelude", "machine", "b", "a"]);
    assert_eq!(session.modules().len(), 4);
}

#[test]
#[ignore = "LATER: M1"]
fn two_spellings_of_one_path_are_one_module() {
    let session = run(
        &[("src/a.lus", "")],
        &["src"],
        &["src/a.lus", "./src/a.lus", "src/deep/../a.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(names(&session), vec!["prelude", "machine", "a"]);
}

#[test]
#[ignore = "LATER: M1"]
fn a_file_is_named_by_the_root_that_holds_it_most_closely() {
    // `lus check --root . std` over a library that holds `prelude` and
    // `machine`: the closest root is `std`, so the files are `prelude`
    // and `machine`, the names their own silent imports reach them by. Named
    // by the first root they would be `std.prelude` and
    // `std.machine`, which import themselves.
    let session = bare(
        &[
            ("std/prelude.lus", ""),
            ("std/machine.lus", ""),
            ("std/hello.lus", ""),
        ],
        &["."],
        &["std"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(names(&session), vec!["prelude", "machine", "hello"]);
    assert!(
        session
            .modules()
            .iter()
            .all(|module| module.state == ModuleState::Ok),
        "{:?}",
        session
            .modules()
            .iter()
            .map(|module| (module.name.as_str(), &module.state))
            .collect::<Vec<_>>()
    );
    assert!(imports(&session, "prelude").is_empty());
    assert_eq!(imports(&session, "machine"), vec!["prelude"]);
    // The path is still the one it was reached by, below the argument.
    assert_eq!(
        session
            .module_by_name("prelude")
            .map(|id| session.path_of(id)),
        Some("std/prelude.lus")
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_module_has_the_same_name_whichever_way_it_is_reached_first() {
    // The files are read in the order of their printed path, so `main.lus`
    // comes before `src/a.lus` and `zmain.lus` after it: `a` is reached by an
    // import first in one run and by the command line first in the other.
    let by_import = run(
        &[("main.lus", "import a;\n"), ("src/a.lus", "")],
        &["", "src"],
        &["main.lus", "src/a.lus"],
    );
    let by_argument = run(
        &[("zmain.lus", "import a;\n"), ("src/a.lus", "")],
        &["", "src"],
        &["zmain.lus", "src/a.lus"],
    );
    assert!(
        by_import.diagnostics().is_empty(),
        "{:?}",
        codes(&by_import)
    );
    assert!(
        by_argument.diagnostics().is_empty(),
        "{:?}",
        codes(&by_argument)
    );
    for session in [&by_import, &by_argument] {
        let a = session
            .module_by_name("a")
            .and_then(|id| session.module(id));
        assert_eq!(
            a.map(|module| session.sources.path(module.file)),
            Some("src/a.lus")
        );
        assert_eq!(session.modules().len(), 4);
    }
    assert_eq!(names(&by_import), vec!["prelude", "machine", "a", "main"]);
    assert_eq!(
        names(&by_argument),
        vec!["prelude", "machine", "a", "zmain"]
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_root_that_is_not_a_directory_is_passed_over() {
    // `CLAUDE.md` is a file, so `CLAUDE.md/prelude.lus` is `ENOTDIR`: a root
    // with no file in it, which the next root answers for.
    let root = lus_testkit::repo_root();
    let not_a_directory = root.join("CLAUDE.md").to_string_lossy().into_owned();
    let library = root.join("std").to_string_lossy().into_owned();
    let hello = root
        .join("examples/hello.lus")
        .to_string_lossy()
        .into_owned();
    let session = load(&DiskFiles, &rooted(&[not_a_directory, library]), &[hello]);
    assert!(
        session.diagnostics().is_empty(),
        "{:?}",
        session
            .diagnostics()
            .iter()
            .map(|diag| diag.code.to_string())
            .collect::<Vec<_>>()
    );
    assert!(session.input_errors().is_empty());
    assert_eq!(names(&session).first().copied(), Some("prelude"));
    assert_eq!(names(&session).get(1).copied(), Some("machine"));
}

#[test]
#[ignore = "LATER: M1"]
fn a_path_is_made_plain_before_it_names_or_compares() {
    // `--root src/ --root lib src//main.lus`: the root of the argument is the
    // root that was given, so it is not asked twice, and the module is `main`
    // and not `.main`.
    let session = run(
        &[("src/main.lus", "import ghost;\n")],
        &["src/"],
        &["src//main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1002"]);
    assert!(
        session.module_by_name("main").is_some(),
        "{:?}",
        names(&session)
    );
    let Some(diag) = session.diagnostics().first() else {
        panic!("no error");
    };
    assert_eq!(field(diag, "tried"), vec!["src/ghost.lus", "lib/ghost.lus"]);
    // The path is printed as it was given, `//` and all.
    assert_eq!(
        session.module_by_name("main").map(|id| session.path_of(id)),
        Some("src//main.lus")
    );
}

#[test]
fn a_directory_with_no_module_in_it_is_no_error() {
    let session = run(&[("src/notes.txt", "")], &[], &["src"]);
    assert!(
        session.input_errors().is_empty(),
        "{:?}",
        session.input_errors()
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert!(session.modules().is_empty(), "{:?}", names(&session));
}

#[test]
#[ignore = "LATER: M1"]
fn two_modules_of_one_name_may_be_in_one_session() {
    // A run may check two programs, each with its own `a`. They are two
    // modules, and `module_by_name` gives the first.
    let session = run(
        &[
            ("r1/m.lus", "import a;\n"),
            ("r1/a.lus", ""),
            ("r2/a.lus", ""),
        ],
        &["r1", "r2"],
        &["r1/m.lus", "r2/a.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    // `r1/m.lus` is ready as soon as the `a` it imports is out, and its path
    // comes before `r2/a.lus`.
    assert_eq!(names(&session), vec!["prelude", "machine", "a", "m", "a"]);
    let paths: Vec<&str> = session
        .modules()
        .iter()
        .filter(|module| module.name == "a")
        .map(|module| session.sources.path(module.file))
        .collect();
    assert_eq!(paths, vec!["r1/a.lus", "r2/a.lus"]);
    assert_eq!(
        session.module_by_name("a").map(|id| session.path_of(id)),
        Some("r1/a.lus")
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_module_in_a_folder_is_reached_by_its_path() {
    let session = run(
        &[
            ("src/std/vec.lus", ""),
            ("src/main.lus", "import std.vec;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    let vec = session
        .module_by_name("std.vec")
        .and_then(|id| session.module(id));
    let Some(vec) = vec else {
        panic!("std.vec is missing: {:?}", names(&session));
    };
    assert_eq!(session.sources.path(vec.file), "src/std/vec.lus");
    assert_eq!(session.interner.get(vec.alias), "vec");
    let main = session
        .module_by_name("main")
        .and_then(|id| session.module(id));
    let last = main.and_then(|module| module.imports.last());
    assert_eq!(last.map(|import| import.module.as_str()), Some("std.vec"));
    assert_eq!(
        last.map(|import| session.interner.get(import.alias)),
        Some("vec")
    );
    assert_eq!(last.and_then(|import| import.target), Some(vec.id));
}

#[test]
#[ignore = "LATER: M1"]
fn every_module_imports_prelude_and_machine_without_saying_so() {
    let session = run(&[("src/a.lus", "")], &["src"], &["src/a.lus"]);
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(imports(&session, "a"), vec!["prelude", "machine"]);
    // The two exceptions: `prelude` imports nothing and `machine` imports
    // `prelude` only.
    assert!(imports(&session, "prelude").is_empty());
    assert_eq!(imports(&session, "machine"), vec!["prelude"]);
}

#[test]
#[ignore = "LATER: M1"]
fn a_silent_import_has_no_statement_and_names_its_module() {
    let session = run(&[("src/a.lus", "")], &["src"], &["src/a.lus"]);
    let a = session
        .module_by_name("a")
        .and_then(|id| session.module(id));
    let Some(a) = a else { panic!("a is missing") };
    assert_eq!(a.imports.len(), 2);
    assert!(a.imports.iter().all(|import| import.stmt.is_none()));
    assert_eq!(
        a.imports.first().and_then(|import| import.target),
        session.module_by_name("prelude")
    );
    assert_eq!(
        a.imports.get(1).and_then(|import| import.target),
        session.module_by_name("machine")
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_module_that_no_root_has_lists_what_it_tried() {
    let session = run(
        &[("one/main.lus", "import ghost;\n")],
        &["one", "two"],
        &["one/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1002"]);
    let Some(diag) = session.diagnostics().first() else {
        panic!("no error");
    };
    assert_eq!(field(diag, "module"), vec!["ghost"]);
    assert_eq!(
        field(diag, "tried"),
        vec!["one/ghost.lus", "two/ghost.lus", "lib/ghost.lus"]
    );
    // It points at the module path of the `import`, which is `ghost`.
    assert_eq!(diag.loc.span.start, "import ".len() as u32);
    assert_eq!(diag.loc.span.end, "import ghost".len() as u32);
    assert_eq!(because(&session, "main"), "ghost");
}

#[test]
#[ignore = "LATER: M1"]
fn a_module_in_a_folder_that_no_root_has_is_looked_for_as_a_path() {
    let session = run(
        &[("src/main.lus", "import std.vec;\n")],
        &["src"],
        &["src/main.lus"],
    );
    let Some(diag) = session.diagnostics().first() else {
        panic!("no error");
    };
    assert_eq!(field(diag, "module"), vec!["std.vec"]);
    assert_eq!(
        field(diag, "tried"),
        vec!["src/std/vec.lus", "lib/std/vec.lus"]
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_missing_prelude_is_reported_once_at_the_start_of_the_first_file() {
    let session = bare(
        &[("src/a.lus", "import b;\n"), ("src/b.lus", "")],
        &["src"],
        &["src/a.lus"],
    );
    // One for `prelude` and one for `machine`, whatever the number of modules.
    assert_eq!(codes(&session), vec!["LUS1002", "LUS1002"]);
    let modules: Vec<String> = session
        .diagnostics()
        .iter()
        .flat_map(|diag| field(diag, "module"))
        .collect();
    assert_eq!(modules, vec!["prelude", "machine"]);
    for diag in session.diagnostics() {
        assert_eq!(diag.loc.file, FileId::new(0));
        assert_eq!(diag.loc.span.start, 0);
        assert_eq!(diag.loc.span.end, 0);
        assert_eq!(session.sources.path(diag.loc.file), "src/a.lus");
    }
    // Without the prelude nothing is checked, and the reason is the import
    // that no root answers.
    assert_eq!(because(&session, "a"), "prelude");
    assert_eq!(because(&session, "b"), "prelude");
}

#[test]
#[ignore = "LATER: M1"]
fn a_cycle_of_one_is_reported_at_the_import() {
    let session = run(&[("src/a.lus", "import a;\n")], &["src"], &["src/a.lus"]);
    assert_eq!(codes(&session), vec!["LUS1003"]);
    let Some(diag) = session.diagnostics().first() else {
        panic!("no error");
    };
    assert_eq!(field(diag, "cycle"), vec!["a", "a"]);
    assert_eq!(diag.message, "`a` imports itself");
    assert_eq!(diag.loc.span.start, 0);
    assert_eq!(diag.loc.span.end, "import a;".len() as u32);
    assert_eq!(because(&session, "a"), "a");
    // A module on a cycle comes after the ones that are ordered.
    assert_eq!(names(&session), vec!["prelude", "machine", "a"]);
}

#[test]
#[ignore = "LATER: M1"]
fn a_cycle_of_two_is_reported_once() {
    let session = run(
        &[("src/a.lus", "import b;\n"), ("src/b.lus", "import a;\n")],
        &["src"],
        &["src/a.lus", "src/b.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1003"]);
    let Some(diag) = session.diagnostics().first() else {
        panic!("no error");
    };
    assert_eq!(field(diag, "cycle"), vec!["a", "b", "a"]);
    // The import that closes the cycle is the one in `b`.
    assert_eq!(session.sources.path(diag.loc.file), "src/b.lus");
    assert_eq!(because(&session, "a"), "b");
    assert_eq!(because(&session, "b"), "a");
}

#[test]
#[ignore = "LATER: M1"]
fn a_cycle_of_three_names_the_way_round() {
    let session = run(
        &[
            ("src/a.lus", "import b;\n"),
            ("src/b.lus", "import c;\n"),
            ("src/c.lus", "import a;\n"),
        ],
        &["src"],
        &["src/a.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1003"]);
    let Some(diag) = session.diagnostics().first() else {
        panic!("no error");
    };
    assert_eq!(field(diag, "cycle"), vec!["a", "b", "c", "a"]);
    assert_eq!(session.sources.path(diag.loc.file), "src/c.lus");
    assert_eq!(
        diag.message,
        "`c` imports `a`, which reaches it again".to_string()
    );
}

#[test]
#[ignore = "LATER: M1"]
fn two_cycles_are_two_errors() {
    let session = run(
        &[
            ("src/main.lus", "import a;\nimport c;\n"),
            ("src/a.lus", "import b;\n"),
            ("src/b.lus", "import a;\n"),
            ("src/c.lus", "import d;\n"),
            ("src/d.lus", "import c;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1003", "LUS1003"]);
    let cycles: Vec<Vec<String>> = session
        .diagnostics()
        .iter()
        .map(|diag| field(diag, "cycle"))
        .collect();
    assert!(cycles.contains(&texts(&["a", "b", "a"])), "{cycles:?}");
    assert!(cycles.contains(&texts(&["c", "d", "c"])), "{cycles:?}");
    assert_eq!(because(&session, "main"), "a");
}

#[test]
#[ignore = "LATER: M1"]
fn a_module_that_only_reaches_a_cycle_is_not_checked_and_comes_last() {
    let session = run(
        &[
            ("src/main.lus", "import a;\n"),
            ("src/a.lus", "import b;\n"),
            ("src/b.lus", "import a;\n"),
            ("src/safe.lus", ""),
        ],
        &["src"],
        &["src/main.lus", "src/safe.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1003"]);
    assert_eq!(
        names(&session),
        vec!["prelude", "machine", "safe", "a", "b", "main"]
    );
    assert_eq!(state(&session, "safe"), ModuleState::Ok);
    assert_eq!(because(&session, "main"), "a");
}

#[test]
#[ignore = "LATER: M1"]
fn a_diamond_of_imports_comes_out_in_order() {
    let session = run(
        &[
            ("src/main.lus", "import b;\nimport c;\n"),
            ("src/b.lus", "import d;\n"),
            ("src/c.lus", "import d;\n"),
            ("src/d.lus", ""),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        names(&session),
        vec!["prelude", "machine", "d", "b", "c", "main"]
    );
}

#[test]
#[ignore = "LATER: M1"]
fn the_order_does_not_depend_on_the_order_of_the_inputs() {
    let files = &[
        ("src/main.lus", "import b;\nimport c;\n"),
        ("src/b.lus", "import d;\n"),
        ("src/c.lus", "import d;\n"),
        ("src/d.lus", ""),
    ];
    let one = run(files, &["src"], &["src/main.lus", "src/d.lus", "src/c.lus"]);
    let other = run(files, &["src"], &["src/c.lus", "src/d.lus", "src/main.lus"]);
    assert_eq!(names(&one), names(&other));
    let whole = run(files, &["src"], &["src"]);
    assert_eq!(names(&one), names(&whole));
}

#[test]
#[ignore = "LATER: M1"]
fn a_directory_stands_for_every_file_under_it() {
    let session = run(
        &[
            ("src/a.lus", ""),
            ("src/deep/b.lus", ""),
            ("src/notes.txt", ""),
        ],
        &[],
        &["src"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(names(&session), vec!["prelude", "machine", "a", "deep.b"]);
}

#[test]
#[ignore = "LATER: M1"]
fn a_syntax_error_two_imports_away_stops_the_modules_that_reach_it() {
    let session = run(
        &[
            ("src/main.lus", "import mid;\n"),
            ("src/mid.lus", "import broken;\n"),
            ("src/broken.lus", "x = ;\n"),
            ("src/safe.lus", ""),
        ],
        &["src"],
        &["src/main.lus", "src/safe.lus"],
    );
    // The file with the syntax error keeps its errors in the session.
    assert_eq!(codes(&session), vec!["LUS0001"]);
    assert_eq!(
        session.sources.path(
            session
                .diagnostics()
                .first()
                .map_or(FileId::new(0), |diag| diag.loc.file)
        ),
        "src/broken.lus"
    );
    assert_eq!(state(&session, "broken"), ModuleState::SyntaxErrors);
    assert_eq!(because(&session, "mid"), "broken");
    assert_eq!(because(&session, "main"), "mid");
    assert_eq!(state(&session, "safe"), ModuleState::Ok);
    assert_eq!(state(&session, "prelude"), ModuleState::Ok);
}

#[test]
#[ignore = "LATER: M1"]
fn an_import_after_a_definition_still_counts_as_an_import() {
    let session = run(
        &[("src/main.lus", "x = 1;\nimport b;\n"), ("src/b.lus", "")],
        &["src"],
        &["src/main.lus"],
    );
    // LUS0006 from the parser, and the import is read all the same.
    assert_eq!(codes(&session), vec!["LUS0006"]);
    assert_eq!(imports(&session, "main"), vec!["prelude", "machine", "b"]);
    assert!(session.module_by_name("b").is_some());
    let main = session
        .module_by_name("main")
        .and_then(|id| session.module(id));
    assert_eq!(
        main.and_then(|module| module.imports.last())
            .and_then(|import| import.target),
        session.module_by_name("b")
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_file_of_the_command_line_that_cannot_be_read_is_kept_aside() {
    let session = run(&[("src/a.lus", "")], &["src"], &["src/a.lus", "src/no.lus"]);
    assert_eq!(session.input_errors().len(), 1);
    let Some(error) = session.input_errors().first() else {
        panic!("no error");
    };
    assert_eq!(error.path, "src/no.lus");
    assert_eq!(error.reason, "not found");
    assert_eq!(names(&session), vec!["prelude", "machine", "a"]);
}

/// Files in memory where a second directory leads to the files of the first,
/// as a link does on the disk, so that two paths have one identity.
struct Linked {
    files: MemoryFiles,
    /// The directory that stands for `real`.
    link: String,
    /// The directory the files are really in.
    real: String,
}

impl Linked {
    /// The path with the link on it replaced by the directory it stands for.
    fn behind(&self, path: &str) -> String {
        match path.strip_prefix(self.link.as_str()) {
            Some(below) => format!("{}{below}", self.real),
            None => path.to_string(),
        }
    }
}

impl Files for Linked {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        self.files.read(&self.behind(path))
    }

    fn identity(&self, path: &str) -> Option<String> {
        self.files.identity(&self.behind(path))
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        self.files.list(&self.behind(dir))
    }
}

#[test]
#[ignore = "LATER: M1"]
fn two_paths_that_lead_to_one_file_are_one_module() {
    let mut files = MemoryFiles::with(LIB);
    files.insert("src/a.lus", "");
    files.insert("src/main.lus", "import a;\n");
    let linked = Linked {
        files,
        link: "link/".to_string(),
        real: "src/".to_string(),
    };
    // `link/a.lus` is read first, so it is the path the run prints, and the
    // `import a;` of `src/main.lus` finds that same module again.
    let session = load(
        &linked,
        &rooted(&texts(&["src", "lib"])),
        &texts(&["link/a.lus", "src/main.lus"]),
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(names(&session), vec!["prelude", "machine", "a", "main"]);
    let a = session
        .module_by_name("a")
        .and_then(|id| session.module(id));
    let Some(a) = a else { panic!("a is missing") };
    assert_eq!(session.sources.path(a.file), "link/a.lus");
    assert_eq!(session.module_of_file(a.file), Some(a.id));
    let main = session
        .module_by_name("main")
        .and_then(|id| session.module(id));
    assert_eq!(
        main.and_then(|module| module.imports.last())
            .and_then(|import| import.target),
        Some(a.id)
    );
}

/// Files in memory where one path is there and cannot be read, to try what a
/// module with a bad file gives.
struct Broken {
    files: MemoryFiles,
    bad: String,
}

impl Files for Broken {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if path == self.bad {
            return Err(ReadError::NotUtf8);
        }
        self.files.read(path)
    }

    fn identity(&self, path: &str) -> Option<String> {
        if path == self.bad {
            return Some(path.to_string());
        }
        self.files.identity(path)
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        self.files.list(dir)
    }
}

#[test]
#[ignore = "LATER: M1"]
fn a_module_whose_file_cannot_be_read_says_why() {
    let mut files = MemoryFiles::with(LIB);
    files.insert("src/main.lus", "import bad;\n");
    let broken = Broken {
        files,
        bad: "src/bad.lus".to_string(),
    };
    let session = load(
        &broken,
        &rooted(&texts(&["src", "lib"])),
        &texts(&["src/main.lus"]),
    );
    assert_eq!(codes(&session), vec!["LUS1002"]);
    let Some(diag) = session.diagnostics().first() else {
        panic!("no error");
    };
    assert_eq!(field(diag, "module"), vec!["bad"]);
    // The root has the file, so no later root answers for the name: the
    // reason ends the list.
    assert_eq!(field(diag, "tried"), vec!["src/bad.lus", "not UTF-8"]);
    assert_eq!(because(&session, "main"), "bad");
}

#[test]
#[ignore = "LATER: M1"]
fn the_library_of_the_repository_is_read_from_the_disk() {
    let root = lus_testkit::repo_root();
    let library = root.join("std").to_string_lossy().into_owned();
    let examples = root.join("examples").to_string_lossy().into_owned();
    let roots = [library.clone()];
    let session = load(&DiskFiles, &rooted(&roots), &[library, examples]);
    assert!(
        session.input_errors().is_empty(),
        "{:?}",
        session.input_errors()
    );
    assert!(
        session.diagnostics().is_empty(),
        "{:?}",
        session
            .diagnostics()
            .iter()
            .map(|diag| (diag.code.to_string(), session.sources.path(diag.loc.file)))
            .collect::<Vec<_>>()
    );
    assert_eq!(session.modules().len(), 11, "{:?}", names(&session));
    assert_eq!(names(&session).first().copied(), Some("prelude"));
    assert_eq!(names(&session).get(1).copied(), Some("machine"));
    assert!(
        session
            .modules()
            .iter()
            .all(|module| module.state == ModuleState::Ok),
        "{:?}",
        names(&session)
    );
    // The file of `examples` is a module of the root it sits in.
    assert!(session.module_by_name("binary_search").is_some());
    let vec = session
        .module_by_name("vec")
        .and_then(|id| session.module(id));
    assert_eq!(
        vec.map(|module| session.sources.path(module.file)),
        Some(format!("{}/vec.lus", root.join("std").display()).as_str())
    );
}

#[test]
fn a_path_from_a_root_name_that_reaches_no_file_is_no_edge() {
    // `std` is a definition of the file here, so `std.first` is a field path;
    // `std.vecc.push` names no file either. Neither is the graph's to report.
    let session = run(
        &[(
            "src/main.lus",
            "std: P = .Mk(.Zero);\nf = function (n: Nat) -> Nat { std.first };\nx = std.vecc.push;\n",
        )],
        &["src"],
        &["src/main.lus"],
    );
    assert!(codes(&session).is_empty(), "{:?}", codes(&session));
    assert_eq!(state(&session, "src.main"), ModuleState::Ok);
    assert_eq!(
        imports(&session, "src.main"),
        vec!["std.prelude", "std.machine"]
    );
}

#[test]
fn a_path_from_a_root_name_that_reaches_a_file_is_an_edge() {
    let session = run(
        &[("src/main.lus", "x = std.vec.push;\n"), ("lib/vec.lus", "")],
        &["src"],
        &["src/main.lus"],
    );
    assert!(codes(&session).is_empty(), "{:?}", codes(&session));
    assert_eq!(
        imports(&session, "src.main"),
        vec!["std.prelude", "std.machine", "std.vec"]
    );
}
