//! The tests of `load`: the roots, the modules they hold, the paths from a
//! root, the order, and the two errors of the graph. Every one but the last
//! builds its files in memory.

use lus_backend::layout::Target;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::FileId;

use crate::files::{DiskFiles, Files, MemoryFiles, ReadError};
use crate::graph::{RootClash, load, root_clash};
use crate::session::{Because, ModuleState, Session};

/// The two modules every file has without saying so, empty, in the root
/// `std`.
const LIB: &[(&str, &str)] = &[("lib/prelude.lus", ""), ("lib/fixed_integers.lus", "")];

/// A run over files in memory, with no root `std`, so with no prelude.
fn bare(files: &[(&str, &str)], roots: &[(&str, &str)], inputs: &[&str]) -> Session {
    let memory = MemoryFiles::with(files);
    load(&memory, &named(roots), &texts(inputs))
}

/// A run over files in memory, with `lib` as the root `std` after the
/// others, so that `std.prelude` and `std.fixed_integers` are found there.
fn run(files: &[(&str, &str)], roots: &[(&str, &str)], inputs: &[&str]) -> Session {
    let mut memory = MemoryFiles::with(LIB);
    for (path, text) in files {
        memory.insert(path, text);
    }
    let mut roots = named(roots);
    roots.push(("std".to_string(), "lib".to_string()));
    load(&memory, &roots, &texts(inputs))
}

/// A run of files under the one root `src`, with the library.
fn src(files: &[(&str, &str)], inputs: &[&str]) -> Session {
    run(files, &[("src", "src")], inputs)
}

fn named(roots: &[(&str, &str)]) -> Vec<(String, String)> {
    roots
        .iter()
        .map(|(name, dir)| ((*name).to_string(), (*dir).to_string()))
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

/// The one error of the run.
fn only(session: &Session) -> &Diagnostic {
    match session.diagnostics() {
        [diag] => diag,
        other => panic!("one error was expected, and there are {}", other.len()),
    }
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

/// The text an error points at.
fn pointed<'a>(session: &'a Session, diag: &Diagnostic) -> &'a str {
    session
        .sources
        .text(diag.loc.file)
        .get(diag.loc.span.range())
        .unwrap_or("")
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

/// The modules a module reaches, in order.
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
fn a_module_reached_twice_is_one_module() {
    let session = src(
        &[("src/a.lus", "b = src.b;\n"), ("src/b.lus", "")],
        &["src/a.lus", "src/b.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        names(&session),
        vec!["std.prelude", "std.fixed_integers", "src.b", "src.a"]
    );
}

#[test]
fn two_spellings_of_one_path_are_one_module() {
    let session = src(
        &[("src/a.lus", "")],
        &["src/a.lus", "./src/a.lus", "src/deep/../a.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        names(&session),
        vec!["std.prelude", "std.fixed_integers", "src.a"]
    );
}

#[test]
fn a_file_under_two_roots_is_named_by_the_deepest() {
    // `top` holds `src`, which is a root of its own: the file is `src.a`
    // however it is reached, by the command line or by a path through `top`.
    let files = &[("src/a.lus", ""), ("main.lus", "a = top.src.a;\n")];
    for roots in [
        &[("top", ""), ("src", "src")][..],
        &[("src", "src"), ("top", "")][..],
    ] {
        let session = run(files, roots, &["main.lus", "src/a.lus"]);
        assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
        assert!(
            session.module_by_name("src.a").is_some(),
            "{:?}",
            names(&session)
        );
        assert_eq!(session.modules().len(), 4, "{:?}", names(&session));
        assert_eq!(
            imports(&session, "top.main").last().map(String::as_str),
            Some("top.src.a")
        );
    }
}

#[test]
fn a_root_that_is_a_file_holds_no_module() {
    let session = run(
        &[("notes.lus", ""), ("src/main.lus", "x = bad.x;\n")],
        &[("src", "src"), ("bad", "notes.lus")],
        &["src/main.lus"],
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1002");
    assert_eq!(diag.message, "`bad` has no `x`");
    assert_eq!(field(diag, "directory"), vec!["notes.lus"]);
}

#[test]
fn a_path_is_made_plain_before_it_names_or_compares() {
    // `--root src=src/ src//main.lus`: the module is `src.main` and not
    // `src..main`, and the directory looked in is the root as it was given.
    let session = run(
        &[("src/main.lus", "x = src.phantom;\n")],
        &[("src", "src/")],
        &["src//main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1002"]);
    assert!(
        session.module_by_name("src.main").is_some(),
        "{:?}",
        names(&session)
    );
    assert_eq!(field(only(&session), "directory"), vec!["src"]);
    // The path is printed as it was given, `//` and all.
    assert_eq!(
        session
            .module_by_name("src.main")
            .map(|id| session.path_of(id)),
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
fn a_file_under_no_root_is_named_by_its_file_and_is_checked() {
    let session = run(
        &[("a/x.lus", ""), ("b/x.lus", "")],
        &[],
        &["a/x.lus", "b/x.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    // Two files under no root may have one name: no path reaches either.
    assert_eq!(
        names(&session),
        vec!["std.prelude", "std.fixed_integers", "x", "x"]
    );
    assert!(
        session
            .modules()
            .iter()
            .all(|module| module.state == ModuleState::Ok)
    );
}

#[test]
fn a_module_in_a_folder_is_reached_by_its_path() {
    let session = src(
        &[
            ("src/std/array_list.lus", ""),
            (
                "src/main.lus",
                "array_list = src.std.array_list;\nx = src.std.array_list.new;\n",
            ),
        ],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    let Some(vec) = session
        .module_by_name("src.std.array_list")
        .and_then(|id| session.module(id))
    else {
        panic!("src.std.array_list is missing: {:?}", names(&session));
    };
    assert_eq!(session.sources.path(vec.file), "src/std/array_list.lus");
    let main = session
        .module_by_name("src.main")
        .and_then(|id| session.module(id));
    // Two paths, one module: one import that holds both places.
    let last = main.and_then(|module| module.imports.last());
    assert_eq!(
        last.map(|import| import.module.as_str()),
        Some("src.std.array_list")
    );
    assert_eq!(last.map(|import| import.exprs.len()), Some(2));
    assert_eq!(last.and_then(|import| import.target), Some(vec.id));
    assert_eq!(main.map(|module| module.imports.len()), Some(3));
}

#[test]
fn every_module_has_prelude_and_machine_without_saying_so() {
    let session = src(&[("src/a.lus", "")], &["src/a.lus"]);
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        imports(&session, "src.a"),
        vec!["std.prelude", "std.fixed_integers"]
    );
    // The two exceptions: the prelude reaches nothing and the fixed integers module
    // reaches the prelude only.
    assert!(imports(&session, "std.prelude").is_empty());
    assert_eq!(imports(&session, "std.fixed_integers"), vec!["std.prelude"]);
    let a = session
        .module_by_name("src.a")
        .and_then(|id| session.module(id));
    let Some(a) = a else { panic!("a is missing") };
    assert!(a.imports.iter().all(|import| import.stmt.is_none()));
    assert_eq!(
        a.imports.first().and_then(|import| import.target),
        session.module_by_name("std.prelude")
    );
}

#[test]
fn a_run_with_no_root_std_has_no_prelude_and_checks_its_files() {
    // `lus check FILE` with no root: the file is checked, and nothing can
    // reach it.
    let session = bare(&[("a.lus", "x = Type;\n")], &[], &["a.lus"]);
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(names(&session), vec!["a"]);
    assert_eq!(state(&session, "a"), ModuleState::Ok);
    assert!(imports(&session, "a").is_empty());
}

#[test]
fn a_path_that_reaches_no_file_names_the_directory_it_looked_in() {
    let session = src(&[("src/main.lus", "x = src.phantom;\n")], &["src/main.lus"]);
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1002");
    assert_eq!(diag.message, "`src` has no `phantom`");
    assert_eq!(field(diag, "name"), vec!["phantom"]);
    assert_eq!(field(diag, "directory"), vec!["src"]);
    assert_eq!(pointed(&session, diag), "src.phantom");
    assert_eq!(because(&session, "src.main"), "src.phantom");
}

#[test]
fn a_path_that_leaves_the_folders_early_says_where_they_stop() {
    let session = src(
        &[
            ("src/std/array_list.lus", ""),
            ("src/main.lus", "x = src.std.gone.push;\n"),
        ],
        &["src/main.lus"],
    );
    let diag = only(&session);
    assert_eq!(diag.message, "`src.std` has no `gone`");
    assert_eq!(field(diag, "directory"), vec!["src/std"]);
    assert_eq!(pointed(&session, diag), "src.std.gone");
}

#[test]
fn a_path_that_ends_in_a_folder_reaches_no_file() {
    let session = src(
        &[
            ("src/std/array_list.lus", ""),
            ("src/main.lus", "x = src.std;\n"),
        ],
        &["src/main.lus"],
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1002");
    assert_eq!(
        diag.message,
        "`src.std` is a folder, and a path from a root ends in a file"
    );
    assert_eq!(field(diag, "directory"), vec!["src/std"]);
}

#[test]
fn a_missing_prelude_is_reported_once_at_the_start_of_the_first_file() {
    let memory = MemoryFiles::with(&[("src/a.lus", "b = src.b;\n"), ("src/b.lus", "")]);
    let roots = named(&[("src", "src"), ("std", "lib")]);
    let session = load(&memory, &roots, &texts(&["src/a.lus"]));
    // One for the prelude and one for the fixed integers module, whatever the
    // number of modules.
    assert_eq!(codes(&session), vec!["LUS1002", "LUS1002"]);
    let paths: Vec<String> = session
        .diagnostics()
        .iter()
        .flat_map(|diag| field(diag, "path"))
        .collect();
    assert_eq!(paths, vec!["std.prelude", "std.fixed_integers"]);
    for diag in session.diagnostics() {
        assert_eq!(diag.loc.file, FileId::new(0));
        assert_eq!(diag.loc.span.start, 0);
        assert_eq!(diag.loc.span.end, 0);
        assert_eq!(session.sources.path(diag.loc.file), "src/a.lus");
    }
    // Without the prelude nothing is checked.
    assert_eq!(because(&session, "src.a"), "std.prelude");
    assert_eq!(because(&session, "src.b"), "std.prelude");
}

#[test]
fn a_cycle_of_one_is_reported_at_the_path() {
    let session = src(&[("src/a.lus", "me = src.a;\n")], &["src/a.lus"]);
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1003");
    assert_eq!(field(diag, "cycle"), vec!["src.a", "src.a"]);
    assert_eq!(diag.message, "`src.a` reaches itself");
    assert_eq!(pointed(&session, diag), "src.a");
    assert_eq!(because(&session, "src.a"), "src.a");
    // A module on a cycle comes after the ones that are ordered.
    assert_eq!(
        names(&session),
        vec!["std.prelude", "std.fixed_integers", "src.a"]
    );
}

#[test]
fn a_cycle_of_two_is_reported_once() {
    let session = src(
        &[("src/a.lus", "b = src.b;\n"), ("src/b.lus", "a = src.a;\n")],
        &["src/a.lus", "src/b.lus"],
    );
    let diag = only(&session);
    assert_eq!(field(diag, "cycle"), vec!["src.a", "src.b", "src.a"]);
    // The path that closes the cycle is the one in `b`.
    assert_eq!(session.sources.path(diag.loc.file), "src/b.lus");
    assert_eq!(because(&session, "src.a"), "src.b");
    assert_eq!(because(&session, "src.b"), "src.a");
}

#[test]
fn a_cycle_of_three_names_the_way_round() {
    let session = src(
        &[
            ("src/a.lus", "b = src.b;\n"),
            ("src/b.lus", "c = src.c;\n"),
            ("src/c.lus", "a = src.a;\n"),
        ],
        &["src/a.lus"],
    );
    let diag = only(&session);
    assert_eq!(
        field(diag, "cycle"),
        vec!["src.a", "src.b", "src.c", "src.a"]
    );
    assert_eq!(session.sources.path(diag.loc.file), "src/c.lus");
    assert_eq!(
        diag.message,
        "`src.c` reaches `src.a`, which reaches it again"
    );
}

#[test]
fn two_cycles_are_two_errors() {
    let session = src(
        &[
            ("src/main.lus", "a = src.a;\nc = src.c;\n"),
            ("src/a.lus", "b = src.b;\n"),
            ("src/b.lus", "a = src.a;\n"),
            ("src/c.lus", "d = src.d;\n"),
            ("src/d.lus", "c = src.c;\n"),
        ],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1003", "LUS1003"]);
    let cycles: Vec<Vec<String>> = session
        .diagnostics()
        .iter()
        .map(|diag| field(diag, "cycle"))
        .collect();
    assert!(
        cycles.contains(&texts(&["src.a", "src.b", "src.a"])),
        "{cycles:?}"
    );
    assert!(
        cycles.contains(&texts(&["src.c", "src.d", "src.c"])),
        "{cycles:?}"
    );
    assert_eq!(because(&session, "src.main"), "src.a");
}

#[test]
fn a_module_that_only_reaches_a_cycle_is_not_checked_and_comes_last() {
    let session = src(
        &[
            ("src/main.lus", "a = src.a;\n"),
            ("src/a.lus", "b = src.b;\n"),
            ("src/b.lus", "a = src.a;\n"),
            ("src/safe.lus", ""),
        ],
        &["src/main.lus", "src/safe.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1003"]);
    assert_eq!(
        names(&session),
        vec![
            "std.prelude",
            "std.fixed_integers",
            "src.safe",
            "src.a",
            "src.b",
            "src.main"
        ]
    );
    assert_eq!(state(&session, "src.safe"), ModuleState::Ok);
    assert_eq!(because(&session, "src.main"), "src.a");
}

#[test]
fn a_diamond_comes_out_in_order() {
    let session = src(
        &[
            ("src/main.lus", "b = src.b;\nc = src.c;\n"),
            ("src/b.lus", "d = src.d;\n"),
            ("src/c.lus", "d = src.d;\n"),
            ("src/d.lus", ""),
        ],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        names(&session),
        vec![
            "std.prelude",
            "std.fixed_integers",
            "src.d",
            "src.b",
            "src.c",
            "src.main"
        ]
    );
}

#[test]
fn the_order_does_not_depend_on_the_order_of_the_inputs() {
    let files = &[
        ("src/main.lus", "b = src.b;\nc = src.c;\n"),
        ("src/b.lus", "d = src.d;\n"),
        ("src/c.lus", "d = src.d;\n"),
        ("src/d.lus", ""),
    ];
    let one = src(files, &["src/main.lus", "src/d.lus", "src/c.lus"]);
    let other = src(files, &["src/c.lus", "src/d.lus", "src/main.lus"]);
    assert_eq!(names(&one), names(&other));
    let whole = src(files, &["src"]);
    assert_eq!(names(&one), names(&whole));
}

#[test]
fn a_directory_stands_for_every_file_under_it() {
    let session = run(
        &[
            ("src/a.lus", ""),
            ("src/deep/b.lus", ""),
            ("src/notes.txt", ""),
        ],
        &[("src", "src")],
        &["src"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        names(&session),
        vec!["std.prelude", "std.fixed_integers", "src.a", "src.deep.b"]
    );
}

#[test]
fn a_syntax_error_two_modules_away_stops_the_modules_that_reach_it() {
    let session = src(
        &[
            ("src/main.lus", "mid = src.mid;\n"),
            ("src/mid.lus", "broken = src.broken;\n"),
            ("src/broken.lus", "x = ;\n"),
            ("src/safe.lus", ""),
        ],
        &["src/main.lus", "src/safe.lus"],
    );
    // The file with the syntax error keeps its errors in the session.
    assert_eq!(codes(&session), vec!["LUS0001"]);
    assert_eq!(
        session.sources.path(only(&session).loc.file),
        "src/broken.lus"
    );
    assert_eq!(state(&session, "src.broken"), ModuleState::SyntaxErrors);
    assert_eq!(because(&session, "src.mid"), "src.broken");
    assert_eq!(because(&session, "src.main"), "src.mid");
    assert_eq!(state(&session, "src.safe"), ModuleState::Ok);
    assert_eq!(state(&session, "std.prelude"), ModuleState::Ok);
}

#[test]
fn a_file_of_the_command_line_that_cannot_be_read_is_kept_aside() {
    let session = src(&[("src/a.lus", "")], &["src/a.lus", "src/no.lus"]);
    assert_eq!(session.input_errors().len(), 1);
    let Some(error) = session.input_errors().first() else {
        panic!("no error");
    };
    assert_eq!(error.path, "src/no.lus");
    assert_eq!(error.reason, "not found");
    assert_eq!(
        names(&session),
        vec!["std.prelude", "std.fixed_integers", "src.a"]
    );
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
fn two_paths_that_lead_to_one_file_are_one_module() {
    let mut files = MemoryFiles::with(LIB);
    files.insert("src/a.lus", "");
    files.insert("src/main.lus", "a = src.a;\n");
    let linked = Linked {
        files,
        link: "link/".to_string(),
        real: "src/".to_string(),
    };
    // `link/a.lus` is read first, so it is the path the run prints, and the
    // path `src.a` of `src/main.lus` finds that same module again.
    let session = load(
        &linked,
        &named(&[("src", "src"), ("std", "lib")]),
        &texts(&["link/a.lus", "src/main.lus"]),
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(session.modules().len(), 4, "{:?}", names(&session));
    let main = session
        .module_by_name("src.main")
        .and_then(|id| session.module(id));
    let target = main
        .and_then(|module| module.imports.last())
        .and_then(|import| import.target);
    let Some(a) = target.and_then(|id| session.module(id)) else {
        panic!("src.main reaches nothing: {:?}", names(&session));
    };
    assert_eq!(session.sources.path(a.file), "link/a.lus");
    assert_eq!(session.module_of_file(a.file), Some(a.id));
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
fn a_module_whose_file_cannot_be_read_says_why() {
    let mut files = MemoryFiles::with(LIB);
    files.insert("src/main.lus", "b = src.bad;\n");
    let broken = Broken {
        files,
        bad: "src/bad.lus".to_string(),
    };
    let session = load(
        &broken,
        &named(&[("src", "src"), ("std", "lib")]),
        &texts(&["src/main.lus"]),
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1002");
    assert_eq!(field(diag, "file"), vec!["src/bad.lus"]);
    assert_eq!(field(diag, "reason"), vec!["not UTF-8"]);
    assert_eq!(because(&session, "src.main"), "src.bad");
}

#[test]
fn two_roots_of_one_name_or_one_directory_clash() {
    let files = MemoryFiles::new();
    let clash = |roots: &[(&str, &str)]| root_clash(&files, &named(roots));
    assert_eq!(clash(&[("std", "std"), ("app", "src")]), None);
    assert_eq!(
        clash(&[("std", "std"), ("app", "src"), ("std", "lib")]),
        Some(RootClash {
            first: 0,
            second: 2
        })
    );
    // One directory, however it is spelled, under two names.
    assert_eq!(
        clash(&[("std", "std"), ("lib", "./std/")]),
        Some(RootClash {
            first: 0,
            second: 1
        })
    );
    // A root inside another is no clash: the deepest names its files.
    assert_eq!(clash(&[("top", ""), ("src", "src")]), None);
}

#[test]
fn a_path_from_a_root_name_that_a_name_of_the_file_hides_is_no_edge() {
    // `std` is a definition of the file here, so every later `std.x` is a
    // field path, and none of them is the graph's.
    let session = src(
        &[(
            "src/main.lus",
            "std: P = .Mk(.Zero);\nf = function (n: Natural) -> Natural { std.first };\nx = std.vecc.push;\n",
        )],
        &["src/main.lus"],
    );
    assert!(codes(&session).is_empty(), "{:?}", codes(&session));
    assert_eq!(state(&session, "src.main"), ModuleState::Ok);
    assert_eq!(
        imports(&session, "src.main"),
        vec!["std.prelude", "std.fixed_integers"]
    );
}

#[test]
fn a_path_from_a_root_that_a_parameter_hides_is_no_edge() {
    let session = src(
        &[(
            "src/main.lus",
            "f = function (src: Type) -> Type { src.phantom };\n",
        )],
        &["src/main.lus"],
    );
    assert!(codes(&session).is_empty(), "{:?}", codes(&session));
}

#[test]
fn a_path_from_a_root_name_that_reaches_a_file_is_an_edge() {
    let session = src(
        &[
            ("src/main.lus", "x = std.array_list.push;\n"),
            ("lib/array_list.lus", ""),
        ],
        &["src/main.lus"],
    );
    assert!(codes(&session).is_empty(), "{:?}", codes(&session));
    assert_eq!(
        imports(&session, "src.main"),
        vec!["std.prelude", "std.fixed_integers", "std.array_list"]
    );
}

#[test]
fn a_name_that_is_a_file_and_a_folder_is_refused_at_the_path() {
    let files = [
        ("src/array_list.lus", "public inner = Type;\n"),
        ("src/array_list/inner.lus", ""),
    ];
    // Through the folder, and ending in the file: each path could mean the
    // other, so each is the error, and no module is made for either file.
    for main in ["b = src.array_list.inner;\n", "v = src.array_list;\n"] {
        let mut all = files.to_vec();
        all.push(("src/main.lus", main));
        let session = src(&all, &["src/main.lus"]);
        let diag = only(&session);
        assert_eq!(diag.code.to_string(), "LUS1013", "{main}");
        assert_eq!(
            diag.message,
            "a name is a file or a folder, not both: `src.array_list` is `src/array_list.lus` and the folder `src/array_list`"
        );
        assert_eq!(pointed(&session, diag), "src.array_list");
        assert_eq!(field(diag, "file"), vec!["src/array_list.lus"]);
        assert_eq!(field(diag, "directory"), vec!["src/array_list"]);
        assert_eq!(because(&session, "src.main"), "src.array_list");
        assert_eq!(
            names(&session),
            vec!["std.prelude", "std.fixed_integers", "src.main"]
        );
    }
}

#[test]
fn a_folder_that_holds_no_module_is_no_folder_beside_a_file() {
    // `array_list/push.lus` is a directory: it is no file, the path is tried with
    // one name less, and `array_list` holds no module, so `array_list.lus` is the one
    // thing `array_list` names.
    let session = src(
        &[
            ("src/array_list.lus", "public push = Type;\n"),
            ("src/array_list/push.lus/notes.txt", ""),
            ("src/main.lus", "b = src.array_list.push;\n"),
        ],
        &["src/main.lus"],
    );
    assert!(codes(&session).is_empty(), "{:?}", codes(&session));
    assert_eq!(
        imports(&session, "src.main"),
        vec!["std.prelude", "std.fixed_integers", "src.array_list"]
    );
}

#[test]
fn a_directory_named_like_a_file_is_no_file() {
    let session = src(
        &[
            ("src/weird.lus/notes.txt", ""),
            ("src/main.lus", "a = src.weird;\n"),
        ],
        &["src/main.lus"],
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1002");
    assert_eq!(diag.message, "`src` has no `weird`");
}

#[test]
fn a_root_name_that_is_also_a_name_of_the_prelude_heads_a_path() {
    // As the head of a path the root wins, so `src.m.x` is an edge.
    let session = src(
        &[
            ("lib/prelude.lus", "public src = Type;\n"),
            ("src/m.lus", "public x = Type;\n"),
            ("src/main.lus", "a = src.m.x;\nb = src;\n"),
        ],
        &["src/main.lus"],
    );
    assert!(codes(&session).is_empty(), "{:?}", codes(&session));
    assert_eq!(
        imports(&session, "src.main"),
        vec!["std.prelude", "std.fixed_integers", "src.m"]
    );
}

#[test]
fn a_name_a_pattern_on_a_module_does_not_bind_hides_no_root() {
    // `nothere` is no field of `std.m`, and `v` is no module, so neither
    // pattern binds `src`, and `src.m.x` is a path from the root.
    let mut session = src(
        &[
            ("lib/m.lus", "public x = Type;\n"),
            ("src/m.lus", "public x = Type;\n"),
            (
                "src/main.lus",
                "(nothere = src) = std.m;\nv = Type;\n(x = src) = v;\na = src.m.x;\n",
            ),
        ],
        &["src/main.lus"],
    );
    // The graph has no error of its own, and the errors of the patterns are
    // the items', once, when they are built.
    assert!(codes(&session).is_empty(), "{:?}", codes(&session));
    assert_eq!(
        imports(&session, "src.main"),
        vec!["std.prelude", "std.fixed_integers", "std.m", "src.m"]
    );
    crate::items::collect(&mut session);
    assert_eq!(codes(&session), vec!["LUS1004", "LUS0005"]);
}

#[test]
fn a_name_a_pattern_on_a_module_binds_hides_a_root() {
    let session = src(
        &[
            ("lib/m.lus", "public y = Type;\n"),
            ("src/main.lus", "(y = src) = std.m;\na = src.phantom;\n"),
        ],
        &["src/main.lus"],
    );
    assert!(codes(&session).is_empty(), "{:?}", codes(&session));
    assert_eq!(
        imports(&session, "src.main"),
        vec!["std.prelude", "std.fixed_integers", "std.m"]
    );
}

#[test]
fn the_roots_are_kept_by_name_in_the_order_they_were_given() {
    let session = run(&[], &[("app", "./src/")], &[]);
    assert_eq!(
        session.roots(),
        &[
            ("app".to_string(), "src".to_string()),
            ("std".to_string(), "lib".to_string())
        ]
    );
}

/// The module `std.target` that a run writes under the library at
/// `library`, for this machine or `arm64-apple`, as the command does
/// (`lang.md` 6): no directory holds it, so a test that reads the library
/// from the disk gives it over the disk.
pub(crate) fn target_over_disk(library: &str) -> crate::files::Overlay<'static> {
    let machine = Target::host().unwrap_or(Target::Arm64Apple);
    crate::files::Overlay {
        below: &DiskFiles,
        path: format!("{library}/target.lus"),
        text: crate::files::target_module(machine.constructor()),
    }
}

#[test]
fn the_library_of_the_repository_is_read_from_the_disk() {
    let root = lus_testkit::repo_root();
    let library = root.join("std").to_string_lossy().into_owned();
    let examples = root.join("examples").to_string_lossy().into_owned();
    let roots = vec![
        ("std".to_string(), library.clone()),
        ("examples".to_string(), examples.clone()),
    ];
    let files = target_over_disk(&library);
    let session = load(&files, &roots, &[library, examples]);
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
    assert_eq!(session.modules().len(), 58, "{:?}", names(&session));
    assert_eq!(names(&session).first().copied(), Some("std.prelude"));
    assert_eq!(names(&session).get(1).copied(), Some("std.fixed_integers"));
    assert!(
        session
            .modules()
            .iter()
            .all(|module| module.state == ModuleState::Ok),
        "{:?}",
        names(&session)
    );
    assert!(session.module_by_name("examples.binary_search").is_some());
    let vec = session
        .module_by_name("std.array_list")
        .and_then(|id| session.module(id));
    assert_eq!(
        vec.map(|module| session.sources.path(module.file)),
        Some(format!("{}/array_list.lus", root.join("std").display()).as_str())
    );
}
