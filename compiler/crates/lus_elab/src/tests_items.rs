//! The tests of `collect` and of the lookups: what is in scope where, what an
//! import brings in, and every error of the top level.

use std::fs;
use std::path::{Path, PathBuf};

use lus_diag::diagnostic::{Data, Diagnostic};

use crate::files::{DiskFiles, MemoryFiles};
use crate::graph::load;
use crate::items::{ItemKind, ItemRef, collect};
use crate::lookup::{Head, MemberError};
use crate::session::{ModuleId, ModuleState, Session};

/// The two modules every file imports without saying so, empty, in a root of
/// their own. A test that needs a name in one of them writes its own file over
/// it.
const LIB: &[(&str, &str)] = &[("lib/prelude.lus", ""), ("lib/machine.lus", "")];

/// A run over files in memory with `lib` as the last root, with the items
/// collected.
fn run(files: &[(&str, &str)], roots: &[&str], inputs: &[&str]) -> Session {
    let mut memory = MemoryFiles::with(LIB);
    for (path, text) in files {
        memory.insert(path, text);
    }
    let mut roots = texts(roots);
    roots.push("lib".to_string());
    let mut session = load(&memory, &rooted(&roots), &texts(inputs));
    collect(&mut session);
    session
}

/// A run of one file, `src/main.lus`, with `src` as the first root.
fn main_file(text: &str) -> Session {
    run(&[("src/main.lus", text)], &["src"], &["src/main.lus"])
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

/// The code of each error, in the order the run reports them.
fn codes(session: &Session) -> Vec<String> {
    session
        .diagnostics()
        .iter()
        .map(|diag| diag.code.to_string())
        .collect()
}

/// The one error of the run. A run with none, or with more, fails the test.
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

/// True when the error carries that data field at all.
fn has_field(diag: &Diagnostic, key: &str) -> bool {
    diag.data.iter().any(|(name, _)| *name == key)
}

/// The file and the 1-based line of a place.
fn place(session: &Session, loc: lus_diag::span::Loc) -> (String, u32) {
    (
        session.sources.path(loc.file).to_string(),
        session.sources.position(loc.file, loc.span.start).line,
    )
}

/// Where the error itself points.
fn at(session: &Session, diag: &Diagnostic) -> (String, u32) {
    place(session, diag.loc)
}

/// Where each note of an error points, with what it says.
fn notes(session: &Session, diag: &Diagnostic) -> Vec<(String, u32)> {
    diag.notes
        .iter()
        .map(|note| place(session, note.loc))
        .collect()
}

/// The module of that name. A run without it fails the test.
fn module(session: &Session, name: &str) -> ModuleId {
    match session.module_by_name(name) {
        Some(id) => id,
        None => panic!("the run has no module `{name}`"),
    }
}

/// An item as `module.name`, which is how the tests read a lookup.
fn shown(session: &Session, item: ItemRef) -> String {
    let name = session
        .items(item.module)
        .get(item.index as usize)
        .map_or(String::new(), |found| {
            session.interner.get(found.name.sym).to_string()
        });
    format!("{}.{name}", session.name_of(item.module))
}

/// What a bare name reaches at the top-level statement `at` of a module.
fn find(session: &mut Session, from: &str, at: u32, name: &str) -> Option<String> {
    let id = module(session, from);
    let sym = session.interner.intern(name);
    session.lookup(id, at, sym).map(|item| shown(session, item))
}

/// What the head of a path reaches at the top-level statement `at`.
fn find_head(session: &mut Session, from: &str, at: u32, name: &str) -> Option<String> {
    let id = module(session, from);
    let sym = session.interner.intern(name);
    session.lookup_head(id, at, sym).map(|head| match head {
        Head::Item(item) => shown(session, item),
        Head::Module(target) => format!("module {}", session.name_of(target)),
    })
}

/// What `alias.name` reaches, or why it reaches nothing.
fn member(session: &mut Session, target: &str, name: &str) -> Result<String, MemberError> {
    let id = module(session, target);
    let sym = session.interner.intern(name);
    match session.member(id, sym) {
        Ok(item) => Ok(shown(session, item)),
        Err(error) => Err(error),
    }
}

/// The names of the items of a module, in source order, each with its `pub`
/// and the statement it is in scope after.
fn items(session: &Session, name: &str) -> Vec<(String, bool, u32)> {
    let id = module(session, name);
    session
        .items(id)
        .iter()
        .map(|item| {
            (
                session.interner.get(item.name.sym).to_string(),
                item.is_pub,
                item.in_scope_after,
            )
        })
        .collect()
}

#[test]
#[ignore = "LATER: M1"]
fn an_item_is_in_scope_from_the_statement_after_it() {
    let mut session = main_file("first = Type;\nsecond = Type;\n");
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        items(&session, "main"),
        vec![
            ("first".to_string(), false, 0),
            ("second".to_string(), false, 1)
        ]
    );
    // Nothing is in scope before it is written.
    assert_eq!(find(&mut session, "main", 0, "first"), None);
    assert_eq!(
        find(&mut session, "main", 1, "first"),
        Some("main.first".to_string())
    );
    assert_eq!(find(&mut session, "main", 1, "second"), None);
    assert_eq!(
        find(&mut session, "main", 2, "second"),
        Some("main.second".to_string())
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_forward_declaration_puts_the_name_in_scope_at_once() {
    // Statement 0 declares, 1 uses, 2 defines, 3 uses again.
    let mut session = main_file("size: Type;\nuse_one = size;\nsize = Type;\nuse_two = size;\n");
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        items(&session, "main"),
        vec![
            ("use_one".to_string(), false, 1),
            ("size".to_string(), false, 0),
            ("use_two".to_string(), false, 3),
        ]
    );
    assert_eq!(find(&mut session, "main", 0, "size"), None);
    for at in 1..=3 {
        assert_eq!(
            find(&mut session, "main", at, "size"),
            Some("main.size".to_string()),
            "at {at}"
        );
    }
    assert_eq!(find(&mut session, "main", 1, "use_one"), None);
    assert_eq!(
        find(&mut session, "main", 2, "use_one"),
        Some("main.use_one".to_string())
    );
}

#[test]
#[ignore = "LATER: M1"]
fn an_item_carries_its_declaration_and_its_definition() {
    let session =
        main_file("pub size: Type;\npub size = Type;\nextern one: Type;\naxiom two: Type;\n");
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    let id = module(&session, "main");
    let found = session.items(id);
    let Some(size) = found.first() else {
        panic!("no item");
    };
    assert!(size.is_pub);
    assert_eq!(size.kind, ItemKind::Def);
    assert!(size.declaration.is_some());
    assert_ne!(size.declaration, Some(size.definition));
    assert_eq!(size.in_scope_after, 0);
    assert_eq!(
        found.iter().map(|item| item.kind).collect::<Vec<_>>(),
        vec![ItemKind::Def, ItemKind::Extern, ItemKind::Axiom]
    );
    assert!(found.iter().skip(1).all(|item| item.declaration.is_none()));
}

#[test]
#[ignore = "LATER: M1"]
fn a_module_that_is_not_checked_has_no_item() {
    let session = run(
        &[
            ("src/main.lus", "import broken;\nsize = Type;\n"),
            ("src/broken.lus", "x = ;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS0001"]);
    assert_eq!(
        session.module(module(&session, "main")).map(|m| &m.state),
        Some(&ModuleState::NotChecked {
            because: crate::session::Because::Module(module(&session, "broken")),
        })
    );
    assert!(items(&session, "main").is_empty());
    assert!(items(&session, "broken").is_empty());
}

#[test]
#[ignore = "LATER: M1"]
fn an_item_shadows_a_name_of_the_prelude() {
    let mut session = run(
        &[
            ("lib/prelude.lus", "pub size = Type;\n"),
            ("src/main.lus", "size = Type;\nuse = size;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    // Before the definition the prelude answers, after it the item does.
    assert_eq!(
        find(&mut session, "main", 0, "size"),
        Some("prelude.size".to_string())
    );
    assert_eq!(
        find(&mut session, "main", 1, "size"),
        Some("main.size".to_string())
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_name_of_the_prelude_is_bare_in_every_module_but_the_prelude() {
    let mut session = run(
        &[
            ("lib/prelude.lus", "pub size = Type;\npub other = Type;\n"),
            ("lib/machine.lus", "pub word = Type;\n"),
            ("src/main.lus", "use = Type;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        find(&mut session, "main", 0, "size"),
        Some("prelude.size".to_string())
    );
    assert_eq!(
        find(&mut session, "main", 0, "word"),
        Some("machine.word".to_string())
    );
    // `prelude` imports nothing, not even itself: at statement 0 its own
    // `size` is not written yet and nothing else answers.
    assert_eq!(find(&mut session, "prelude", 0, "size"), None);
    assert_eq!(find(&mut session, "prelude", 0, "word"), None);
    assert_eq!(find(&mut session, "prelude", 2, "word"), None);
    // `machine` imports `prelude` and `prelude` does not import `machine`.
    assert_eq!(
        find(&mut session, "machine", 0, "size"),
        Some("prelude.size".to_string())
    );
}

#[test]
#[ignore = "LATER: M1"]
fn an_alias_is_found_at_the_head_of_a_path_and_nowhere_else() {
    let mut session = run(
        &[
            ("lib/prelude.lus", "pub add = Type;\n"),
            ("src/add.lus", "pub x = Type;\n"),
            ("src/main.lus", "import add;\nuse = Type;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    // At the head of a path the alias comes before the name of the prelude.
    assert_eq!(
        find_head(&mut session, "main", 1, "add"),
        Some("module add".to_string())
    );
    // A bare name never reaches a module, so the prelude answers.
    assert_eq!(
        find(&mut session, "main", 1, "add"),
        Some("prelude.add".to_string())
    );
    // `prelude` and `machine` are aliases of every module.
    assert_eq!(
        find_head(&mut session, "main", 1, "prelude"),
        Some("module prelude".to_string())
    );
    assert_eq!(
        find_head(&mut session, "main", 1, "machine"),
        Some("module machine".to_string())
    );
}

#[test]
#[ignore = "LATER: M1"]
fn an_item_comes_before_an_alias_at_the_head_of_a_path() {
    let mut session = run(
        &[
            ("src/vec.lus", "pub new = Type;\n"),
            ("src/main.lus", "import other;\nvec = Type;\n"),
            ("src/other.lus", ""),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        find_head(&mut session, "main", 2, "vec"),
        Some("main.vec".to_string())
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_bare_import_is_in_scope_in_the_whole_file() {
    let mut session = run(
        &[
            ("src/vec.lus", "pub new = Type;\npub get = Type;\n"),
            ("src/main.lus", "import vec (new);\nfirst = Type;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    let id = module(&session, "main");
    assert_eq!(session.bare_imports(id).len(), 1);
    for at in 0..=2 {
        assert_eq!(
            find(&mut session, "main", at, "new"),
            Some("vec.new".to_string()),
            "at {at}"
        );
    }
    // The rest of the module is reached through the alias only.
    assert_eq!(find(&mut session, "main", 2, "get"), None);
    assert_eq!(
        member(&mut session, "vec", "get"),
        Ok("vec.get".to_string())
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_member_is_the_pub_item_of_that_module() {
    let mut session = run(
        &[
            (
                "src/vec.lus",
                "pub new = Type;\nhidden = Type;\npub get = Type;\n",
            ),
            ("src/main.lus", "import vec;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        member(&mut session, "vec", "new"),
        Ok("vec.new".to_string())
    );
    // A private item is found and refused.
    let refused = member(&mut session, "vec", "hidden");
    let Err(MemberError::NotPub { item }) = refused else {
        panic!("{refused:?}");
    };
    assert_eq!(shown(&session, item), "vec.hidden");
    // An unknown name comes back with the near `pub` names, and with none when
    // there are none.
    assert_eq!(
        member(&mut session, "vec", "nw"),
        Err(MemberError::Unknown {
            closest: vec!["new".to_string()],
        })
    );
    assert_eq!(
        member(&mut session, "vec", "shrink"),
        Err(MemberError::Unknown {
            closest: Vec::new(),
        })
    );
    // A private name is never offered as a near name.
    assert_eq!(
        member(&mut session, "vec", "hidde"),
        Err(MemberError::Unknown {
            closest: Vec::new(),
        })
    );
}

#[test]
#[ignore = "LATER: M1"]
fn an_item_that_takes_the_name_of_an_alias_is_reported_with_a_note() {
    let session = run(
        &[
            ("src/vec.lus", "pub new = Type;\n"),
            ("src/main.lus", "import vec;\n\nvec = Type;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1001"]);
    let diag = only(&session);
    assert_eq!(field(diag, "name"), vec!["vec"]);
    assert_eq!(
        diag.message,
        "`vec` is already the name of a module in this file"
    );
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 3));
    assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
}

#[test]
#[ignore = "LATER: M1"]
fn an_item_named_prelude_or_machine_is_reported_with_no_note() {
    for name in ["prelude", "machine"] {
        let session = main_file(&format!("{name} = Type;\n"));
        assert_eq!(codes(&session), vec!["LUS1001"], "{name}");
        let diag = only(&session);
        assert_eq!(field(diag, "name"), vec![name]);
        assert!(diag.notes.is_empty(), "{name}: {:?}", diag.notes);
    }
}

#[test]
#[ignore = "LATER: M1"]
fn a_bare_import_that_takes_the_name_of_an_alias_is_reported() {
    let session = run(
        &[
            ("src/vec.lus", "pub new = Type;\n"),
            ("src/bag.lus", "pub vec = Type;\n"),
            ("src/main.lus", "import vec;\nimport bag (vec);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    // It is LUS1001 and not LUS1007: an alias is no item.
    assert_eq!(codes(&session), vec!["LUS1001"]);
    let diag = only(&session);
    assert_eq!(field(diag, "name"), vec!["vec"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
    assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
}

#[test]
#[ignore = "LATER: M1"]
fn a_name_an_import_list_does_not_find_offers_the_near_ones() {
    let session = run(
        &[
            ("src/vec.lus", "pub new = Type;\npub get = Type;\n"),
            ("src/main.lus", "import vec (nw);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1004"]);
    let diag = only(&session);
    assert_eq!(field(diag, "name"), vec!["nw"]);
    assert_eq!(field(diag, "module"), vec!["vec"]);
    assert_eq!(field(diag, "closest"), vec!["new"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 1));
}

#[test]
#[ignore = "LATER: M1"]
fn a_name_with_no_near_one_leaves_the_field_out() {
    let session = run(
        &[
            ("src/vec.lus", "pub new = Type;\npub get = Type;\n"),
            ("src/main.lus", "import vec (shrink);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1004"]);
    let diag = only(&session);
    assert!(!has_field(diag, "closest"), "{:?}", diag.data);
}

#[test]
#[ignore = "LATER: M1"]
fn a_name_of_an_import_list_that_is_not_pub_points_at_the_item() {
    let session = run(
        &[
            ("src/vec.lus", "hidden = Type;\npub new = Type;\n"),
            ("src/main.lus", "import vec (hidden);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1005"]);
    let diag = only(&session);
    assert_eq!(field(diag, "name"), vec!["hidden"]);
    assert_eq!(field(diag, "module"), vec!["vec"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 1));
    assert_eq!(notes(&session, diag), vec![("src/vec.lus".to_string(), 1)]);
}

#[test]
#[ignore = "LATER: M1"]
fn a_forward_declaration_with_no_definition_is_reported_at_the_declaration() {
    let session = main_file("first: Type;\nsize = Type;\n");
    assert_eq!(codes(&session), vec!["LUS1006"]);
    let diag = only(&session);
    assert_eq!(field(diag, "name"), vec!["first"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 1));
    assert!(diag.notes.is_empty());
    // The other items of the file are still there.
    assert_eq!(
        items(&session, "main"),
        vec![("size".to_string(), false, 1)]
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_statement_gets_one_error_of_this_phase_at_most() {
    // The declaration takes the name of an alias and no definition answers
    // it. LUS1001 comes first, so LUS1006 is left out.
    let session = run(
        &[
            ("src/vec.lus", "pub new = Type;\n"),
            ("src/main.lus", "import vec;\nvec: Type;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1001"]);
    assert_eq!(
        at(&session, only(&session)),
        ("src/main.lus".to_string(), 2)
    );
}

#[test]
#[ignore = "LATER: M1"]
fn each_name_of_an_import_list_is_a_site_of_its_own() {
    // Two names of one list are two causes, so both are told, even though
    // they are written in one statement and on one line.
    let session = run(
        &[
            ("src/vec.lus", "pub new = Type;\nhidden = Type;\n"),
            ("src/main.lus", "import vec (nw, shrink, hidden);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1004", "LUS1004", "LUS1005"]);
    let names: Vec<String> = session
        .diagnostics()
        .iter()
        .flat_map(|diag| field(diag, "name"))
        .collect();
    assert_eq!(names, vec!["nw", "shrink", "hidden"]);
    // None of the three brought a name in bare.
    assert!(session.bare_imports(module(&session, "main")).is_empty());
}

#[test]
#[ignore = "LATER: M1"]
fn an_import_that_is_reported_itself_says_nothing_of_its_list() {
    // The alias is taken twice, so the statement is ignored and the names of
    // its list are never looked up.
    let session = run(
        &[
            ("src/vec.lus", "pub new = Type;\n"),
            ("src/main.lus", "import vec;\nimport vec (nw, shrink);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1007"]);
}

#[test]
#[ignore = "LATER: M1"]
fn a_good_name_of_an_import_list_comes_in_after_a_bad_one() {
    // The rule of one error is about errors, not about the names that are
    // right: `new` is still brought in.
    let mut session = run(
        &[
            ("src/vec.lus", "pub new = Type;\n"),
            ("src/main.lus", "import vec (nw, new);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1004"]);
    assert_eq!(
        find(&mut session, "main", 1, "new"),
        Some("vec.new".to_string())
    );
}

#[test]
#[ignore = "LATER: M1"]
fn a_name_defined_twice_is_reported_at_the_second() {
    let session = main_file("size = Type;\nsize = Type;\n");
    assert_eq!(codes(&session), vec!["LUS1007"]);
    let diag = only(&session);
    assert_eq!(field(diag, "name"), vec!["size"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
    assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
    // The statement that is LUS1007 is no item.
    assert_eq!(
        items(&session, "main"),
        vec![("size".to_string(), false, 0)]
    );
}

#[test]
fn each_name_defined_twice_is_reported_once() {
    // The rule of one error for each definition is about definitions, not
    // files.
    let session = main_file("size = Type;\nsize = Type;\ncount = Type;\ncount = Type;\n");
    assert_eq!(codes(&session), vec!["LUS1007", "LUS1007"]);
    let lines: Vec<u32> = session
        .diagnostics()
        .iter()
        .map(|diag| at(&session, diag).1)
        .collect();
    assert_eq!(lines, vec![2, 4]);
}

#[test]
#[ignore = "LATER: M1"]
fn a_forward_declaration_that_is_reported_is_never_also_undefined() {
    // The second declaration is LUS1007 and is ignored from then on, so it is
    // no declaration and gets no LUS1006. The first one has its definition.
    let session = main_file("size: Type;\nsize: Type;\nsize = Type;\n");
    assert_eq!(codes(&session), vec!["LUS1007"]);
    assert_eq!(
        at(&session, only(&session)),
        ("src/main.lus".to_string(), 2)
    );
    assert_eq!(
        items(&session, "main"),
        vec![("size".to_string(), false, 0)]
    );
}

#[test]
fn a_forward_declaration_after_the_definition_is_the_second_one() {
    let session = main_file("size = Type;\nsize: Type;\n");
    assert_eq!(codes(&session), vec!["LUS1007"]);
    assert_eq!(
        at(&session, only(&session)),
        ("src/main.lus".to_string(), 2)
    );
}

#[test]
#[ignore = "LATER: M1"]
fn an_extern_or_an_axiom_never_defines_a_forward_declaration() {
    for word in ["extern", "axiom"] {
        let session = main_file(&format!("size: Type;\n{word} size: Type;\n"));
        // The declaration was answered, badly, so it is no LUS1006 as well.
        assert_eq!(codes(&session), vec!["LUS1007"], "{word}");
        let diag = only(&session);
        assert_eq!(
            at(&session, diag),
            ("src/main.lus".to_string(), 2),
            "{word}"
        );
        assert_eq!(
            notes(&session, diag),
            vec![("src/main.lus".to_string(), 1)],
            "{word}"
        );
        assert!(items(&session, "main").is_empty(), "{word}");
    }
}

#[test]
#[ignore = "LATER: M1"]
fn a_bare_name_that_comes_in_twice_is_reported_at_the_second() {
    let session = run(
        &[
            ("src/one.lus", "pub size = Type;\n"),
            ("src/two.lus", "pub size = Type;\n"),
            ("src/main.lus", "import one (size);\nimport two (size);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1007"]);
    let diag = only(&session);
    assert_eq!(field(diag, "name"), vec!["size"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
    assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
}

#[test]
#[ignore = "LATER: M1"]
fn a_bare_name_and_an_item_of_one_name_are_reported_at_the_item() {
    let session = run(
        &[
            ("src/one.lus", "pub size = Type;\n"),
            ("src/main.lus", "import one (size);\nsize = Type;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1007"]);
    let diag = only(&session);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
    assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
    assert!(items(&session, "main").is_empty());
}

#[test]
#[ignore = "LATER: M1"]
fn a_module_imported_twice_is_reported_at_the_second_import() {
    let session = run(
        &[
            ("src/one.lus", "pub size = Type;\n"),
            ("src/main.lus", "import one;\nimport one;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1007"]);
    let diag = only(&session);
    assert_eq!(field(diag, "name"), vec!["one"]);
    assert_eq!(field(diag, "module"), vec!["one"]);
    assert_eq!(diag.message, "`one` is imported twice");
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
    assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
}

#[test]
#[ignore = "LATER: M1"]
fn an_import_of_prelude_or_machine_says_that_every_module_has_it() {
    for name in ["prelude", "machine"] {
        let session = main_file(&format!("import {name};\n"));
        assert_eq!(codes(&session), vec!["LUS1007"], "{name}");
        let diag = only(&session);
        assert_eq!(field(diag, "name"), vec![name], "{name}");
        assert_eq!(
            diag.message,
            format!("`{name}` is imported already: every module imports it without saying so")
        );
        // The first import is silent, so there is no `import` to point at.
        assert!(diag.notes.is_empty(), "{name}: {:?}", diag.notes);
    }
}

#[test]
#[ignore = "LATER: M1"]
fn two_modules_that_end_in_one_name_are_imported_twice() {
    let session = run(
        &[
            ("src/std/vec.lus", "pub new = Type;\n"),
            ("src/vec.lus", "pub get = Type;\n"),
            ("src/main.lus", "import std.vec;\nimport vec (get);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS1007"]);
    let diag = only(&session);
    assert_eq!(field(diag, "name"), vec!["vec"]);
    // The module of the data is the path of the second import, as written.
    assert_eq!(field(diag, "module"), vec!["vec"]);
    // Nothing was imported twice here: two modules share one alias.
    assert_eq!(diag.message, "`vec` is the name of two imports");
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
    // The second import is ignored, so its list brings nothing in.
    assert!(session.bare_imports(module(&session, "main")).is_empty());
}

#[test]
#[ignore = "LATER: M1"]
fn a_definition_that_disagrees_with_its_declaration_on_pub_is_reported() {
    // The message says which of the two has the `pub`.
    for (text, line, message) in [
        (
            "size: Type;\npub size = Type;\n",
            2,
            "`size` is defined `pub` and declared without it",
        ),
        (
            "pub size: Type;\nsize = Type;\n",
            2,
            "`size` is declared `pub` and defined without it",
        ),
    ] {
        let session = main_file(text);
        assert_eq!(codes(&session), vec!["LUS1009"], "{text}");
        let diag = only(&session);
        assert_eq!(field(diag, "name"), vec!["size"]);
        assert_eq!(diag.message, message, "{text}");
        assert_eq!(at(&session, diag), ("src/main.lus".to_string(), line));
        assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
    }
    // The declaration is the rule, so the item follows it.
    let session = main_file("pub size: Type;\nsize = Type;\n");
    assert_eq!(items(&session, "main"), vec![("size".to_string(), true, 0)]);
}

#[test]
#[ignore = "LATER: M1"]
fn an_import_of_a_module_that_is_not_checked_brings_nothing_in() {
    // `main` is not checked either, so nothing of it is looked at; what this
    // pins is that no further error comes on top of the syntax error.
    let session = run(
        &[
            ("src/broken.lus", "x = ;\n"),
            ("src/main.lus", "import broken (nothing);\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS0001"]);
    assert!(session.bare_imports(module(&session, "main")).is_empty());
}

#[test]
#[ignore = "LATER: M1"]
fn a_member_of_a_module_that_was_not_checked_says_so() {
    let mut session = run(
        &[
            ("src/broken.lus", "x = ;\n"),
            ("src/middle.lus", "import broken;\npub size = Type;\n"),
            ("src/main.lus", "import middle;\n"),
        ],
        &["src"],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS0001"]);
    // The file with the syntax error, and the one that is not checked because
    // of it, both answer `NotChecked` and never that the name is unknown.
    assert_eq!(
        member(&mut session, "broken", "x"),
        Err(MemberError::NotChecked)
    );
    assert_eq!(
        member(&mut session, "middle", "size"),
        Err(MemberError::NotChecked)
    );
    assert_eq!(
        member(&mut session, "middle", "nothing"),
        Err(MemberError::NotChecked)
    );
    // The lookups need no such case: a module that is not `Ok` has no item
    // and no bare name, and the module that imports it is not checked either.
    for name in ["broken", "middle", "main"] {
        assert_eq!(find(&mut session, name, 9, "size"), None, "{name}");
        assert_eq!(find_head(&mut session, name, 9, "size"), None, "{name}");
        let id = module(&session, name);
        assert!(session.items(id).is_empty(), "{name}");
        assert!(session.bare_imports(id).is_empty(), "{name}");
    }
    // An alias of a module that is not checked is still a module at the head
    // of a path: what it has no item of is what `member` answers for.
    assert_eq!(
        find_head(&mut session, "main", 9, "middle"),
        Some("module middle".to_string())
    );
}

#[test]
fn an_item_of_another_session_reaches_nothing() {
    let session = main_file("size = Type;\n");
    let far = ModuleId::new(99);
    assert!(session.items(far).is_empty());
    assert!(session.bare_imports(far).is_empty());
    let mut session = session;
    let sym = session.interner.intern("size");
    assert_eq!(session.lookup(far, 3, sym), None);
    assert_eq!(session.lookup_head(far, 3, sym), None);
    // A module the session has not got is no module that was checked.
    assert_eq!(session.member(far, sym), Err(MemberError::NotChecked));
}

#[test]
#[ignore = "LATER: M1"]
fn collect_reports_nothing_on_the_library_of_the_repository() {
    let root = lus_testkit::repo_root();
    let library = root.join("std").to_string_lossy().into_owned();
    let examples = root.join("examples").to_string_lossy().into_owned();
    let roots = [("std".to_string(), library.clone())];
    let mut session = load(&DiskFiles, &roots, &[library, examples]);
    collect(&mut session);
    assert!(
        session.diagnostics().is_empty(),
        "{:?}",
        session
            .diagnostics()
            .iter()
            .map(|diag| (diag.code.to_string(), at(&session, diag)))
            .collect::<Vec<_>>()
    );
    // Every module was checked, so every one of them has its items.
    for found in session.modules() {
        assert_eq!(found.state, ModuleState::Ok, "{}", found.name);
        assert!(!session.items(found.id).is_empty(), "{}", found.name);
    }
    // One name of the library, reached the way a file of it reaches it.
    assert_eq!(
        member(&mut session, "memory", "alloc_cell"),
        Ok("memory.alloc_cell".to_string())
    );
}

/// Every `.lus` file under a directory, at any depth, sorted.
fn lus_files(dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    walk(dir, &mut found);
    found.sort();
    found
}

fn walk(dir: &Path, found: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, found);
        } else if path.extension().is_some_and(|end| end == "lus") {
            found.push(path);
        }
    }
}

/// A file, a 1-based line and an error code: what a marker says and what a run
/// reports.
type Marked = Vec<(String, u32, String)>;

/// The file, the line and the code of every error of a run over one case
/// folder, and the same of every marker of its files.
fn case(folder: &Path, lib: &Path) -> (Marked, Marked) {
    let roots = [
        folder.to_string_lossy().into_owned(),
        lib.to_string_lossy().into_owned(),
    ];
    let main = folder.join("main.lus").to_string_lossy().into_owned();
    let mut session = load(&DiskFiles, &rooted(&roots), &[main]);
    collect(&mut session);
    let mut found: Marked = session
        .diagnostics()
        .iter()
        .map(|diag| {
            let (path, line) = at(&session, diag);
            (path, line, diag.code.to_string())
        })
        .collect();
    found.sort();
    let mut markers = Vec::new();
    for file in lus_files(folder) {
        let text = fs::read_to_string(&file).unwrap_or_default();
        let path = file.to_string_lossy().into_owned();
        for (line, code) in lus_testkit::expectations(&text) {
            markers.push((path.clone(), line, code));
        }
    }
    markers.sort();
    (found, markers)
}

#[test]
#[ignore = "LATER: M1"]
fn every_case_folder_meets_its_markers() {
    let root = lus_testkit::repo_root();
    let base = root.join("compiler/tests/modules");
    let lib = base.join("lib");
    let mut folders = Vec::new();
    for kind in ["fail", "ok"] {
        let Ok(entries) = fs::read_dir(base.join(kind)) else {
            panic!("no case folder under {}", base.join(kind).display());
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                folders.push((kind, path));
            }
        }
    }
    folders.sort();
    assert!(folders.len() > 20, "found {} cases", folders.len());
    for (kind, folder) in folders {
        let (found, markers) = case(&folder, &lib);
        // A case whose markers and errors are both empty would pass whatever
        // the code does, so each kind says what it expects of them.
        assert_eq!(markers.is_empty(), kind == "ok", "{}", folder.display());
        assert_eq!(found, markers, "{}", folder.display());
    }
}
