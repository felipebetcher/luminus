//! The tests of `collect` and of the lookups: what is in scope where, what a
//! definition or a pattern binds from a module, and every error of the top
//! level.

use std::fs;
use std::path::{Path, PathBuf};

use lus_diag::diagnostic::{Data, Diagnostic};

use crate::files::{DiskFiles, MemoryFiles};
use crate::graph::load;
use crate::items::{ItemKind, ItemRef, collect};
use crate::lookup::{Head, MemberError};
use crate::session::{ModuleId, ModuleState, Session};

/// The two modules every file has without saying so, empty, in the root
/// `std`. A test that needs a name in one of them writes its own file over
/// it.
const LIB: &[(&str, &str)] = &[("lib/prelude.lus", ""), ("lib/fixed_integers.lus", "")];

/// A run over files in memory with `src` as the root `src` and `lib` as the
/// root `std`, with the items collected.
fn run(files: &[(&str, &str)], inputs: &[&str]) -> Session {
    let mut memory = MemoryFiles::with(LIB);
    for (path, text) in files {
        memory.insert(path, text);
    }
    let roots = vec![
        ("src".to_string(), "src".to_string()),
        ("std".to_string(), "lib".to_string()),
    ];
    let inputs: Vec<String> = inputs.iter().map(|path| (*path).to_string()).collect();
    let mut session = load(&memory, &roots, &inputs);
    collect(&mut session);
    session
}

/// A run of one file, `src/main.lus`.
fn main_file(text: &str) -> Session {
    run(&[("src/main.lus", text)], &["src/main.lus"])
}

/// A run of `src/main.lus` next to other files of the root `src`.
fn with(files: &[(&str, &str)], main: &str) -> Session {
    let mut all = files.to_vec();
    all.push(("src/main.lus", main));
    run(&all, &["src/main.lus"])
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
        other => panic!(
            "one error was expected, and there are {}: {:?}",
            other.len(),
            codes(session)
        ),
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

/// Where each note of an error points.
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

/// What a name stands for, as the tests read it.
fn head(session: &Session, head: Head) -> String {
    match head {
        Head::Item(item) => shown(session, item),
        Head::Module(target) => format!("module {}", session.name_of(target)),
    }
}

/// What a name reaches at the top-level statement `at` of a module.
fn find(session: &mut Session, from: &str, at: u32, name: &str) -> Option<String> {
    let id = module(session, from);
    let sym = session.interner.intern(name);
    session
        .lookup(id, at, sym)
        .map(|found| head(session, found))
}

/// What `module.name` reaches, or why it reaches nothing.
fn member(session: &mut Session, target: &str, name: &str) -> Result<String, MemberError> {
    let id = module(session, target);
    let sym = session.interner.intern(name);
    session.member(id, sym).map(|found| head(session, found))
}

/// The near names a module offers for one it does not have.
fn near(session: &mut Session, target: &str, name: &str) -> Vec<String> {
    let id = module(session, target);
    let sym = session.interner.intern(name);
    session.near_names(id, sym)
}

/// The names of the items of a module, in source order, each with its `public`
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

/// The names a module binds that are no item, each with its `public`.
fn bound(session: &Session, name: &str) -> Vec<(String, bool)> {
    let id = module(session, name);
    session
        .bound(id)
        .iter()
        .map(|found| {
            (
                session.interner.get(found.name.sym).to_string(),
                found.is_pub,
            )
        })
        .collect()
}

#[test]
fn an_item_is_in_scope_from_the_statement_after_it() {
    let mut session = main_file("first = Type;\nsecond = Type;\n");
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        items(&session, "src.main"),
        vec![
            ("first".to_string(), false, 0),
            ("second".to_string(), false, 1)
        ]
    );
    // Nothing is in scope before it is written.
    assert_eq!(find(&mut session, "src.main", 0, "first"), None);
    assert_eq!(
        find(&mut session, "src.main", 1, "first"),
        Some("src.main.first".to_string())
    );
    assert_eq!(find(&mut session, "src.main", 1, "second"), None);
}

#[test]
fn a_forward_declaration_puts_the_name_in_scope_at_once() {
    // Statement 0 declares, 1 uses, 2 defines, 3 uses again.
    let mut session = main_file("size: Type;\nuse_one = size;\nsize = Type;\nuse_two = size;\n");
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        items(&session, "src.main"),
        vec![
            ("use_one".to_string(), false, 1),
            ("size".to_string(), false, 0),
            ("use_two".to_string(), false, 3),
        ]
    );
    assert_eq!(find(&mut session, "src.main", 0, "size"), None);
    for at in 1..=3 {
        assert_eq!(
            find(&mut session, "src.main", at, "size"),
            Some("src.main.size".to_string()),
            "at {at}"
        );
    }
}

#[test]
fn an_item_carries_its_declaration_and_its_definition() {
    let session = main_file(
        "public size: Type;\npublic size = Type;\nexternal one: free Type;\nexternal two: Type;\n",
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    let id = module(&session, "src.main");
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
        vec![ItemKind::Def, ItemKind::Extern, ItemKind::Extern]
    );
    assert!(found.iter().skip(1).all(|item| item.declaration.is_none()));
}

#[test]
fn an_item_hides_a_name_of_the_prelude() {
    let mut session = run(
        &[
            ("lib/prelude.lus", "public size = Type;\n"),
            ("src/main.lus", "size = Type;\nuse = size;\n"),
        ],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    // Before the definition the prelude answers, after it the item does.
    assert_eq!(
        find(&mut session, "src.main", 0, "size"),
        Some("std.prelude.size".to_string())
    );
    assert_eq!(
        find(&mut session, "src.main", 1, "size"),
        Some("src.main.size".to_string())
    );
}

#[test]
fn a_bare_name_that_is_a_root_and_a_name_of_the_prelude_is_the_prelude_s() {
    // As a bare name the prelude wins; as the head of a path the root does,
    // which the graph covers.
    let mut session = run(
        &[
            ("lib/prelude.lus", "public src = Type;\n"),
            ("src/main.lus", "b = src;\n"),
        ],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        find(&mut session, "src.main", 1, "src"),
        Some("std.prelude.src".to_string())
    );
}

#[test]
fn a_name_bound_from_a_module_hides_a_name_of_the_prelude() {
    let mut session = run(
        &[
            ("lib/prelude.lus", "public symmetry = Type;\n"),
            (
                "src/bag.lus",
                "public symmetry = Type;\npublic other = Type;\n",
            ),
            (
                "src/main.lus",
                "(symmetry, other) = src.bag;\nuse = symmetry;\n",
            ),
        ],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        find(&mut session, "src.main", 0, "symmetry"),
        Some("std.prelude.symmetry".to_string())
    );
    assert_eq!(
        find(&mut session, "src.main", 1, "symmetry"),
        Some("src.bag.symmetry".to_string())
    );
}

#[test]
fn a_name_of_the_prelude_is_bare_in_every_module_but_the_prelude() {
    let mut session = run(
        &[
            (
                "lib/prelude.lus",
                "public size = Type;\npublic other = Type;\n",
            ),
            ("lib/fixed_integers.lus", "public word = Type;\n"),
            ("src/main.lus", "use = Type;\n"),
        ],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        find(&mut session, "src.main", 0, "size"),
        Some("std.prelude.size".to_string())
    );
    assert_eq!(
        find(&mut session, "src.main", 0, "word"),
        Some("std.fixed_integers.word".to_string())
    );
    // The prelude reaches nothing, not even itself.
    assert_eq!(find(&mut session, "std.prelude", 0, "size"), None);
    assert_eq!(find(&mut session, "std.prelude", 2, "word"), None);
    // The fixed integers module reaches the prelude, and not the other way round.
    assert_eq!(
        find(&mut session, "std.fixed_integers", 0, "size"),
        Some("std.prelude.size".to_string())
    );
}

#[test]
fn a_definition_whose_value_is_a_module_binds_the_module() {
    let mut session = with(
        &[("src/array_list.lus", "public new = Type;\n")],
        "array_list = src.array_list;\nalso = array_list;\nfirst = array_list.new;\n",
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    // `array_list` and `also` bind the module and are no items; `first` is one.
    assert_eq!(
        bound(&session, "src.main"),
        vec![
            ("array_list".to_string(), false),
            ("also".to_string(), false)
        ]
    );
    assert_eq!(
        items(&session, "src.main"),
        vec![("first".to_string(), false, 2)]
    );
    assert_eq!(
        find(&mut session, "src.main", 2, "also"),
        Some("module src.array_list".to_string())
    );
}

#[test]
fn a_pattern_on_a_module_takes_each_named_field_in_any_order() {
    let mut session = with(
        &[(
            "src/memory.lus",
            "public Pointer = Type;\npublic Heap = Type;\npublic read = Type;\n",
        )],
        "(read = rd, Heap, Pointer) = src.memory;\n",
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        bound(&session, "src.main"),
        vec![
            ("rd".to_string(), false),
            ("Heap".to_string(), false),
            ("Pointer".to_string(), false)
        ]
    );
    assert_eq!(
        find(&mut session, "src.main", 1, "rd"),
        Some("src.memory.read".to_string())
    );
    // A field is bound under the name the file writes, and only there.
    assert_eq!(find(&mut session, "src.main", 1, "read"), None);
}

#[test]
fn a_pattern_of_one_entry_writes_it_by_name() {
    let mut session = with(
        &[("src/ord.lus", "public fixed_integer_maximum = Type;\n")],
        "(fixed_integer_maximum = fixed_integer_maximum) = src.ord;\n",
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        find(&mut session, "src.main", 1, "fixed_integer_maximum"),
        Some("src.ord.fixed_integer_maximum".to_string())
    );
}

#[test]
fn a_pattern_of_one_entry_by_name_takes_one_field() {
    let mut session = with(
        &[("src/ord.lus", "public fixed_integer_maximum = Type;\n")],
        "(fixed_integer_maximum = biggest) = src.ord;\n",
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        find(&mut session, "src.main", 1, "biggest"),
        Some("src.ord.fixed_integer_maximum".to_string())
    );
}

#[test]
fn pub_in_a_pattern_exports_the_name_the_file_binds() {
    let mut session = run(
        &[
            (
                "src/memory.lus",
                "public join = Type;\npublic split = Type;\n",
            ),
            (
                "src/facade.lus",
                "(public join = mend, split) = src.memory;\n",
            ),
            ("src/main.lus", "(mend = mend) = src.facade;\n"),
        ],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        member(&mut session, "src.facade", "mend"),
        Ok("src.memory.join".to_string())
    );
    // A name the pattern binds without `public` is not a field of the module.
    assert!(matches!(
        member(&mut session, "src.facade", "split"),
        Err(MemberError::NotPub { .. })
    ));
    assert!(matches!(
        member(&mut session, "src.facade", "join"),
        Err(MemberError::Unknown)
    ));
}

#[test]
fn a_pub_module_binding_is_a_field_that_is_a_module() {
    let mut session = run(
        &[
            ("src/array_list.lus", "public push = Type;\n"),
            ("src/lib.lus", "public array_list = src.array_list;\n"),
            (
                "src/main.lus",
                "v = src.lib.array_list;\n(push = push) = src.lib.array_list;\n",
            ),
        ],
        &["src/main.lus"],
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        member(&mut session, "src.lib", "array_list"),
        Ok("module src.array_list".to_string())
    );
    assert_eq!(
        find(&mut session, "src.main", 1, "v"),
        Some("module src.array_list".to_string())
    );
    assert_eq!(
        find(&mut session, "src.main", 2, "push"),
        Some("src.array_list.push".to_string())
    );
}

#[test]
fn a_field_written_as_its_own_name_says_to_write_the_name() {
    let mut session = with(
        &[(
            "src/array_list.lus",
            "public grow = Type;\npublic new = Type;\n",
        )],
        "(new, grow = grow) = src.array_list;\n",
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS2020");
    assert_eq!(
        diag.message,
        "`grow = grow` names the field twice: write `grow`"
    );
    // The name is bound all the same, so the rest of the file finds it.
    assert_eq!(
        find(&mut session, "src.main", 1, "grow"),
        Some("src.array_list.grow".to_string())
    );
}

#[test]
fn a_field_bound_to_nothing_or_to_no_name_is_refused() {
    let session = with(
        &[(
            "src/array_list.lus",
            "public grow = Type;\npublic new = Type;\n",
        )],
        "(new, grow = _) = src.array_list;\n",
    );
    assert_eq!(
        only(&session).message,
        "`grow = _` binds nothing: leave it out"
    );
    let session = with(
        &[(
            "src/array_list.lus",
            "public grow = Type;\npublic new = Type;\n",
        )],
        "(new, grow = .Yes) = src.array_list;\n",
    );
    assert_eq!(codes(&session), vec!["LUS2020"]);
}

#[test]
fn a_pattern_binding_at_the_top_level_on_a_value_is_refused() {
    let session = main_file("pair = Type;\n(a, b) = pair;\n");
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS0005");
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
}

#[test]
fn a_member_is_the_pub_name_of_that_module() {
    let mut session = with(
        &[(
            "src/array_list.lus",
            "public new = Type;\npublic get = Type;\nhidden = Type;\n",
        )],
        "array_list = src.array_list;\n",
    );
    assert!(session.diagnostics().is_empty(), "{:?}", codes(&session));
    assert_eq!(
        member(&mut session, "src.array_list", "new"),
        Ok("src.array_list.new".to_string())
    );
    let Err(MemberError::NotPub {
        module: owner,
        span,
    }) = member(&mut session, "src.array_list", "hidden")
    else {
        panic!("`hidden` is not public");
    };
    assert_eq!(owner, module(&session, "src.array_list"));
    assert_eq!(
        span.start,
        "public new = Type;\npublic get = Type;\n".len() as u32
    );
    assert_eq!(
        member(&mut session, "src.array_list", "nw"),
        Err(MemberError::Unknown)
    );
    assert_eq!(
        near(&mut session, "src.array_list", "nw"),
        vec!["new".to_string()]
    );
    // A name that is not `public` is never offered as a close one.
    assert_eq!(
        member(&mut session, "src.array_list", "hidde"),
        Err(MemberError::Unknown)
    );
    assert!(near(&mut session, "src.array_list", "hidde").is_empty());
}

#[test]
fn a_name_a_module_does_not_have_offers_the_near_ones() {
    let session = with(
        &[(
            "src/array_list.lus",
            "public new = Type;\npublic get = Type;\n",
        )],
        "(nw, get) = src.array_list;\n",
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1004");
    assert_eq!(diag.message, "`array_list` has no `nw`");
    assert_eq!(field(diag, "closest"), vec!["new"]);
    assert_eq!(field(diag, "where"), vec!["src.array_list"]);
    let session = with(
        &[(
            "src/array_list.lus",
            "public new = Type;\npublic get = Type;\n",
        )],
        "(shrink, get) = src.array_list;\n",
    );
    assert!(!has_field(only(&session), "closest"));
}

#[test]
fn a_name_that_is_not_pub_points_at_its_definition() {
    let session = with(
        &[("src/array_list.lus", "hidden = Type;\npublic new = Type;\n")],
        "(hidden, new) = src.array_list;\n",
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1005");
    assert_eq!(field(diag, "module"), vec!["src.array_list"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 1));
    assert_eq!(
        notes(&session, diag),
        vec![("src/array_list.lus".to_string(), 1)]
    );
}

#[test]
fn each_entry_of_a_pattern_is_a_site_of_its_own() {
    let mut session = with(
        &[("src/array_list.lus", "public new = Type;\nhidden = Type;\n")],
        "(nw, shrink, hidden, new) = src.array_list;\n",
    );
    assert_eq!(codes(&session), vec!["LUS1004", "LUS1004", "LUS1005"]);
    let names: Vec<String> = session
        .diagnostics()
        .iter()
        .flat_map(|diag| field(diag, "name"))
        .collect();
    assert_eq!(names, vec!["nw", "shrink", "hidden"]);
    // The entry that is right is bound all the same.
    assert_eq!(
        find(&mut session, "src.main", 1, "new"),
        Some("src.array_list.new".to_string())
    );
}

#[test]
fn a_forward_declaration_with_no_definition_is_reported_at_the_declaration() {
    let session = main_file("first: Type;\nsize = Type;\n");
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1006");
    assert_eq!(field(diag, "name"), vec!["first"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 1));
    assert!(diag.notes.is_empty());
    assert_eq!(
        items(&session, "src.main"),
        vec![("size".to_string(), false, 1)]
    );
}

#[test]
fn a_name_defined_twice_is_reported_at_the_second() {
    let session = main_file("size = Type;\nsize = Type;\n");
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1007");
    assert_eq!(field(diag, "name"), vec!["size"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
    assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
    // The statement that is LUS1007 is no item.
    assert_eq!(
        items(&session, "src.main"),
        vec![("size".to_string(), false, 0)]
    );
}

#[test]
fn each_name_defined_twice_is_reported_once() {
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
fn a_forward_declaration_that_is_reported_is_never_also_undefined() {
    let session = main_file("size: Type;\nsize: Type;\nsize = Type;\n");
    assert_eq!(
        at(&session, only(&session)),
        ("src/main.lus".to_string(), 2)
    );
    assert_eq!(
        items(&session, "src.main"),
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
fn an_extern_never_defines_a_forward_declaration() {
    for ty in ["Type", "free Type"] {
        let session = main_file(&format!("size: Type;\nexternal size: {ty};\n"));
        // The declaration was answered, badly, so it is no LUS1006 as well.
        let diag = only(&session);
        assert_eq!(diag.code.to_string(), "LUS1007", "{ty}");
        assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2), "{ty}");
        assert_eq!(
            notes(&session, diag),
            vec![("src/main.lus".to_string(), 1)],
            "{ty}"
        );
        assert!(items(&session, "src.main").is_empty(), "{ty}");
    }
}

#[test]
fn one_name_from_two_modules_is_reported_at_the_second() {
    let session = with(
        &[
            ("src/one.lus", "public size = Type;\npublic first = Type;\n"),
            (
                "src/two.lus",
                "public size = Type;\npublic second = Type;\n",
            ),
        ],
        "(size, first) = src.one;\n(size, second) = src.two;\n",
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1007");
    assert_eq!(field(diag, "name"), vec!["size"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
    assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
}

#[test]
fn a_name_from_a_module_and_an_item_of_one_name_are_reported_at_the_item() {
    let session = with(
        &[("src/one.lus", "public size = Type;\n")],
        "(size) = src.one;\nsize = Type;\n",
    );
    // `(size)` is a pattern of one entry, which takes the field of that name
    // (`lang.md` 2.13), so it is reported as a longer pattern is.
    assert_eq!(codes(&session), vec!["LUS1007"]);
    let session = with(
        &[("src/one.lus", "public size = Type;\npublic other = Type;\n")],
        "(size, other) = src.one;\nsize = Type;\n",
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1007");
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
    assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
    assert!(items(&session, "src.main").is_empty());
}

#[test]
fn two_modules_bound_to_one_name_are_reported_at_the_second() {
    let session = with(
        &[
            ("src/std/array_list.lus", "public new = Type;\n"),
            ("src/array_list.lus", "public get = Type;\n"),
        ],
        "array_list = src.std.array_list;\narray_list = src.array_list;\n",
    );
    let diag = only(&session);
    assert_eq!(diag.code.to_string(), "LUS1007");
    assert_eq!(field(diag, "name"), vec!["array_list"]);
    assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
}

#[test]
fn a_definition_that_disagrees_with_its_declaration_on_pub_is_reported() {
    for (text, message) in [
        (
            "size: Type;\npublic size = Type;\n",
            "`size` is defined `public` and declared without it",
        ),
        (
            "public size: Type;\nsize = Type;\n",
            "`size` is declared `public` and defined without it",
        ),
    ] {
        let session = main_file(text);
        let diag = only(&session);
        assert_eq!(diag.code.to_string(), "LUS1009", "{text}");
        assert_eq!(diag.message, message, "{text}");
        assert_eq!(at(&session, diag), ("src/main.lus".to_string(), 2));
        assert_eq!(notes(&session, diag), vec![("src/main.lus".to_string(), 1)]);
    }
    // The declaration is the rule, so the item follows it.
    let session = main_file("public size: Type;\nsize = Type;\n");
    assert_eq!(
        items(&session, "src.main"),
        vec![("size".to_string(), true, 0)]
    );
}

#[test]
fn a_member_of_a_module_that_was_not_checked_says_so() {
    let mut session = run(
        &[
            ("src/broken.lus", "x = ;\n"),
            (
                "src/middle.lus",
                "broken = src.broken;\npublic size = Type;\n",
            ),
            ("src/main.lus", "middle = src.middle;\n"),
        ],
        &["src/main.lus"],
    );
    assert_eq!(codes(&session), vec!["LUS0001"]);
    // The file with the syntax error, and the one that is not checked because
    // of it, both answer `NotChecked` and never that the name is unknown.
    for (name, field) in [
        ("src.broken", "x"),
        ("src.middle", "size"),
        ("src.middle", "no"),
    ] {
        assert_eq!(
            member(&mut session, name, field),
            Err(MemberError::NotChecked),
            "{name}.{field}"
        );
    }
    for name in ["src.broken", "src.middle", "src.main"] {
        assert_eq!(find(&mut session, name, 9, "size"), None, "{name}");
        let id = module(&session, name);
        assert!(session.items(id).is_empty(), "{name}");
        assert!(session.bound(id).is_empty(), "{name}");
    }
}

#[test]
fn an_item_of_another_session_reaches_nothing() {
    let session = main_file("size = Type;\n");
    let far = ModuleId::new(99);
    assert!(session.items(far).is_empty());
    assert!(session.bound(far).is_empty());
    let mut session = session;
    let sym = session.interner.intern("size");
    assert_eq!(session.lookup(far, 3, sym), None);
    // A module the session has not got is no module that was checked.
    assert_eq!(session.member(far, sym), Err(MemberError::NotChecked));
}

#[test]
fn collect_reports_nothing_on_the_library_of_the_repository() {
    let root = lus_testkit::repo_root();
    let library = root.join("std").to_string_lossy().into_owned();
    let examples = root.join("examples").to_string_lossy().into_owned();
    let roots = [
        ("std".to_string(), library.clone()),
        ("examples".to_string(), examples.clone()),
    ];
    let files = crate::tests::target_over_disk(&library);
    let mut session = load(&files, &roots, &[library, examples]);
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
        member(&mut session, "std.memory", "allocate"),
        Ok("std.memory.allocate".to_string())
    );
    assert_eq!(
        find(&mut session, "std.array_list", 30, "memory"),
        Some("module std.memory".to_string())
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
/// folder, the types and the passes included, and the same of every marker
/// of its files.
fn case(folder: &Path, lib: &Path) -> (Marked, Marked) {
    let roots = [
        ("case".to_string(), folder.to_string_lossy().into_owned()),
        ("std".to_string(), lib.to_string_lossy().into_owned()),
    ];
    let main = folder.join("main.lus").to_string_lossy().into_owned();
    let mut session = load(&DiskFiles, &roots, &[main]);
    collect(&mut session);
    let mut run = crate::top::elaborate(&session);
    let passes = crate::passes::run(&mut run);
    let mut found: Marked = session
        .diagnostics()
        .iter()
        .chain(run.diagnostics())
        .chain(&passes)
        .map(|diag| {
            let (path, line) = at(&session, diag);
            let code = diag.code.to_string();
            let code = match diag.is_error() {
                true => code,
                false => lus_testkit::warning(&code),
            };
            (path, line, code)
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
