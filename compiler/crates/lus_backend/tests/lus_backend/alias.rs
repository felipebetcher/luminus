//! What the body of a function says of the addresses it takes
//! (`lang.md` 5), on definitions elaborated and checked as `lus check` does:
//! the table of `lus_core::check::alias`, binder by binder.

use std::collections::BTreeMap;

use lus_core::check::alias::{Table, Told};
use lus_core::ids::GlobalId;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The disk, and one more file in memory at a path of its own.
struct WithMain {
    main: (String, String),
}

impl Files for WithMain {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if self.main.0 == path {
            Ok(self.main.1.clone())
        } else {
            DiskFiles.read(path)
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        if self.main.0 == path {
            Some(path.to_string())
        } else {
            DiskFiles.identity(path)
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        DiskFiles.list(dir)
    }
}

/// What the table says of every binder of each definition of `source`, by
/// the name of the definition.
fn told_of(source: &'static str) -> BTreeMap<String, Vec<Told>> {
    with_big_stack(move || {
        let root = repo_root();
        let std = root.join("std").to_string_lossy().into_owned();
        // Beside the library, not under its root, so the module is `main`.
        let at = root.join("main.lus").to_string_lossy().into_owned();
        let files = WithMain {
            main: (at.clone(), source.to_string()),
        };
        let mut session = load(&files, &[("std".to_string(), std)], &[at]);
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        let errors = passes::run(&mut run);
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(errors.is_empty(), "{errors:?}");
        let defs: Vec<(String, GlobalId)> = run
            .definitions()
            .iter()
            .filter(|defined| session.name_of(defined.module) == "main")
            .map(|defined| (run.ctx().text_of(defined.name), defined.global))
            .collect();
        let cx = run.ctx().cx();
        let mut table = Table::new();
        defs.into_iter()
            .map(|(name, global)| (name, table.told(cx.store(), cx.signature(), global)))
            .collect()
    })
}

/// Nothing is said.
const SILENT: Told = Told {
    noalias: false,
    readonly: false,
    held: false,
};

/// The cell is reached through the address alone, and written.
const WRITTEN: Told = Told {
    noalias: true,
    readonly: false,
    held: true,
};

/// The cell is reached through the address alone, and only read.
const READ: Told = Told {
    noalias: true,
    readonly: true,
    held: true,
};

const PROGRAM: &str = r#"
(Ref, Access, Frozen) = std.memory;

Box = type {
    Box(p: Ref(u64)),
};

put = function (p: Ref(u64), old: ghost u64, w: Access(p, old), value: u64) -> (w: Access(p, value)) {
    mut p.deref = value;
};

get = function (p: Ref(u64), value: ghost u64, r: Access(p, value, part = _)) -> (got: u64, r) {
    (got = p.deref)
};

twice = function (p: Ref(u64), old: ghost u64, w: Access(p, old)) -> (w: Access(p, 5)) {
    put(p, value = 4);
    put(p, value = 5);
};

poke = function (
    p: ghost Ref(u64),
    old: ghost u64,
    w: Access(p, old),
    b: Ref(Box),
    rb: Access(b, .Box(p), part = _),
) -> (w: Access(p, 7), rb) {
    q = b.p;
    mut q.deref = 7;
};

both = function (
    p: Ref(u64),
    old: ghost u64,
    w: Access(p, old),
    b: Ref(Box),
    rb: Access(b, .Box(p), part = _),
) -> (x: u64, w: Access(p, 7), rb) {
    mut p.deref = 1;
    poke(b);
    (x = p.deref)
};

keep = function (
    p: Ref(u64),
    value: ghost u64,
    r: Access(p, value, part = _),
    b: Ref(Box),
    old: ghost Box,
    wb: Access(b, old),
) -> (got: u64, r, wb: Access(b, .Box(p))) {
    mut b.deref = .Box(p);
    (got = p.deref)
};

through = function (
    p: Ref(u64),
    value: ghost u64,
    r: Access(p, value, part = _),
    run: function (p: Ref(u64)) -> u64,
) -> (got: u64, r) {
    (got = run(p))
};

frozen = function (p: Ref(u64), value: ghost u64, fact: Frozen(p, value)) -> (got: u64) {
    (got = p.deref)
};

untouched = function (p: Ref(u64)) -> u64 {
    7
};

at = function (
    items: List(u64),
    values: Ref(Array(u64, length(items))),
    r: Access(values, items, part = _),
    i: u64,
    inside: Lt(nat(i), length(items)),
) -> (got: u64, r) {
    (got = values[i])
};

// A write at an index is `forget_at`, `write_at` and a `cast` of the access.
set = function (
    n: u64,
    values: Ref(Array(u64, nat(n))),
    cells: ghost Array(u64, nat(n)),
    w: Access(values, cells),
    i: u64,
    inside: Lt(nat(i), nat(n)),
) -> (w: Access(values, update(cells, nat(i), .Init(3)))) {
    mut values[i] = 3;
};

moved = function (p: Ref(u64), a: Content(u64), b: Content(u64), same: Eq(a, b), w: Access(p, a)) -> (w: Access(p, 9)) {
    moved = cast(value = w, Family = function (x) { Access(p, x) }, eq = same);
    mut p.deref = 9;
};
"#;

/// What is said of the binder of that number of a definition.
fn binder(told: &BTreeMap<String, Vec<Told>>, name: &str, number: usize) -> Told {
    let Some(binders) = told.get(name) else {
        panic!("no definition {name}");
    };
    match binders.get(number) {
        Some(told) => *told,
        None => panic!("{name} has no binder {number}"),
    }
}

#[test]
fn the_table_follows_the_token_and_not_the_signature() {
    let told = told_of(PROGRAM);

    // A write and a read through the parameter, with its own access.
    assert_eq!(binder(&told, "put", 0), WRITTEN);
    assert_eq!(binder(&told, "get", 0), READ);
    // A callee that takes the access at the same address, in a binder that
    // is `noalias` itself.
    assert_eq!(binder(&told, "twice", 0), WRITTEN);
    // A read at an index of an array, through a part of its access.
    assert_eq!(binder(&told, "at", 1), READ);
    // A write at an index, and an access given another type by `cast`,
    // which gives it back as it is.
    assert_eq!(binder(&told, "set", 1), WRITTEN);
    assert_eq!(binder(&told, "moved", 0), WRITTEN);

    // `poke` uses the access to the cell of `p` at an address it reads from
    // a record, so nothing is said of `p`, there or in `both`, which gives
    // `poke` that access. The record itself is only read, through `b`.
    assert_eq!(binder(&told, "poke", 0), SILENT);
    assert_eq!(binder(&told, "poke", 3), READ);
    assert_eq!(binder(&told, "both", 0), SILENT);
    assert_eq!(binder(&told, "both", 3), READ);

    // An address that is stored is reached from where it was put.
    assert_eq!(binder(&told, "keep", 0), SILENT);
    // The part of `r` is a binder too, written before it.
    assert_eq!(binder(&told, "keep", 4), WRITTEN);
    // A function value may be any function.
    assert_eq!(binder(&told, "through", 0), SILENT);
    // A `Frozen` is a fact, which is copied: the access a read finds from
    // it is not the parameter's.
    assert_eq!(binder(&told, "frozen", 0), SILENT);
    // No access, no word.
    assert_eq!(binder(&told, "untouched", 0), SILENT);

    // Nothing is said of any other binder.
    let said: Vec<(&str, usize)> = told
        .iter()
        .flat_map(|(name, binders)| {
            binders
                .iter()
                .enumerate()
                .filter(|(_, one)| **one != SILENT)
                .map(|(number, _)| (name.as_str(), number))
        })
        .collect();
    assert_eq!(
        said,
        vec![
            ("at", 1),
            ("both", 3),
            ("get", 0),
            ("keep", 4),
            ("moved", 0),
            ("poke", 3),
            ("put", 0),
            ("set", 1),
            ("twice", 0),
        ]
    );
}
