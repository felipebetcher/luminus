//! The kernel over the library that is written in the language of
//! `lang.md` as it stands: every declaration that the elaborator and the
//! passes over the core accepted, file by file, whatever the other
//! declarations of the file did.
//!
//! A refusal is a bug in the compiler (`lang.md` section 8, LUS7001): in the
//! kernel, or in what made the term. The ones listed here are known, each
//! with the rule that says who is wrong. A refusal that is not listed fails
//! the test, and so does a listed one that is gone.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::mpsc;
use std::time::Duration;

use lus_core::ids::{CtorId, GlobalId, TypeConId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::SOME_VALUE;
use lus_diag::span::Loc;
use lus_elab::items::ItemRef;
use lus_elab::{DiskFiles, Elaboration, Session, collect, load};
use lus_kernel::Named;

/// The variable that says where the library sits, from the root of the
/// repository. With none set there is nothing to read.
const LIBRARY: &str = "LUS_LIBRARY";

/// How long one file may take. A file that does not end is skipped and
/// named.
const LIMIT: Duration = Duration::from_secs(30);

/// The files that do not end within [`LIMIT`], known.
const ENDLESS: &[&str] = &[];

/// The reason of a refusal for a type that is not the one its place asks.
const MISMATCH: &str = "the type of this term is not the type its place asks for";

/// The reason of a refusal for a binder that is used as its class does not
/// allow.
const USES: &str = "the uses of a binder do not fit the class of its type";

/// The reason of a refusal for a `match` whose branches are not the
/// constructors the kernel reads as fitting.
const BRANCHES: &str = "the branches of a match are not exactly the constructors that fit";

/// The reason of a refusal for a decided hole whose evidence the kernel does
/// not read as a proof of its goal.
const EVIDENCE: &str = "the evidence of a decided hole does not prove its goal";

/// The reason of a refusal for a term the kernel has no rule for.
const NOT_YET: &str = "the kernel does not check this rule yet";

/// The refusals that are known: the file, the declaration and the reason.
///
/// Three give a list for an array whose length the kernel does not read
/// equal to the length of the array (`lang.md` 2.10): the `take` of
/// `resize_array`, in its own signature and in the field of `Allocator`
/// that holds it, and the content of a half of an array in `halves.lus`.
/// The `take` is read by `length_take_any` of the prelude, which the
/// signature has no entry for: the kernel reads it where it is told the
/// name ([`KNOWN_WHEN_TOLD`]).
///
/// `size` of `vec.lus` reads a field through the address of a `Vec` with
/// its `items` left out: the access to that cell is cut and mended
/// (`lang.md` 2.10), and the kernel refuses a term the checker made there.
///
/// `no_turn` of `arc.lus` takes a `turn` whose type is an `At` of a `match`
/// on a `Dec`, and gives it to `at_objective` under each branch of a `match`
/// on that `Dec`: the kernel reads a use of `turn` that the class of its
/// type does not allow (`lang.md` 1.3).
///
/// The others are the integers of `lang.md` 2.11, which the kernel does not
/// read yet as the checker does. `nat(x)` of a literal is that literal as a
/// `Nat`, with the width of the integer as the first argument of `nat`, and
/// `eq` on two literals is one side of its `Dec`. The kernel leaves both
/// stuck, so what holds by computing them does not hold to it:
///
/// - A type that is another once they compute: `open_above` and `final_at`
///   of `arc.lus`, which refute a fact of `nat(value)` where `value` is `0`,
///   `new` of `vec.lus`, whose `sub(nat(cap), nat(0))` empty cells are
///   `nat(cap)` of them, and `start` of `flag.lus`, whose cell holds the
///   phase of `0`, a `match` on `eq` of two literals.
/// - A `match` on what a state guards, where the state is a literal and
///   one constructor fits: `was_held` and `was_free` of `mutex.lus`. `make`
///   there gives a token whose type is such a `match`, and the kernel reads
///   a use that the class of the type does not allow.
/// - A hole whose goal is the phase of a literal: `unlock` of `mutex.lus`,
///   which stores `0`.
///
/// And a literal of an integer type that is not `u64` carries its type,
/// which the kernel has no rule for: `swap` of `widths.lus`, whose counts
/// are literals of `u16`.
const KNOWN: &[(&str, &str, &str)] = &[
    ("std/arc.lus", "open_above", MISMATCH),
    ("std/arc.lus", "final_at", MISMATCH),
    ("std/arc.lus", "no_turn", USES),
    ("std/memory.lus", "resize_array", MISMATCH),
    ("std/memory.lus", "Allocator", MISMATCH),
    ("std/mutex.lus", "make", USES),
    ("std/mutex.lus", "was_held", BRANCHES),
    ("std/mutex.lus", "unlock", EVIDENCE),
    ("std/mutex.lus", "was_free", BRANCHES),
    ("std/vec.lus", "new", MISMATCH),
    ("std/vec.lus", "size", MISMATCH),
    ("examples/flag.lus", "start", MISMATCH),
    ("examples/halves.lus", "Summed", MISMATCH),
    ("examples/widths.lus", "swap", NOT_YET),
];

/// The refusals of [`KNOWN`] that are left where the kernel is told the
/// declarations the signature has no entry for ([`named`]). The two of
/// `resize_array` go: its `take` is read by `length_take_any` of the prelude
/// (`lang.md` 2.10). The list of `Summed` is no `take`: its length is a
/// field of the record it is a field of.
const KNOWN_WHEN_TOLD: &[(&str, &str, &str)] = &[
    ("std/arc.lus", "open_above", MISMATCH),
    ("std/arc.lus", "final_at", MISMATCH),
    ("std/arc.lus", "no_turn", USES),
    ("std/mutex.lus", "make", USES),
    ("std/mutex.lus", "was_held", BRANCHES),
    ("std/mutex.lus", "unlock", EVIDENCE),
    ("std/mutex.lus", "was_free", BRANCHES),
    ("std/vec.lus", "new", MISMATCH),
    ("std/vec.lus", "size", MISMATCH),
    ("examples/flag.lus", "start", MISMATCH),
    ("examples/halves.lus", "Summed", MISMATCH),
    ("examples/widths.lus", "swap", NOT_YET),
];

/// One refusal of the kernel: the file under the library, the declaration,
/// and the reason as LUS7001 words it.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Refused {
    file: String,
    declaration: String,
    why: String,
}

/// What the run of one file left.
#[derive(Clone, Default, Debug)]
struct Read {
    /// The declarations of the file, counted.
    declared: usize,
    /// The ones the elaborator and the passes accepted.
    accepted: usize,
    /// The ones of them that mention no declaration with an error, in any
    /// file: the kernel is asked about these.
    asked: usize,
    /// What the kernel refused of them.
    refused: Vec<Refused>,
}

/// The item a global belongs to: its own, or the one of the definition its
/// type was written in.
fn item_of(run: &Elaboration, global: GlobalId) -> Option<ItemRef> {
    if let Some(item) = run.ctx().item_of_global(global) {
        return Some(item);
    }
    let cx = run.ctx().cx();
    let ty = cx.signature().global(global)?.ty;
    let origin = cx.store().origin(ty)?;
    run.ctx()
        .definition_of_origin(origin)
        .map(|definition| definition.item)
}

/// The item a place of the source stands in: the last one whose name is
/// written at or before it, in its file.
fn item_at(session: &Session, loc: Loc) -> Option<ItemRef> {
    let module = session.module_of_file(loc.file)?;
    let mut best: Option<(u32, ItemRef)> = None;
    for (index, item) in (0u32..).zip(session.items(module)) {
        let start = item.name.span.start;
        if start <= loc.span.start && best.is_none_or(|(at, _)| at <= start) {
            best = Some((start, ItemRef { module, index }));
        }
    }
    best.map(|(_, item)| item)
}

/// The globals a global mentions, in its type, in its body, and in the
/// fields of every type former those reach.
fn mentioned_by(store: &TermStore, signature: &Signature, global: GlobalId) -> BTreeSet<GlobalId> {
    let first = lus_kernel::mentions(store, signature, global);
    let mut globals = first.globals;
    let mut formers: Vec<TypeConId> = first.formers.into_iter().collect();
    let mut seen: BTreeSet<TypeConId> = formers.iter().copied().collect();
    while let Some(former) = formers.pop() {
        let found = lus_kernel::former_mentions(store, signature, former);
        globals.extend(found.globals);
        for other in found.formers {
            if seen.insert(other) {
                formers.push(other);
            }
        }
    }
    globals
}

/// The declarations of the library that the kernel reads and the signature
/// has no entry for, each found by its name in its file.
fn named(session: &Session, run: &Elaboration) -> Named {
    let ctx = run.ctx();
    let signature = ctx.cx().signature();
    let global = |file: &str, name: &str| {
        let module = session
            .modules()
            .iter()
            .find(|module| session.sources.path(module.file).ends_with(file))?
            .id;
        run.declared()
            .iter()
            .filter(|declared| declared.module == module)
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .find(|id| {
                signature
                    .global(*id)
                    .is_some_and(|decl| ctx.text_of(decl.name) == name)
            })
    };
    let width = |name: &str| {
        (0..signature.ctor_count()).map(CtorId::new).find(|id| {
            signature.ctor(*id).is_some_and(|ctor| {
                ctx.text_of(ctor.name) == name
                    && signature
                        .type_con(ctor.type_con)
                        .is_some_and(|former| ctx.text_of(former.name) == "Width")
            })
        })
    };
    Named {
        length_take_any: global("std/prelude.lus", "length_take_any"),
        align: global("std/memory.lus", "align"),
        integer: global("std/machine.lus", "Integer"),
        widths: ["W8", "W16", "W32", "W64"].map(width),
        byte: global("std/bytes.lus", "Byte"),
        unaligned: global("std/bytes.lus", "Unaligned"),
    }
}

/// Elaborates one file over the library, runs the passes over its core,
/// and asks the kernel about every declaration of the file that had no
/// error. With `told`, the kernel is told the declarations of [`named`].
fn read(library: &Path, file: &str, told: bool) -> Read {
    let root = |name: &str| {
        (
            name.to_string(),
            library.join(name).to_string_lossy().into_owned(),
        )
    };
    let roots = vec![root("std"), root("examples")];
    let inputs = vec![library.join(file).to_string_lossy().into_owned()];
    let mut session = load(&DiskFiles, &roots, &inputs);
    collect(&mut session);
    let mut run = lus_elab::elaborate(&session);
    let passes = lus_elab::passes::run(&mut run);
    let refused_by_a_pass: BTreeSet<ItemRef> = passes
        .iter()
        .filter_map(|diag| item_at(&session, diag.loc))
        .collect();
    let path = library.join(file);
    let wanted = session.modules().iter().find(|module| {
        Path::new(session.sources.path(module.file)) == path
            || session.sources.path(module.file).ends_with(file)
    });
    let Some(wanted) = wanted.map(|module| module.id) else {
        panic!("{file}: the run holds no module of that file");
    };
    // A declaration that had an error, in any module of the run.
    let cx = run.ctx().cx();
    let mut unsound: BTreeSet<GlobalId> = BTreeSet::new();
    let every: Vec<GlobalId> = run
        .declared()
        .iter()
        .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
        .collect();
    for &global in &every {
        let accepted = item_of(&run, global)
            .is_some_and(|item| !run.failed(item) && !refused_by_a_pass.contains(&item));
        if !accepted {
            unsound.insert(global);
        }
    }
    let refused_itself = unsound.clone();
    // One that mentions it, directly or through another, was checked
    // against what the refused one claims, so the kernel is not asked
    // about it either.
    let mentioned: Vec<(GlobalId, BTreeSet<GlobalId>)> = every
        .iter()
        .map(|&global| (global, mentioned_by(cx.store(), cx.signature(), global)))
        .collect();
    loop {
        let before = unsound.len();
        for (global, found) in &mentioned {
            if found.iter().any(|other| unsound.contains(other)) {
                unsound.insert(*global);
            }
        }
        if unsound.len() == before {
            break;
        }
    }
    let mut left = Read::default();
    let mut asked: Vec<GlobalId> = Vec::new();
    for declared in run.declared() {
        if declared.module != wanted {
            continue;
        }
        for index in declared.globals.0..declared.globals.1 {
            let global = GlobalId::new(index);
            left.declared += 1;
            if !refused_itself.contains(&global) {
                left.accepted += 1;
            }
            if !unsound.contains(&global) {
                asked.push(global);
            }
        }
    }
    left.asked = asked.len();
    let ctx = run.ctx();
    let some_value = |name| ctx.text_of(name) == SOME_VALUE;
    let told = if told {
        named(&session, &run)
    } else {
        Named::default()
    };
    let answer = lus_kernel::check_knowing(
        cx.store(),
        cx.signature(),
        run.check_info(),
        &asked,
        &some_value,
        told,
    );
    for refusal in answer.err().unwrap_or_default() {
        let declaration = cx
            .signature()
            .global(refusal.global)
            .map_or_else(String::new, |decl| ctx.text_of(decl.name));
        if !refusal.origin.is_checker() {
            let loc = ctx.loc(refusal.origin);
            let at = session.sources.position(loc.file, loc.span.start);
            eprintln!(
                "{file}:{}:{}: {declaration}: {}",
                at.line, at.column, refusal.why
            );
        }
        left.refused.push(Refused {
            file: file.to_string(),
            declaration,
            why: refusal.why.to_string(),
        });
    }
    left
}

/// Runs [`read`] on a thread of its own, with a stack for deep terms, and
/// gives `None` when it does not end within [`LIMIT`]. The thread is left
/// behind then: it ends with the test.
fn read_within(library: &Path, file: &str, told: bool) -> Option<Read> {
    let (send, receive) = mpsc::channel();
    let library = library.to_path_buf();
    let name = file.to_string();
    let spawned = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            let _ = send.send(read(&library, &name, told));
        });
    if let Err(error) = spawned {
        panic!("cannot start a thread for {file}: {error}");
    }
    receive.recv_timeout(LIMIT).ok()
}

/// The `.lus` files of one directory of the library, in order, each as
/// `dir/name.lus`.
fn files_of(library: &Path, dir: &str) -> Vec<String> {
    let entries = std::fs::read_dir(library.join(dir))
        .unwrap_or_else(|error| panic!("cannot read {dir} of the library: {error}"));
    let mut found: Vec<String> = entries
        .filter_map(Result::ok)
        .map(|entry| PathBuf::from(entry.file_name()))
        .filter(|name| name.extension().is_some_and(|ext| ext == "lus"))
        .map(|name| format!("{dir}/{}", name.to_string_lossy()))
        .collect();
    found.sort();
    found
}

#[test]
fn the_kernel_refuses_of_the_library_only_what_is_listed() {
    let Ok(library) = std::env::var(LIBRARY) else {
        return;
    };
    let library = lus_testkit::repo_root().join(library);
    let mut files = files_of(&library, "std");
    files.extend(files_of(&library, "examples"));
    assert!(!files.is_empty(), "the library holds no file");
    let mut endless: Vec<String> = Vec::new();
    let mut refused: Vec<Refused> = Vec::new();
    for file in &files {
        match read_within(&library, file, false) {
            Some(read) => {
                eprintln!(
                    "{file}: {} declared, {} accepted, {} asked, {} refused by the kernel",
                    read.declared,
                    read.accepted,
                    read.asked,
                    read.refused.len()
                );
                refused.extend(read.refused);
            }
            None => {
                eprintln!("{file}: skipped, it did not end in {} s", LIMIT.as_secs());
                endless.push(file.clone());
            }
        }
    }
    let known: Vec<Refused> = KNOWN
        .iter()
        .map(|(file, declaration, why)| Refused {
            file: (*file).to_string(),
            declaration: (*declaration).to_string(),
            why: (*why).to_string(),
        })
        .collect();
    assert_eq!(
        refused, known,
        "the refusals of the kernel are not the ones listed"
    );
    let known: Vec<String> = ENDLESS.iter().map(|file| (*file).to_string()).collect();
    assert_eq!(
        endless, known,
        "the files that do not end are not the ones listed"
    );
}

#[test]
fn a_kernel_told_the_names_the_signature_lacks_reads_the_take_of_the_library() {
    let Ok(library) = std::env::var(LIBRARY) else {
        return;
    };
    let library = lus_testkit::repo_root().join(library);
    // The files of the known refusals, each once, in the order of the list.
    let mut files: Vec<&str> = Vec::new();
    for (file, _, _) in KNOWN {
        if !files.contains(file) {
            files.push(file);
        }
    }
    let mut refused: Vec<Refused> = Vec::new();
    for file in files {
        match read_within(&library, file, true) {
            Some(read) => refused.extend(read.refused),
            None => panic!("{file} did not end in {} s", LIMIT.as_secs()),
        }
    }
    let known: Vec<Refused> = KNOWN_WHEN_TOLD
        .iter()
        .map(|(file, declaration, why)| Refused {
            file: (*file).to_string(),
            declaration: (*declaration).to_string(),
            why: (*why).to_string(),
        })
        .collect();
    assert_eq!(refused, known);
}
