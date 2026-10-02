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

use lus_core::ids::{GlobalId, TypeConId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::SOME_VALUE;
use lus_diag::span::Loc;
use lus_elab::items::ItemRef;
use lus_elab::{DiskFiles, Elaboration, Session, collect, load};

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

/// The reason of a refusal for an entry of the table of actions.
const ACTIONS: &str = "the table of actions is wrong for this definition";

/// The reason of a refusal for a class that a type does not have.
const CLASS: &str = "a class written on a type does not fit the type";

/// The reason of a refusal for a call that is no term in a type.
const NO_TERM: &str = "a call that is no term stands where no code is";

/// The refusals that are known: the file, the declaration and the reason.
///
/// A list for an array. An `Array(T, n)` in an erased position is a list of
/// contents of length `n` (`lang.md` 2.10), and the content of each access
/// below is a list whose length nothing decides equal to `n`: a binder
/// `cells: List(Content(T))`, the `content_bytes` of a content, or, in
/// `Vec`, an `append` whose length is `nat(cap)` only by two fields
/// declared after it. The checker compares no length there. Every
/// declaration but `malloc` and `Rest` is of this kind.
///
/// `malloc` is a constructor applied to the names of its operations. It has
/// no binder, its type is not used once, and its body calls nothing, so it
/// is no action (rule 6 of `lang.md` 1.3), and its `State` is `Heap` by
/// conversion (4.7). The table of actions lists it.
///
/// `Rest` names the cell of `buf`, a field whose type mentions `cap`. The
/// type of that cell is a some-type, with its value in `self` (`lang.md`
/// 2.3, 2.10). The term names the value `buf`, which makes the tuple a
/// record.
///
/// `copy` of `ghost.lus` calls `algebra.core(value)` in its result type,
/// through a field of a binder of a type of class `0`. Which of the two is
/// wrong there is not settled.
///
/// `TurnOf` of `atomic.lus` is a `match` on a call where a sort is asked.
/// The scrutinee is bound in front of the `match`, and under that binding
/// the branches are not read against the sort (rule 2 of `lang.md` 1.3).
const KNOWN: &[(&str, &str, &str)] = &[
    ("std/atomic.lus", "TurnOf", CLASS),
    ("std/bytes.lus", "as_bytes", MISMATCH),
    ("std/bytes.lus", "as_value", MISMATCH),
    ("std/bytes.lus", "copy_bytes", MISMATCH),
    ("std/bytes.lus", "freeze_bytes", MISMATCH),
    ("std/ghost.lus", "copy", NO_TERM),
    ("std/memory.lus", "read_at", MISMATCH),
    ("std/memory.lus", "move_out_at", MISMATCH),
    ("std/memory.lus", "write_at", MISMATCH),
    ("std/memory.lus", "set_at", MISMATCH),
    ("std/memory.lus", "resize_array", MISMATCH),
    ("std/memory.lus", "move_array", MISMATCH),
    ("std/memory.lus", "Allocator", MISMATCH),
    ("std/memory.lus", "malloc", ACTIONS),
    ("std/memory.lus", "forget_at", MISMATCH),
    ("std/memory.lus", "cut", MISMATCH),
    ("std/memory.lus", "mend", MISMATCH),
    ("std/memory.lus", "apart_ranges", MISMATCH),
    ("std/vec.lus", "Vec", MISMATCH),
    ("std/vec.lus", "Rest", MISMATCH),
    ("examples/halves.lus", "Half", MISMATCH),
    ("examples/halves.lus", "Summed", MISMATCH),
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

/// Elaborates one file over the library, runs the passes over its core,
/// and asks the kernel about every declaration of the file that had no
/// error.
fn read(library: &Path, file: &str) -> Read {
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
    let answer = lus_kernel::check_named(
        cx.store(),
        cx.signature(),
        run.check_info(),
        &asked,
        &some_value,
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
fn read_within(library: &Path, file: &str) -> Option<Read> {
    let (send, receive) = mpsc::channel();
    let library = library.to_path_buf();
    let name = file.to_string();
    let spawned = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            let _ = send.send(read(&library, &name));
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
        match read_within(&library, file) {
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
