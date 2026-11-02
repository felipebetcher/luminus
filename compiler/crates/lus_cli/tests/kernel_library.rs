//! The kernel over the library, `std/` and `examples/` at the root of the
//! repository: every declaration that the elaborator and the passes over
//! the core accepted, file by file, whatever the other declarations of the
//! file did.
//!
//! A refusal is a bug in the compiler (`lang.md` section 8, LUS7001): in the
//! kernel, or in what made the term. Any refusal fails the test, and so does
//! a file that does not end within the time it is given.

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

mod support;

/// How long one file may take. A file that does not end is left behind and
/// fails its test.
const LIMIT: Duration = Duration::from_secs(120);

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
    // Each definition named `main` is the `main` of its program
    // (`lang.md` 4.2).
    let mains: Vec<GlobalId> = run
        .definitions()
        .iter()
        .filter(|defined| ctx.text_of(defined.name) == "main")
        .map(|defined| defined.global)
        .collect();
    let answer = lus_kernel::check_program(
        cx.store(),
        cx.signature(),
        run.check_info(),
        &asked,
        &some_value,
        &mains,
    );
    // Several kernels at once give the answer of one: each says yes on its
    // share, or the program is checked again on one thread.
    let named = cx.signature().builtins().some_value;
    let dealt = lus_kernel::check_program_dealt(
        cx.store(),
        cx.signature(),
        run.check_info(),
        &asked,
        &|name| Some(name) == named,
        &mains,
        lus_kernel::Threads {
            count: 3,
            stack: 1 << 30,
        },
    );
    assert_eq!(dealt, answer, "{file}: several kernels answer otherwise");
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

/// The files of the library, `std/` then `examples/`.
fn library_files() -> Vec<String> {
    let library = lus_testkit::repo_root();
    let mut files = files_of(&library, "std");
    files.extend(files_of(&library, "examples"));
    files
}

/// The library holds files: the test of each file asks the kernel about it.
fn the_kernel_refuses_nothing_of_the_library() {
    assert!(!library_files().is_empty(), "the library holds no file");
}

/// The kernel refuses nothing of one file, and the file ends within
/// [`LIMIT`].
fn refuses_nothing_of_the_file(file: String) {
    let library = lus_testkit::repo_root();
    let Some(read) = read_within(&library, &file) else {
        panic!("{file} did not end in {} s", LIMIT.as_secs());
    };
    eprintln!(
        "{file}: {} declared, {} accepted, {} asked, {} refused by the kernel",
        read.declared,
        read.accepted,
        read.asked,
        read.refused.len()
    );
    assert!(
        read.refused.is_empty(),
        "the kernel refuses {:?}",
        read.refused
    );
}

/// One test for each file of the library, named
/// `the_kernel_refuses_nothing_of_the_library::<file>`, beside the check
/// that the library holds files.
fn main() {
    let mut trials = vec![support::plain(
        "the_kernel_refuses_nothing_of_the_library",
        the_kernel_refuses_nothing_of_the_library,
    )];
    let files = library_files()
        .into_iter()
        .map(|file| (file.clone(), file))
        .collect();
    trials.extend(support::each(
        "the_kernel_refuses_nothing_of_the_library",
        files,
        refuses_nothing_of_the_file,
    ));
    support::run(trials)
}
