//! What the tests of the moves of the checker share (`lang.md` 2.10 and
//! 4.6): the library they run over, and a run from source through the
//! elaborator, the passes over the core and the kernel.
//!
//! The library is four files, under the paths the checker knows its names
//! by: `std.prelude` and `std.effects` are the ones of `std/` at the root of
//! the repository, and `std.machine` and `std.memory` are the two files
//! beside this one, where `u64` is a declared type and `nat` takes one
//! argument.
//!
//! A program that passes leaves the dump of its core in a snapshot, and a
//! program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

#![allow(dead_code)]

use std::path::PathBuf;

use lus_core::ids::GlobalId;
use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_testkit::{repo_root, snapshot};

#[path = "../elab_lib/mod.rs"]
mod elab_lib;

const PRELUDE: &str = include_str!("../../../../../std/prelude.lus");
const MACHINE: &str = include_str!("machine.lus");
const MEMORY: &str = include_str!("memory.lus");
const EFFECTS: &str = include_str!("../../../../../std/effects.lus");

/// The names of the library a test writes bare.
const NAMES: &str = "\
memory = std.memory;
(Ref, Part, Access, Alloc, Frozen, Heap, at_cell, at_offset) = std.memory;
(Host, Str, puts) = std.effects;
";

/// What one run left.
pub struct Out {
    /// The code of each error, the ones of the elaborator and then the ones
    /// of the passes over the core.
    pub codes: Vec<String>,
    /// The errors as a reader sees them, in the same order.
    pub text: String,
    /// The dump of the core of `main.lus`.
    pub dump: String,
    /// What the kernel refuses of a run with no error, each as it prints.
    pub kernel: Vec<String>,
}

/// Elaborates one file over the library, runs the passes over its core, and
/// then the kernel when nothing was reported.
pub fn run(text: &str) -> Out {
    run_beside(&[], text)
}

/// The same with more modules of the library beside the four: each is a
/// path under `lib/` and its text.
pub fn run_beside(beside: &[(&str, &str)], text: &str) -> Out {
    let mut library = vec![
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("lib/effects.lus", EFFECTS),
    ];
    library.extend(beside.iter().copied());
    run_over(&library, &format!("{NAMES}{text}"))
}

/// Elaborates `main.lus` over these files of a library, each a path under
/// `lib/` and its text, runs the passes over its core, and then the kernel
/// when nothing was reported.
pub fn run_over(library: &[(&str, &str)], main: &str) -> Out {
    let main = main.to_string();
    let library: Vec<(String, String)> = library
        .iter()
        .map(|(path, text)| (path.to_string(), text.to_string()))
        .collect();
    lus_testkit::with_big_stack(move || {
        let mut files: Vec<(&str, &str)> = library
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_str()))
            .collect();
        files.push(("main.lus", main.as_str()));
        let session = elab_lib::session(&files);
        let phase_one: Vec<String> = session
            .diagnostics()
            .iter()
            .map(|diag| render_text(diag, &session.sources))
            .collect();
        assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
        let mut run = top::elaborate(&session);
        let dump = match session.module_by_name("main") {
            Some(module) => dump::print_module(&mut run, module),
            None => String::new(),
        };
        let mut diagnostics = run.diagnostics().to_vec();
        diagnostics.extend(passes::run(&mut run));
        // `at_cell` and `at_offset` are erased functions that give an
        // address (`lang.md` 2.10). The pass that looks for a value with a
        // size in an erased function reports both, and nothing else of the
        // library is reported.
        diagnostics.retain(|diag| {
            let text = render_text(diag, &session.sources);
            !(diag.code.to_string() == "LUS6001" && text.contains("lib/memory.lus"))
        });
        // The kernel checks every global of the run, and what it says of
        // the ones of `main.lus` is what a test reads: the library is
        // checked by the tests of the kernel.
        let main = session.module_by_name("main");
        let kernel = match diagnostics.is_empty() {
            true => {
                let globals: Vec<GlobalId> = run
                    .declared()
                    .iter()
                    .flat_map(|declared| {
                        (declared.globals.0..declared.globals.1).map(GlobalId::new)
                    })
                    .collect();
                let own: Vec<GlobalId> = run
                    .declared()
                    .iter()
                    .filter(|declared| Some(declared.module) == main)
                    .flat_map(|declared| {
                        (declared.globals.0..declared.globals.1).map(GlobalId::new)
                    })
                    .collect();
                let cx = run.ctx().cx();
                let ctx = run.ctx();
                let is_some_value = |name| ctx.text_of(name) == lus_core::term::SOME_VALUE;
                match lus_kernel::check_named(
                    cx.store(),
                    cx.signature(),
                    run.check_info(),
                    &globals,
                    &is_some_value,
                ) {
                    Ok(()) => Vec::new(),
                    Err(refusals) => refusals
                        .iter()
                        .filter(|refusal| own.contains(&refusal.global))
                        .map(|refusal| {
                            let at = run.ctx().loc(refusal.origin);
                            let source = session.sources.text(at.file);
                            let text = source
                                .get(at.span.start as usize..at.span.end as usize)
                                .unwrap_or("");
                            format!("{:?} at `{text}`", refusal.why)
                        })
                        .collect(),
                }
            }
            false => Vec::new(),
        };
        Out {
            codes: diagnostics
                .iter()
                .map(|diag| diag.code.to_string())
                .collect(),
            text: diagnostics
                .iter()
                .map(|diag| render_text(diag, &session.sources))
                .collect::<Vec<String>>()
                .join("\n"),
            dump,
            kernel,
        }
    })
}

/// Where the snapshots of one test file live.
pub fn snapshot_path(file: &str, name: &str) -> PathBuf {
    repo_root()
        .join("compiler/crates/lus_elab/tests/snapshots")
        .join(file)
        .join(name)
}

/// A program that elaborates, that every pass accepts and that the kernel
/// accepts. Its core is the snapshot `name.core`.
pub fn accepted(file: &str, name: &str, text: &str) -> Out {
    accepted_but(file, name, text, &[])
}

/// A program that elaborates and that every pass accepts, where the kernel
/// refuses exactly `refusals`, each written as the reason and the source it
/// stops at. Its core is the snapshot `name.core`.
pub fn accepted_but(file: &str, name: &str, text: &str, refusals: &[&str]) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let wanted: Vec<String> = refusals.iter().map(|one| one.to_string()).collect();
    assert_eq!(out.kernel, wanted, "what the kernel says of\n{}", out.dump);
    snapshot(&snapshot_path(file, &format!("{name}.core")), &out.dump);
    out
}

/// A program with one error, of that code. What the error prints is the
/// snapshot `name.txt`.
pub fn refused(file: &str, name: &str, code: &str, text: &str) -> Out {
    refused_beside(file, name, code, &[], text)
}

/// The same with more modules of the library beside the four.
pub fn refused_beside(
    file: &str,
    name: &str,
    code: &str,
    beside: &[(&str, &str)],
    text: &str,
) -> Out {
    let out = run_beside(beside, text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(file, &format!("{name}.txt")), &out.text);
    out
}
