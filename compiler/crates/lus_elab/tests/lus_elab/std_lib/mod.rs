//! What the tests of the moves of the checker share (`lang.md` 2.10 and
//! 4.6): the library they run over, and a run from source through the
//! elaborator, the passes over the core and the kernel.
//!
//! The library is `std/` at the root of the repository, every file of it,
//! under the paths the checker knows its names by. A program of several
//! files puts more modules beside it, and a module beside replaces the file
//! of `std/` at its path.
//!
//! A program that passes leaves the dump of its core in a snapshot, and a
//! program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};

use std::collections::BTreeSet;

use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_term::ids::{GlobalId, TermId};
use lus_term::term::Term;
use lus_testkit::{repo_root, snapshot};

use crate::elab_lib;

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
    /// For each definition of `main.lus` with a scheme of levels, its name
    /// and how many levels a mention of it writes besides its mark
    /// (`lang.md` 1.4).
    pub own_levels: Vec<(String, usize)>,
    /// For each definition of `main.lus` with a scheme of levels, its name
    /// and how many inner levels it has, which a mention reads at its mark.
    pub inner_levels: Vec<(String, usize)>,
    /// For each definition of `main.lus`, its name and how many mentions
    /// its type and its body write of another global, former or constructor
    /// with a context at that one's own levels: outside its block a mention
    /// writes an instance (`lang.md` 1.4), so each count is zero.
    /// [`run`] asserts it of a program it accepts.
    pub at_own_levels: Vec<(String, usize)>,
    /// For each definition of `main.lus` with a row of a `match` reached on
    /// two paths, its name and, for each such row, how many copies of the
    /// body its leaves hold and how many names the row binds, `2x1`
    /// (`lang.md` 2.6).
    pub joins: Vec<(String, Vec<String>)>,
}

impl Out {
    /// How many levels a mention of the definition `name` writes besides
    /// its mark: none for one with no scheme.
    pub fn own_levels_of(&self, name: &str) -> usize {
        self.own_levels
            .iter()
            .find(|(found, _)| found == name)
            .map_or(0, |(_, count)| *count)
    }

    /// How many inner levels the definition `name` has: none for one with
    /// no scheme.
    pub fn inner_levels_of(&self, name: &str) -> usize {
        self.inner_levels
            .iter()
            .find(|(found, _)| found == name)
            .map_or(0, |(_, count)| *count)
    }

    /// How many mentions of other definitions `name` writes at their own
    /// levels.
    pub fn at_own_levels_of(&self, name: &str) -> usize {
        self.at_own_levels
            .iter()
            .find(|(found, _)| found == name)
            .map_or(0, |(_, count)| *count)
    }
}

/// Elaborates one file, runs the passes over its core, and then the kernel
/// when nothing was reported.
pub fn run(text: &str) -> Out {
    run_over(&[], text)
}

/// The same for a program of several files: `main.lus`, and modules beside
/// the library, each a path under `lib/`.
pub fn run_beside(files: &[(String, String)]) -> Out {
    let mut main = None;
    let mut beside = Vec::new();
    for (path, text) in files {
        match path.as_str() {
            "main.lus" => main = Some(text.as_str()),
            _ => beside.push((path.as_str(), text.as_str())),
        }
    }
    let Some(main) = main else {
        panic!("a program of several files with no main.lus");
    };
    run_over(&beside, main)
}

/// The modules of `dir/lib/`, which a program of `dir` puts beside the
/// library, each under `lib/`, and `main.lus` holding `text`: a program of
/// several files for [`run_beside`].
pub fn beside(dir: &Path, text: &str) -> Vec<(String, String)> {
    let mut files: Vec<(String, String)> = lus_testkit::programs::lus_files(&dir.join("lib"))
        .into_iter()
        .map(|(path, text)| (format!("lib/{path}"), text))
        .collect();
    files.push(("main.lus".to_string(), text.to_string()));
    files
}

/// Every file of `std/`, each as a path under `lib/` and its text.
pub fn library() -> Vec<(String, String)> {
    let dir = repo_root().join("std");
    let entries = fs::read_dir(&dir).unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
    let mut files = Vec::new();
    for entry in entries {
        let path = entry.map(|entry| entry.path()).unwrap_or_default();
        if path.extension().is_some_and(|ext| ext == "lus") {
            let name = path.file_name().unwrap_or_default().to_string_lossy();
            let text = fs::read_to_string(&path)
                .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
            files.push((format!("lib/{name}"), text));
        }
    }
    files
}

/// Elaborates `main.lus` over the library and the modules beside it, runs
/// the passes over its core, and then the kernel over the definitions of
/// `main.lus` when nothing was reported.
fn run_over(beside: &[(&str, &str)], main: &str) -> Out {
    let main = main.to_string();
    let mut library = library();
    library.extend(
        beside
            .iter()
            .map(|(path, text)| (path.to_string(), text.to_string())),
    );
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
        let main_module = session.module_by_name("main");
        let schemes: Vec<(String, usize, usize)> = run
            .declared()
            .iter()
            .filter(|declared| Some(declared.module) == main_module)
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .filter_map(|global| {
                let signature = run.ctx().cx().signature();
                let scheme = signature.level_context(global)?;
                let name = signature.global(global)?.name;
                let written = scheme.levels.len() - usize::from(scheme.mark.is_some());
                Some((run.ctx().text_of(name), written, scheme.inner.len()))
            })
            .collect();
        let own_levels = schemes
            .iter()
            .map(|(name, own, _)| (name.clone(), *own))
            .collect();
        let inner_levels = schemes
            .into_iter()
            .map(|(name, _, inner)| (name, inner))
            .collect();
        let at_own_levels: Vec<(String, usize)> = run
            .declared()
            .iter()
            .filter(|declared| Some(declared.module) == main_module)
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .filter_map(|global| {
                let (store, signature) = (run.ctx().cx().store(), run.ctx().cx().signature());
                let decl = signature.global(global)?;
                let mut todo: Vec<TermId> =
                    [Some(decl.ty), decl.body()].into_iter().flatten().collect();
                let mut seen = BTreeSet::new();
                let mut count = 0;
                while let Some(at) = todo.pop() {
                    if !seen.insert(at) {
                        continue;
                    }
                    let node = store.term(at)?;
                    // The scheme a mention stands under, and the global of
                    // the statement that made it.
                    let (scheme, owner, instance) = match node {
                        Term::Global(id, instance) => {
                            (signature.level_context(id), Some(id), instance)
                        }
                        Term::TypeCon(id, instance) => (
                            signature.former_context(id),
                            signature.former_global(id),
                            instance,
                        ),
                        Term::Ctor(id, instance) => {
                            let former = signature.ctor(id)?.type_con;
                            (
                                signature.former_context(former),
                                signature.former_global(former),
                                instance,
                            )
                        }
                        _ => (None, None, lus_term::term::Range::empty()),
                    };
                    // A mention inside its block stands at the block's
                    // levels and writes none (`lang.md` 1.4).
                    let block_of = |of: GlobalId| {
                        signature
                            .context_id(of)
                            .map(|context| signature.block_of(context))
                    };
                    let same_block = owner.is_some_and(|owner| {
                        block_of(owner).is_some() && block_of(owner) == block_of(global)
                    });
                    if owner != Some(global)
                        && !same_block
                        && instance.is_empty()
                        && scheme.is_some_and(|scheme| !scheme.levels.is_empty())
                    {
                        count += 1;
                    }
                    let parts = lus_term::children::children(store, signature, node).ok()?;
                    todo.extend(parts.into_iter().map(|child| child.term));
                }
                Some((run.ctx().text_of(decl.name), count))
            })
            .collect();
        let mut diagnostics = run.diagnostics().to_vec();
        diagnostics.extend(passes::run(&mut run));
        // The kernel checks the definitions of `main.lus`: the library is
        // checked by the tests of the kernel.
        let main = session.module_by_name("main");
        let kernel = match diagnostics.is_empty() {
            true => {
                let own: Vec<GlobalId> = run
                    .declared()
                    .iter()
                    .filter(|declared| Some(declared.module) == main)
                    .flat_map(|declared| {
                        (declared.globals.0..declared.globals.1).map(GlobalId::new)
                    })
                    .collect();
                let ctx = run.ctx();
                let cx = ctx.cx();
                let is_some_value = |name| ctx.text_of(name) == lus_term::term::SOME_VALUE;
                // Each definition named `main` is the `main` of its program
                // (`lang.md` 4.2).
                let mains: Vec<GlobalId> = run
                    .definitions()
                    .iter()
                    .filter(|defined| ctx.text_of(defined.name) == "main")
                    .map(|defined| defined.global)
                    .collect();
                match lus_kernel::check_program(
                    cx.store(),
                    cx.signature(),
                    run.check_info(),
                    &own,
                    &is_some_value,
                    &mains,
                ) {
                    Ok(()) => Vec::new(),
                    Err(refusals) => refusals
                        .iter()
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
        let joins: Vec<(String, Vec<String>)> = run
            .definitions()
            .iter()
            .filter_map(|defined| {
                let rows = run
                    .check_info()
                    .joins
                    .get(defined.global.index() as usize)?;
                if rows.is_empty() {
                    return None;
                }
                // Each copy is a term of the body the backend lowers, a `Let`
                // where the row binds a name or has a hypothesis.
                let store = run.ctx().cx().store();
                let signature = run.ctx().cx().signature();
                let mut terms = Vec::new();
                let mut todo: Vec<TermId> = signature
                    .global(defined.global)
                    .and_then(|decl| decl.body())
                    .into_iter()
                    .collect();
                while let Some(term) = todo.pop() {
                    if terms.contains(&term) {
                        continue;
                    }
                    terms.push(term);
                    if let Some(node) = store.term(term)
                        && let Ok(parts) = lus_term::children::children(store, signature, node)
                    {
                        todo.extend(parts.iter().map(|child| child.term));
                    }
                }
                let shown = rows
                    .iter()
                    .map(|join| {
                        let lost = join.copies.iter().any(|copy| {
                            let is_let = matches!(store.term(*copy), Some(Term::Let(_)));
                            !terms.contains(copy) || (join.params > 0 && !is_let)
                        });
                        let lost = if lost { " lost" } else { "" };
                        format!("{}x{}{lost}", join.copies.len(), join.params)
                    })
                    .collect();
                Some((run.ctx().text_of(defined.name), shown))
            })
            .collect();
        // A mention the checker wrote of another statement with no instance
        // is a fault of the compiler (`lang.md` 1.4).
        if diagnostics.is_empty() {
            assert!(
                at_own_levels.iter().all(|(_, count)| *count == 0),
                "mentions at the own levels of another statement: {at_own_levels:?}"
            );
        }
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
            own_levels,
            inner_levels,
            at_own_levels,
            joins,
        }
    })
}

/// Where the snapshots of one test file live: beside its programs.
pub fn snapshot_path(file: &str, name: &str) -> PathBuf {
    lus_testkit::programs::suite_dir("lus_elab", file).join(name)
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
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(file, &format!("{name}.txt")), &out.text);
    out
}

/// The same for a program of several files ([`run_beside`]).
pub fn refused_beside(file: &str, name: &str, code: &str, files: &[(String, String)]) -> Out {
    let out = run_beside(files);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(file, &format!("{name}.txt")), &out.text);
    out
}
