//! The real `std/prelude.lus` cut into
//! eight steps, each one elaborated on its own.
//!
//! A step file is a prefix of the prelude: the part the step adds, with every
//! step before it, so it stands alone as the module `prelude`. It is read from
//! disk and given to the run under the name `prelude.lus`, which is the name
//! every silent import reaches it by and the only name that makes a module
//! import nothing. Each step keeps the snapshot of its `lus dump core` next to
//! it, as `STEP.core`.
//!
//! The last step is the whole prelude, so the file `step8_list.lus` and
//! `std/prelude.lus` hold the same bytes.

use std::path::PathBuf;

use lus_core::ids::{Lvl, TelescopeId, TermId, TypeConId};
use lus_core::zonk::{has_unsolved_meta, zonk};
use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{Files, ReadError};
use lus_elab::top::Elaboration;
use lus_elab::{collect, dump, load, top};
use lus_testkit::memory_files::{self, MemoryFiles};
use lus_testkit::{repo_root, snapshot, with_big_stack};

/// The eight steps of the prelude, in order, with what each one adds.
const LADDER: &[(&str, &str)] = &[
    ("step1_unit", "Unit, Empty, Not"),
    ("step2_equality", "Eq, sym, trans, cong, cast"),
    (
        "step3_option",
        "Option, Result, Dec, Copy, Many, to_many, NoSize",
    ),
    ("step4_nat", "Nat, add, sub, half"),
    ("step5_le", "Le, Lt and the lemmas up to sub_succ"),
    ("step6_acc", "Acc, acc_below, wf_nat"),
    ("step7_lex", "Lex, lex_acc, wf_lex"),
    ("step8_list", "List and its lemmas"),
];

/// The steps skipped until the elaborator checks the prelude written in the
/// grammar of `lang.md` 2.1, each with what it waits for.
const LATER: &[&str] = &[
    "step1_unit",     // E2
    "step2_equality", // E2
    "step3_option",   // E2
    "step4_nat",      // E2
    "step5_le",       // E2
    "step6_acc",      // E2
    "step7_lex",      // E2
    "step8_list",     // E2
];

/// The steps of [`LADDER`] that are not [`LATER`].
fn steps() -> impl Iterator<Item = &'static (&'static str, &'static str)> {
    LADDER.iter().filter(|(step, _)| !LATER.contains(step))
}

#[test]
fn every_later_entry_names_a_step() {
    for entry in LATER {
        assert!(
            LADDER.iter().any(|(step, _)| step == entry),
            "{entry} is in LATER and is no step"
        );
    }
}

#[test]
fn every_step_of_the_ladder_elaborates_with_no_error() {
    with_big_stack(|| {
        for (step, adds) in steps() {
            let found = run(&text_of(step)).diagnostics;
            assert!(
                found.is_empty(),
                "{step} ({adds}) reported {:#?}",
                shown(&found)
            );
        }
    });
}

#[test]
fn every_step_of_the_ladder_prints_the_core_beside_it() {
    with_big_stack(|| {
        for (step, _) in steps() {
            let made = run(&text_of(step)).dump;
            snapshot(&ladder().join(format!("{step}.core")), &made);
        }
    });
}

#[test]
fn every_step_is_a_prefix_of_the_prelude_it_was_cut_from() {
    let prelude = read(&repo_root().join("std/prelude.lus"));
    let mut before = 0;
    for (step, _) in steps() {
        let text = text_of(step);
        assert!(
            prelude.starts_with(&text),
            "{step}.lus is no longer the start of std/prelude.lus: copy it again"
        );
        // The steps go up, so each one holds the step before it.
        assert!(text.len() > before, "{step}.lus adds nothing");
        before = text.len();
    }
    let last = LADDER.last().map(|(step, _)| *step).unwrap_or_default();
    if !LATER.contains(&last) {
        assert_eq!(text_of(last), prelude, "the last step is the whole prelude");
    }
}

#[test]
#[ignore = "LATER: E2"]
fn the_same_step_gives_the_same_bytes_twice() {
    with_big_stack(|| {
        let text = text_of("step7_lex");
        assert_eq!(run(&text).dump, run(&text).dump);
    });
}

/// A type whose field types call functions with an implicit argument. Each
/// call leaves a solved metavariable for the `T` of `length` and of `append`,
/// which the end of the definition has to write out.
const IMPLICIT_IN_A_FIELD: &str = "
pub Sized = type Sized(T: Type, n: Nat) {
    pub sized(* items: List(T), same: Eq(Nat, length(items), length(items))): Sized(T, length(items));
    pub joined(* left: List(T), * right: List(T)): Sized(T, length(append(left, right)));
};
";

#[test]
#[ignore = "LATER: E2"]
fn what_a_type_stores_holds_no_metavariable_when_its_definition_ends() {
    with_big_stack(|| {
        let mut text = text_of("step8_list");
        text.push_str(IMPLICIT_IN_A_FIELD);
        let made = run(&text);
        assert!(
            made.diagnostics.is_empty(),
            "{:#?}",
            shown(&made.diagnostics)
        );
        assert!(
            made.types_are_clean,
            "a type former still holds a metavariable in what it stores"
        );
    });
}

/// What one step left: its errors and what `lus dump core` writes for it.
struct Made {
    /// The errors of phase 1 and phase 2, in the order a run reports them.
    diagnostics: Vec<Diagnostic>,
    /// The definitions of the module, as the dump writes them.
    dump: String,
    /// True when no telescope a type former stores holds a metavariable.
    types_are_clean: bool,
}

/// Elaborates one step as the module `prelude` and gives what came out.
fn run(text: &str) -> Made {
    let files = Memory {
        map: MemoryFiles::with(&[("std/prelude.lus", text)]),
    };
    let roots = vec![("std".to_string(), "std".to_string())];
    let inputs = vec!["std/prelude.lus".to_string()];
    let mut session = load(&files, &roots, &inputs);
    collect(&mut session);
    let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
    let mut elaboration = top::elaborate(&session);
    diagnostics.extend(elaboration.diagnostics().iter().cloned());
    // The dump shows the mark of every binding, which is inferred and not
    // written (`lang.md` 1.2), so the passes run before it is printed. What
    // they refuse belongs to the suites that read the errors.
    let _ = lus_elab::passes::run(&mut elaboration);
    let dump = match session.module_by_name("std.prelude") {
        Some(module) => dump::print_module(&mut elaboration, module),
        None => String::new(),
    };
    assert!(
        elaboration.not_checked().is_empty(),
        "a step left a definition unchecked: {:?}",
        elaboration
            .not_checked()
            .iter()
            .map(|entry| (entry.name.clone(), entry.because.clone()))
            .collect::<Vec<(String, String)>>()
    );
    let types_are_clean = types_are_clean(&mut elaboration);
    Made {
        diagnostics,
        dump,
        types_are_clean,
    }
}

/// True when no telescope of a type former or of a constructor holds a
/// metavariable, solved or not.
///
/// A solved one comes back as its solution, so zonking a clean term gives the
/// same id; an open one is what `has_unsolved_meta` finds.
fn types_are_clean(run: &mut Elaboration) -> bool {
    let count = run.ctx().cx().signature().type_con_count();
    let mut telescopes: Vec<TelescopeId> = Vec::new();
    for index in 0..count {
        let id = TypeConId::new(index);
        let Some(decl) = run.ctx().cx().signature().type_con(id) else {
            return false;
        };
        telescopes.push(decl.params);
        telescopes.push(decl.indices);
        for ctor in decl.ctors.clone() {
            let Some(ctor) = run.ctx().cx().signature().ctor(ctor) else {
                return false;
            };
            telescopes.push(ctor.fields);
        }
    }
    let mut types: Vec<TermId> = Vec::new();
    for telescope in telescopes {
        let Some(binders) = run.ctx().cx().store().telescope(telescope) else {
            return false;
        };
        types.extend(binders.iter().map(|binder| binder.ty));
    }
    types.into_iter().all(|ty| {
        if has_unsolved_meta(run.ctx().cx(), ty).is_some() {
            return false;
        }
        // The binders of a telescope stand under the ones before them, so the
        // depth is not zero; `zonk` only replaces solutions, and a solution is
        // closed over the binders of its meta, so any depth that is at least
        // the real one answers the same question here.
        zonk(run.ctx_mut().cx_mut(), Lvl(0), ty) == Ok(ty)
    })
}

/// The errors as `code message`, which is what a failing test shows.
fn shown(diagnostics: &[Diagnostic]) -> Vec<String> {
    diagnostics
        .iter()
        .map(|diag| format!("{} {}", diag.code, diag.message))
        .collect()
}

/// Where the files of the ladder live.
fn ladder() -> PathBuf {
    repo_root().join("compiler/tests/elab/ladder")
}

/// The text of one step of the ladder.
fn text_of(step: &str) -> String {
    read(&ladder().join(format!("{step}.lus")))
}

/// The text of a file, or a panic that names it.
fn read(path: &std::path::Path) -> String {
    std::fs::read_to_string(path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()))
}

/// The one file of a step, in memory, so that it is the module `prelude`
/// whatever it is called on the disk.
struct Memory {
    map: MemoryFiles,
}

impl Files for Memory {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match self.map.get(path) {
            Some(text) => Ok(text.to_string()),
            None => Err(ReadError::NotFound),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        self.map.get(path)?;
        Some(memory_files::plain(path))
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let dir = memory_files::plain(dir);
        let prefix = if dir.is_empty() {
            String::new()
        } else {
            format!("{dir}/")
        };
        let mut below_it = false;
        let mut found = Vec::new();
        for path in self.map.paths() {
            let Some(rest) = path.strip_prefix(prefix.as_str()) else {
                continue;
            };
            below_it = true;
            if rest.ends_with(".lus") {
                found.push(rest.to_string());
            }
        }
        if !below_it {
            return None;
        }
        found.sort();
        Some(found)
    }
}
