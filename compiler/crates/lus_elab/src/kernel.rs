//! The kernel's answer as the writer sees it (`docs/compiler.md` 3.5).
//!
//! The kernel answers with data: the term it stopped at, the global and the
//! reason. A refusal of a rule that the kernel alone checks is the writer's
//! error, under that rule's code and with the data of its row of `lang.md`
//! section 8. A refusal of what the checker wrote is LUS7001, and a limit of
//! the kernel LUS9002. Only the elaboration knows places and names, so the
//! text of each is made here.
//!
//! The kernel checks every definition that elaborated, also on a run with
//! errors. There a definition with an error is taken by its declared type
//! alone, and only the refusals of rules are reported: a refusal of what the
//! checker wrote may come from a definition read by its type alone, and the
//! run compiles nothing anyway.

use std::collections::BTreeSet;

use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_kernel::{Blame, Checked, Refusal, Why};
use lus_term::check::Datum;
use lus_term::ids::GlobalId;

use crate::items::ItemRef;
use crate::top::Elaboration;

/// What a refusal of what the checker wrote tells the reader to do: the
/// program is not wrong, the compiler is (`lang.md` section 8, LUS7001).
pub const KERNEL_NOTE: &str =
    "this is a bug in the compiler: the file that shows it is worth reporting";

/// What LUS9002 says of a definition the kernel could not finish.
pub const KERNEL_LIMIT: &str =
    "this definition is deeper than the kernel goes, or takes more steps than it counts";

/// Every global the run declared, in the order the elaborator checked them,
/// which is the order the kernel checks them in.
///
/// # Cost
///
/// Linear in the number of globals.
pub fn globals(run: &Elaboration<'_, '_>) -> Vec<GlobalId> {
    run.declared()
        .iter()
        .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
        .collect()
}

/// The `main` of each program of the run: each definition of that name
/// (`lang.md` 4.2).
///
/// # Cost
///
/// Linear in the number of definitions.
pub fn mains(run: &Elaboration<'_, '_>) -> Vec<GlobalId> {
    run.definitions()
        .iter()
        .filter(|defined| run.ctx().text_of(defined.name) == "main")
        .map(|defined| defined.global)
        .collect()
}

/// The item a global belongs to: its own, or the one of the definition its
/// type was written in, for a global with no item of its own such as a
/// `type` declared inside a definition.
///
/// # Cost
///
/// A lookup of the item of the global, and else one of the definition of
/// the origin of its type.
pub fn item_of(run: &Elaboration<'_, '_>, global: GlobalId) -> Option<ItemRef> {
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

/// The kernel on a whole run with no error: its yes, which the lowering
/// requires, or its refusals.
///
/// # Cost
///
/// One [`lus_kernel::check_program_vouched`] over every global of the run.
pub fn check(run: &Elaboration<'_, '_>) -> Result<Checked, Vec<Refusal>> {
    let ctx = run.ctx();
    let cx = ctx.cx();
    let some_value = |name| ctx.text_of(name) == lus_term::term::SOME_VALUE;
    unnoted(|| {
        lus_kernel::check_program_vouched(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals(run),
            &some_value,
            &mains(run),
        )
    })
}

/// The kernel on a run with errors: every global that elaborated is checked,
/// and each global of a definition in `refused` or that failed is taken by
/// its declared type alone. Only the refusals of rules are kept.
///
/// # Cost
///
/// A copy of the signature with each failed definition declared only, and
/// one [`lus_kernel::check_program`] over the globals left.
pub fn check_with_errors(run: &Elaboration<'_, '_>, refused: &BTreeSet<ItemRef>) -> Vec<Refusal> {
    let ctx = run.ctx();
    let cx = ctx.cx();
    let failed = |global: GlobalId| {
        item_of(run, global).is_some_and(|item| run.failed(item) || refused.contains(&item))
    };
    let mut signature = cx.signature().clone();
    let mut checked = Vec::new();
    for global in globals(run) {
        if !failed(global) {
            checked.push(global);
            continue;
        }
        // A declaration has no body to take; a failed one stays as it is.
        let _ = signature.declare_only(global);
    }
    let mains: Vec<GlobalId> = mains(run)
        .into_iter()
        .filter(|main| !failed(*main))
        .collect();
    let some_value = |name| ctx.text_of(name) == lus_term::term::SOME_VALUE;
    let answer = unnoted(|| {
        lus_kernel::check_program(
            cx.store(),
            &signature,
            run.check_info(),
            &checked,
            &some_value,
            &mains,
        )
    });
    match answer {
        Ok(()) => Vec::new(),
        // A failed definition is read as one that produces code: a use of it
        // where code runs is no second error (`lang.md` 2.2).
        Err(refusals) => refusals
            .into_iter()
            .filter(|refusal| matches!(refusal.why.blame(), Blame::Rule(_)))
            .filter(|refusal| !names_failed(refusal, &failed))
            .collect(),
    }
}

/// Runs `check` with no read noted: what the kernel reads is no read of a
/// statement the cache keeps.
pub fn unnoted<T>(check: impl FnOnce() -> T) -> T {
    let was = lus_term::read_set::pause();
    let answer = check();
    lus_term::read_set::resume(was);
    answer
}

/// Whether a refusal is a use of a definition that failed, as LUS4002 names
/// it.
fn names_failed(refusal: &Refusal, failed: &dyn Fn(GlobalId) -> bool) -> bool {
    refusal.why == Why::ErasedUse
        && refusal.error.as_ref().is_some_and(|error| {
            error
                .data
                .iter()
                .any(|(_, datum)| matches!(datum, Datum::Global(id) if failed(*id)))
        })
}

/// LUS7001 for a refusal of what the checker wrote: at the term the kernel
/// stopped at, with the definition, the reason in one sentence, and the note
/// that asks for the file. A refusal that names no place stands at the
/// definition. A limit the kernel reached is LUS9002 at the definition, with
/// no note.
///
/// # Cost
///
/// A lookup of the place of the definition and of the origin, and the name
/// of the global.
pub fn fault(
    run: &Elaboration<'_, '_>,
    global_name: &dyn Fn(GlobalId) -> String,
    refusal: &Refusal,
) -> Diagnostic {
    let definition = definition_loc(run, refusal.global);
    let at = if refusal.origin.is_checker() {
        definition
    } else {
        run.ctx().loc(refusal.origin)
    };
    // A limit of the kernel is a limit of the compiler, as the checker's
    // are: no rule was broken (`lang.md` section 8, LUS9002).
    if refusal.why == Why::Limit {
        return Diagnostic::new(codes::TERM_TOO_DEEP, definition, KERNEL_LIMIT)
            .with_data("definition", Data::str(global_name(refusal.global)));
    }
    let made = Diagnostic::new(
        codes::KERNEL_REFUSES_A_DEFINITION,
        at,
        refusal.why.to_string(),
    )
    .with_data("definition", Data::str(global_name(refusal.global)));
    let made = match refusal.why {
        Why::Coverage(ctor) => made.with_data("constructor", Data::str(ctor_name(run, ctor))),
        Why::Positivity { ctor, field } => made
            .with_data("constructor", Data::str(ctor_name(run, ctor)))
            .with_data("field", Data::str(field.to_string())),
        Why::Ending(entry) => made.with_data("entry", Data::str(global_name(entry))),
        Why::Reading(differs) => made.with_data("first difference", Data::str(differs.to_string())),
        _ => made,
    };
    made.with_note(definition, KERNEL_NOTE)
}

/// Where the definition a global belongs to writes its name.
///
/// # Cost
///
/// One [`item_of`] and a lookup of the item's name.
pub fn definition_loc(run: &Elaboration<'_, '_>, global: GlobalId) -> Loc {
    item_of(run, global)
        .and_then(|item| item_name_loc(run, item))
        .unwrap_or_else(|| run.ctx().definition_loc())
}

/// Where an item writes its name.
fn item_name_loc(run: &Elaboration<'_, '_>, item: ItemRef) -> Option<Loc> {
    let session = run.ctx().session();
    let file = session.module(item.module)?.file;
    let found = session.items(item.module).get(item.index as usize)?;
    Some(Loc::new(file, found.name.span))
}

/// The name of a constructor, as the source wrote it.
fn ctor_name(run: &Elaboration<'_, '_>, ctor: lus_term::ids::CtorId) -> String {
    run.ctx()
        .cx()
        .signature()
        .ctor(ctor)
        .map_or_else(|| "_".to_string(), |decl| run.ctx().text_of(decl.name))
}
