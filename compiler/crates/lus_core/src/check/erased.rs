//! Which definitions only work erased (`lang.md` 1.2 and 1.3).
//!
//! A lemma carries no mark and is never meant to run: the usage pass finds
//! only errors of an erased kind in it, and the definition is erased instead
//! of refused. A function written to run — one whose signature marks a
//! parameter `1` or `*` — keeps every error, and so does one that may not end
//! (`lang.md` 2.8), so that the error stands where the mistake is.
//!
//! An `extern` exists at runtime and is never erased. An `axiom` produces no
//! code at all: it may stand in runtime code only when every runtime binder of
//! its type and its result have no size, and is erased when one of them has
//! one (`lang.md` 1.2).
//!
//! A definition that is erased makes every runtime mention of it an error in
//! turn, so the globals of one cycle are counted again until nothing changes.
//! A definition only goes from not erased to erased, which is why this ends.

use super::ends::global_may_not_end;
use super::usage::{UsageError, check_body};
use super::{CheckCode, CheckError, CheckInfo};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, OpenBinder, close_body, eval_at, force_at, open_telescope};
use crate::ids::{GlobalId, Lvl, Mark, Origin, TermId};
use crate::level::LevelGraph;
use crate::signature::GlobalKind;
use crate::term::Binder;
use crate::value::{Elim, Env, Head, Value};

/// Whether a type has no size (`lang.md` 3.3), asked of a value that stands
/// under that many variables, with the types that a hypothesis in scope says
/// have no size. The driver answers it, and the pass never looks inside a
/// type for it.
pub type NoSize<'a> =
    dyn Fn(&mut Cx, &mut LevelGraph, Lvl, &Value, &[Value]) -> Result<bool, CoreError> + 'a;

/// What the chain of LUS4002 says about one link (`lang.md` section 10).
const WHY: &str = "what makes it erased";
/// What it says about an `axiom` that handles a value with a size.
const PARAMETER: &str = "the parameter that has a size";
/// The same for its result.
const RESULT: &str = "the result that has a size";
/// What it says about a definition that gives a type (rule 3 of `lang.md` 1.3).
const A_TYPE: &str = "a definition of a type";

/// Why one global is erased: where the first thing that says so stands, what
/// that thing is, and the global it names when it names one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Cause {
    /// Where it stands.
    at: Origin,
    /// What the message calls it.
    what: &'static str,
    /// The next link of the chain: the erased name this cause mentions.
    names: Option<GlobalId>,
}

/// One global of the group, as the rules read it.
struct Member {
    /// Which global it is.
    id: GlobalId,
    /// Its body, when the rules count the uses in it.
    body: Option<TermId>,
    /// Whether its signature marks a parameter `1` or `*`, which says it was
    /// written to run (`lang.md` 1.2).
    written_to_run: bool,
}

/// Counts the uses in every global of a group (a cycle of forward
/// declarations, or one definition) and decides for each whether it only
/// works erased. The answer is, in the order of the group, the errors to
/// report for each global: none for one that is not erased with no error, or
/// for one that turned out erased.
pub fn check_group(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    group: &[GlobalId],
    no_size: &NoSize<'_>,
) -> Result<Vec<(GlobalId, Vec<CheckError>)>, CoreError> {
    let mut causes: Vec<(GlobalId, Cause)> = Vec::new();
    let mut members: Vec<Member> = Vec::with_capacity(group.len());
    // Every member of a cycle starts as not erased, and only a count can turn
    // one erased (`lang.md` 1.2).
    for &id in group {
        set_erased(info, id, false);
    }
    for &id in group {
        let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
        let mut member = Member {
            id,
            body: None,
            written_to_run: false,
        };
        match decl.kind {
            // An `extern` exists at runtime (`lang.md` 1.2), and it has no
            // body to count.
            GlobalKind::Extern => {}
            GlobalKind::Axiom => {
                if let Some(cause) = axiom_size(cx, levels, decl.ty, no_size)? {
                    set_erased(info, id, true);
                    causes.push((id, cause));
                }
            }
            // Rule 3 of `lang.md` 1.3: a definition that gives a type is only
            // usable in type positions, so it is erased and no use in it is
            // counted. Its declared type is the whole reason, so a chain that
            // reaches it stops there.
            GlobalKind::Def if gives_a_sort(cx, decl.ty)? => {
                set_erased(info, id, true);
                causes.push((id, a_type(cx, decl.ty)));
            }
            GlobalKind::Def => {
                member.body = decl.body;
                member.written_to_run = written_to_run(cx, decl.ty)?;
            }
        }
        members.push(member);
    }
    // What the last count of each member refused.
    let mut refused: Vec<Vec<UsageError>> = vec![Vec::new(); members.len()];
    // A member that turns erased makes a mention of it in another member an
    // error, so the others are counted again. Every round but the last turns
    // at least one member erased, and a member never goes back, so the group
    // is counted at most once for each member, and once more.
    for _ in 0..=members.len() {
        let mut changed = false;
        for (at, member) in members.iter().enumerate() {
            let Some(body) = member.body.filter(|_| !erased_global(info, member.id)) else {
                continue;
            };
            let errors = check_body(cx, levels, info, body)?;
            // No error: it runs. Every error of an erased kind in a definition
            // that ends and that no mark says was written to run: it is erased
            // and they are dropped (`lang.md` 1.2).
            let erased = !errors.is_empty()
                && errors.iter().all(|found| found.kind.is_some())
                && !global_may_not_end(info, member.id)
                && !member.written_to_run;
            if erased {
                set_erased(info, member.id, true);
                if let Some(cause) = first_cause(&errors) {
                    causes.push((member.id, cause));
                }
                changed = true;
            }
            match refused.get_mut(at) {
                Some(slot) => *slot = errors,
                None => return Err(CoreError::BadId),
            }
        }
        if !changed {
            break;
        }
    }
    let mut reported = Vec::with_capacity(members.len());
    for (at, member) in members.iter().enumerate() {
        // The errors of a definition that turned out erased are dropped
        // (`lang.md` 1.2).
        if erased_global(info, member.id) {
            reported.push((member.id, Vec::new()));
            continue;
        }
        let found = refused.get(at).ok_or(CoreError::BadId)?.clone();
        let mut errors = Vec::with_capacity(found.len());
        for one in &found {
            errors.push(with_chain(cx, levels, info, &causes, one, no_size)?);
        }
        reported.push((member.id, errors));
    }
    Ok(reported)
}

// ---- the chain of LUS4002 ----------------------------------------------------

/// One error to report. A mention of an erased definition also names why that
/// definition is erased, down to the first cause that is not a definition
/// (`lang.md` section 10).
fn with_chain(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    causes: &[(GlobalId, Cause)],
    found: &UsageError,
    no_size: &NoSize<'_>,
) -> Result<CheckError, CoreError> {
    let mut error = found.error.clone();
    if error.code != CheckCode::ErasedDefinitionAtRuntime {
        return Ok(error);
    }
    let mut next = found.erased_definition();
    // A chain visits each global once, so a cycle of forward declarations that
    // mention one another ends it.
    let mut seen: Vec<GlobalId> = Vec::new();
    while let Some(id) = next.filter(|&id| erased_global(info, id) && !seen.contains(&id)) {
        seen.push(id);
        let Some(cause) = cause_of(cx, levels, info, causes, id, no_size)? else {
            break;
        };
        // A place the source did not write says nothing to a reader.
        if !cause.at.is_checker() {
            error = error.at(cause.at, cause.what);
        }
        next = cause.names;
    }
    Ok(error)
}

/// Why one erased global is erased.
///
/// The globals of this group answered it as they were decided. One of an
/// earlier group is answered again here, from its type or by counting its body
/// once more: a second count writes the same marks, and this runs only where
/// there is already an error to report.
fn cause_of(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    causes: &[(GlobalId, Cause)],
    id: GlobalId,
    no_size: &NoSize<'_>,
) -> Result<Option<Cause>, CoreError> {
    if let Some((_, cause)) = causes.iter().find(|(had, _)| *had == id) {
        return Ok(Some(*cause));
    }
    let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
    match decl.kind {
        GlobalKind::Extern => Ok(None),
        GlobalKind::Axiom => axiom_size(cx, levels, decl.ty, no_size),
        // Rule 3 of `lang.md` 1.3 counts no use in the body, here as well: a
        // count would write marks for a definition that never runs.
        GlobalKind::Def if gives_a_sort(cx, decl.ty)? => Ok(Some(a_type(cx, decl.ty))),
        GlobalKind::Def => {
            let Some(body) = decl.body else {
                return Ok(None);
            };
            Ok(first_cause(&check_body(cx, levels, info, body)?))
        }
    }
}

/// Why a definition that gives a type is erased: its declared type, which is
/// where it is written.
fn a_type(cx: &Cx, ty: TermId) -> Cause {
    Cause {
        at: cx.store().origin(ty).unwrap_or_default(),
        what: A_TYPE,
        names: None,
    }
}

/// The error of an erased kind that made the definition erased
/// (`lang.md` 1.2): the first one in the source.
///
/// The walk does not meet them in that order — the body of a binding is
/// counted before its value — so the places are compared and not the order
/// they came in. Origins are made in elaboration order, which is source order
/// inside one body.
fn first_cause(errors: &[UsageError]) -> Option<Cause> {
    let found = errors
        .iter()
        .filter(|found| found.kind.is_some())
        .min_by_key(|found| found.error.origin.0)?;
    Some(Cause {
        at: found.error.origin,
        what: WHY,
        names: found.erased_definition(),
    })
}

// ---- what a type says --------------------------------------------------------

/// One `Pi` of a type, opened under fresh variables.
enum Opened {
    /// A function type: its binders as they are written, their types, the term
    /// of its result and that result.
    Function {
        binders: Vec<Binder>,
        open: Vec<OpenBinder>,
        result: TermId,
        value: Value,
    },
    /// Anything else, forced.
    Done(Value),
}

/// Opens one `Pi` of a type. A curried type is a `Pi` whose result is another
/// one, so a walk of what a type takes and what it gives goes through this
/// until it is done.
fn open_pi(cx: &Cx, value: Value, level: u32, depth: u32) -> Result<Opened, CoreError> {
    let forced = force_at(cx, value, depth)?;
    let Value::Pi(closure) = forced else {
        return Ok(Opened::Done(forced));
    };
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let vars = fresh(level, binders.len());
    Ok(Opened::Function {
        open: open_telescope(cx, &closure, &vars, depth)?,
        value: close_body(cx, &closure, &vars, depth)?,
        result: closure.body,
        binders,
    })
}

/// The first runtime binder of the type of an `axiom`, or its result, whose
/// type has a size.
///
/// An `axiom` produces no code, so it may be called in runtime code only when
/// every one of those has no size, and is erased when one of them has one
/// (`lang.md` 1.2). An erased binder is no runtime binder: nothing of it is
/// there to hand over.
///
/// A binder whose type is `NoSize(X)`, or a function that gives one, is a
/// hypothesis: it says that `X` has no size (`lang.md` 3.3, the last rule).
/// The binders before the one being asked about are read for those, and the
/// result is asked under every one of them.
fn axiom_size(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    ty: TermId,
    no_size: &NoSize<'_>,
) -> Result<Option<Cause>, CoreError> {
    let mut result = ty;
    let mut value = eval_at(cx, &Env::empty(), ty, 0)?;
    let mut level = 0u32;
    let mut known: Vec<Value> = Vec::new();
    for depth in 0..MAX_DEPTH {
        let (binders, open, next) = match open_pi(cx, value, level, depth)? {
            Opened::Function {
                binders,
                open,
                result: term,
                value,
            } => {
                result = term;
                (binders, open, value)
            }
            Opened::Done(value) => {
                if no_size(cx, levels, Lvl(level), &value, &known)? {
                    return Ok(None);
                }
                return Ok(Some(Cause {
                    at: cx.store().origin(result).unwrap_or_default(),
                    what: RESULT,
                    names: None,
                }));
            }
        };
        let mut owed: Option<Cause> = None;
        for (place, (binder, open)) in binders.iter().zip(open.iter()).enumerate() {
            let under = Lvl(level.saturating_add(u32::try_from(place).unwrap_or(u32::MAX)));
            // Forced, so that a type written under another name is the type it
            // stands for and not a name the answer does not know. The type of
            // binder `place` stands under the binders before it.
            let forced = force_at(cx, open.ty.clone(), depth)?;
            if binder.mark != Mark::Erased
                && owed.is_none()
                && !no_size(cx, levels, under, &forced, &known)?
            {
                owed = Some(Cause {
                    at: cx.store().origin(binder.ty).unwrap_or_default(),
                    what: PARAMETER,
                    names: None,
                });
            }
            gather(cx, &forced, under, &mut known, depth)?;
        }
        if let Some(cause) = owed {
            return Ok(Some(cause));
        }
        level = level.saturating_add(u32::try_from(binders.len()).unwrap_or(u32::MAX));
        value = next;
    }
    // A type nested that deep is one no source wrote.
    Err(CoreError::TooDeep)
}

/// Reads one binder as a hypothesis. `NoSize(X)` says that `X` has no size,
/// and `function (..) -> NoSize(X)` says it of the `X` its result names, under
/// fresh variables for its own binders (`lang.md` 3.3).
fn gather(
    cx: &Cx,
    ty: &Value,
    level: Lvl,
    known: &mut Vec<Value>,
    depth: u32,
) -> Result<(), CoreError> {
    let mut value = ty.clone();
    let mut under = level.0;
    for step in 0..MAX_DEPTH {
        match open_pi(cx, value, under, depth.saturating_add(step))? {
            Opened::Function {
                binders,
                value: next,
                ..
            } => {
                under = under.saturating_add(u32::try_from(binders.len()).unwrap_or(u32::MAX));
                value = next;
            }
            Opened::Done(done) => {
                if let Some(subject) = subject_of(cx, &done) {
                    known.push(subject);
                }
                return Ok(());
            }
        }
    }
    Err(CoreError::TooDeep)
}

/// The type a `NoSize(X)` speaks of, or nothing when the value is not one.
fn subject_of(cx: &Cx, value: &Value) -> Option<Value> {
    let declared = cx.signature().builtins().no_size?;
    let Value::Rigid(Head::Global(id), spine) = value else {
        return None;
    };
    if *id != declared {
        return None;
    }
    match spine.as_slice() {
        [Elim::App(args)] => args.first().cloned(),
        _ => None,
    }
}

/// Whether the type of a definition ends in a `Sort`: the definition gives a
/// type, and rule 3 of `lang.md` 1.3 says it is only usable in type positions.
fn gives_a_sort(cx: &Cx, ty: TermId) -> Result<bool, CoreError> {
    let mut value = eval_at(cx, &Env::empty(), ty, 0)?;
    let mut level = 0u32;
    for depth in 0..MAX_DEPTH {
        match open_pi(cx, value, level, depth)? {
            Opened::Function {
                binders,
                value: next,
                ..
            } => {
                level = level.saturating_add(u32::try_from(binders.len()).unwrap_or(u32::MAX));
                value = next;
            }
            Opened::Done(value) => return Ok(matches!(value, Value::Sort(_))),
        }
    }
    Err(CoreError::TooDeep)
}

/// Whether the declared type of a definition marks a parameter `1` or `*`. A
/// mark counts uses at runtime, so such a definition was written to run and
/// every error in it is reported (`lang.md` 1.2).
///
/// Every `Pi` of the type counts, a curried one included: a function that
/// takes a type and then a `Heap` at `1` was written to run just as much as
/// one that takes both at once.
fn written_to_run(cx: &Cx, ty: TermId) -> Result<bool, CoreError> {
    let mut value = eval_at(cx, &Env::empty(), ty, 0)?;
    let mut level = 0u32;
    for depth in 0..MAX_DEPTH {
        let Opened::Function {
            binders,
            value: next,
            ..
        } = open_pi(cx, value, level, depth)?
        else {
            return Ok(false);
        };
        if binders.iter().any(|binder| binder.mark != Mark::Erased) {
            return Ok(true);
        }
        level = level.saturating_add(u32::try_from(binders.len()).unwrap_or(u32::MAX));
        value = next;
    }
    Err(CoreError::TooDeep)
}

/// Fresh variables for the binders of a telescope, to go under it.
fn fresh(from: u32, count: usize) -> Vec<Value> {
    (0..count)
        .map(|at| {
            let level = from.saturating_add(u32::try_from(at).unwrap_or(u32::MAX));
            Value::var(Lvl(level))
        })
        .collect()
}

// ---- the table ---------------------------------------------------------------

/// Whether the global only works erased, as the table has it. A global the
/// table does not reach yet is a no.
fn erased_global(info: &CheckInfo, id: GlobalId) -> bool {
    info.erased
        .get(id.index() as usize)
        .copied()
        .unwrap_or(false)
}

/// Writes one answer, growing the table to the id.
fn set_erased(info: &mut CheckInfo, id: GlobalId, erased: bool) {
    let at = id.index() as usize;
    if info.erased.len() <= at {
        info.erased.resize(at.saturating_add(1), false);
    }
    if let Some(cell) = info.erased.get_mut(at) {
        *cell = erased;
    }
}
