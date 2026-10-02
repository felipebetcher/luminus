//! The kind of each definition: erased, tracked, or one that runs
//! (`lang.md` 1.2 and 1.3).
//!
//! A definition has its kind by its type (`lang.md` 1.2). A result of class
//! `0`, or a type, with no binder declared used once, is erased with no
//! count: every binder of it is ghost. A result of class `1`, `tracked` or
//! `*`, a binder declared used once, and a function type with a `mut`
//! parameter, run, and every error in the body is reported where it stands.
//! A `0 function` is erased whatever its result, and a `tracked function` is
//! tracked: it emits no code, and its body is counted as the body of one
//! (`check::usage`). A result whose class is not known, a bare `T` with `T:
//! Type`, is tried in runtime mode: when every error found is of an erased
//! kind, the definition is erased and the errors are dropped. A definition
//! that may not end runs whatever its type (`lang.md` 2.8), and keeps every
//! error; a tracked function ends, so there it is an error of the count.
//!
//! A binder is declared used once when it is declared `1` or `tracked`. A
//! binder of a type of class `1` or `tracked` in a `0 function` writes its
//! `0`, which is LUS2018. A binder is declared used once by a class that is known: one
//! whose type is a variable, whatever its sort, is not.
//!
//! A declaration exists at runtime unless its type is of class `0`. A
//! declaration of a `0 function` produces no code: it may stand in runtime
//! code only when every runtime binder of its type and its result have no
//! size, and is erased when one of them has one (`lang.md` 2.2). That is no
//! error, unless its result is of class `1` or `*`, which says it was written
//! to run: then it is LUS6001 at the declaration, with the parameter or the
//! result and why its type has a size, and it is not erased but read as if it
//! produced no code, so that its callers report only their own errors. Where
//! the library declares `Ref`, an address is a value and an erased function
//! may take one and give one, as `at_cell` does (`lang.md` 2.10): there such
//! a declaration is erased, and LUS6001 is not raised.
//!
//! A definition that is erased makes every runtime mention of it an error in
//! turn, so the globals of one cycle are counted again until nothing changes.
//! A definition only goes from not erased to erased, which is why this ends.

use super::action::call_in_erased;
use super::ends::global_may_not_end;
use super::nosize::{SizeReason, is_hypothesis};
use super::typing::Locals;
use super::usage::{UsageError, check_body, check_global};
use super::{CheckCode, CheckError, CheckInfo, Datum, Kind};
use crate::class::{self, Class4, class_of, known_class_of};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, OpenBinder, close_body, eval_at, force_at, open_telescope};
use crate::ids::{Class, GlobalId, Lvl, Mark, Name, Origin, TermId};
use crate::level::LevelGraph;
use crate::signature::GlobalKind;
use crate::term::{Binder, PiClass, Written};
use crate::value::{Env, Value};

/// Whether a type has no size (`lang.md` 3.3), asked of a value that stands
/// under that many variables, with the type of each hypothesis in scope. The
/// answer is `None` when it has none, and why it has one otherwise. The
/// driver answers it, and the pass never looks inside a type for it.
pub type NoSize<'a> = dyn Fn(&mut Cx, &mut LevelGraph, Lvl, &Value, &[Value]) -> Result<Option<SizeReason>, CoreError>
    + 'a;

/// What the chain of LUS4002 says about one link (`lang.md` section 8).
const WHY: &str = "what makes it erased";
/// What it says about a `0 function` that handles a value with a size.
const PARAMETER: &str = "the parameter that has a size";
/// The same for its result.
const RESULT: &str = "the result that has a size";
/// What it says about a definition that gives a type (rule 3 of `lang.md` 1.3).
const A_TYPE: &str = "a definition of a type";
/// What it says about a definition whose result is of class `0`.
const A_ZERO_RESULT: &str = "a result of class `0`";
/// What it says about a definition written `0 function`.
const A_ZERO_FUNCTION: &str = "a `0 function`";
/// What it says about a declared value of class `0`.
const A_GHOST_CONSTANT: &str = "a ghost constant";

/// What LUS2018 says of a binder of a `0 function` that is used once
/// (`lang.md` 1.2).
const WRITE_ZERO: &str = "a `0 function` counts nothing, so it takes nothing that is used once: \
     write `0` on the binder, which then only mentions the value";

/// What LUS2018 says of a `0 function` that its result erases already
/// (`lang.md` 1.2).
const SAYS_NOTHING: &str = "the `0` says nothing: the result erases the function already, so \
     write `function`";

/// What LUS4021 says of a call that is no term in an erased function (rule
/// 6 of `lang.md` 1.3).
const IN_AN_ERASED_FUNCTION: &str = "an erased function runs nothing, so no call that is no \
     term stands in it";

/// What LUS6001 says of a `0 function` written to run (`lang.md` 2.2).
const HANDLES_A_SIZE: &str = "a `0 function` produces no code, so no value that occupies \
     memory crosses it: declare a `function` if something runs, or write `0` on the \
     binder if only the checker reads it";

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
    /// Whether the class of its result is not known, so that a count that
    /// finds only errors of an erased kind makes it erased (`lang.md` 1.2).
    tried: bool,
    /// What it reports whether or not it turns out erased: LUS6001 on a
    /// `0 function` written to run.
    own: Vec<CheckError>,
}

/// What the type of a definition says of it (`lang.md` 1.2).
enum ByType {
    /// It is erased, and this is why.
    Erased(Cause),
    /// It is tracked.
    Tracked,
    /// It runs.
    Runs,
    /// The class of its result is not known: its body is tried in runtime
    /// mode.
    Tried,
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
    // Every member of a cycle starts as not erased, and only its type or a
    // count can turn one erased (`lang.md` 1.2).
    for &id in group {
        set_kind(info, id, Kind::Runs);
    }
    for &id in group {
        let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
        let mut member = Member {
            id,
            body: None,
            tried: false,
            own: Vec::new(),
        };
        let by_type = by_type(cx, decl.ty)?;
        // A binder of a `0 function` that is used once writes its `0`
        // (`lang.md` 1.2).
        // And `0 function` on a function that its result erases already says
        // nothing: with it gone no binder owes a `0`.
        if matches!(by_type, ByType::Erased(_)) {
            match says_nothing(cx, decl.ty)? {
                Some(error) => member.own.push(error),
                None => member.own.extend(unmarked(cx, decl.ty)?),
            }
        }
        match decl.kind {
            // A tracked function emits no code and counts its tokens, and
            // it ends, so it is tracked even where its body may not end:
            // the count reports that (`lang.md` 2.8). A declared one has no
            // body to count.
            _ if matches!(by_type, ByType::Tracked) => {
                set_kind(info, id, Kind::Tracked);
                member.body = decl.body;
            }
            // A declaration has no body to count. A `0 function` is checked
            // for the sizes it would hand over (`lang.md` 2.2).
            // A ghost constant has no bits: it is erased, and a runtime
            // mention of it is LUS4002 (`lang.md` 2.2).
            GlobalKind::Extern if let Some(cause) = ghost_constant(cx, decl.ty)? => {
                set_kind(info, id, Kind::Erased);
                causes.push((id, cause));
            }
            GlobalKind::Extern => {
                if let Some(sized) = declared_size(cx, levels, decl.ty, no_size)? {
                    // A result of class `1` or `*` says the declaration was
                    // meant to run, so handling a value with a size is an
                    // error at the declaration, and it is then read as if it
                    // produced no code: it is not erased, and a caller is
                    // checked against its declared type and reports only its
                    // own errors (`lang.md` 2.2).
                    //
                    // Where an address is a value, an erased function may
                    // take one and give one: `at_cell` names an address in
                    // a type, and is mentioned in erased positions only
                    // (`lang.md` 1.2 and 2.10). So the error stands only in
                    // a library that declares no `Ref`.
                    let addresses = cx.signature().builtins().ref_type.is_some();
                    let runs = result_runs(cx, decl.ty)?;
                    if runs && !addresses {
                        member.own.push(handles_a_size(sized));
                    } else if runs {
                        set_kind(info, id, Kind::Erased);
                        causes.push((id, cause_at(cx, decl.ty, decl.ty, A_ZERO_FUNCTION)));
                    } else {
                        set_kind(info, id, Kind::Erased);
                        causes.push((id, sized.cause));
                    }
                }
            }
            // What may not end runs whatever its type, and keeps every error
            // (`lang.md` 2.8).
            GlobalKind::Def if global_may_not_end(info, id) => member.body = decl.body,
            // A definition written `0 T` is a ghost constant: erased whatever
            // the class of `T`, as a declared one of class `0` is, and a
            // runtime mention of it is LUS4002 (`lang.md` 1.2).
            GlobalKind::Def if cx.signature().is_ghost(id) => {
                set_kind(info, id, Kind::Erased);
                causes.push((id, cause_at(cx, decl.ty, decl.ty, A_GHOST_CONSTANT)));
            }
            GlobalKind::Def => match by_type {
                // Erased by its type, so no use in it is counted. Its type is
                // the whole reason, so a chain that reaches it stops there.
                ByType::Erased(cause) => {
                    set_kind(info, id, Kind::Erased);
                    causes.push((id, cause));
                }
                ByType::Runs | ByType::Tracked => member.body = decl.body,
                ByType::Tried => {
                    member.body = decl.body;
                    member.tried = true;
                }
            },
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
            if member.body.is_none() || erased_global(info, member.id) {
                continue;
            }
            let errors = check_global(cx, levels, info, member.id)?;
            // No error: it runs. Only errors of an erased kind, in a
            // definition whose result is of a class not known: it is erased
            // and they are dropped (`lang.md` 1.2).
            let erased = member.tried
                && !errors.is_empty()
                && errors.iter().all(|found| found.kind.is_some());
            if erased {
                set_kind(info, member.id, Kind::Erased);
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
        // (`lang.md` 1.2). A call that is no term in its body is not one of
        // them: it stands in code only (rule 6 of `lang.md` 1.3).
        if erased_global(info, member.id) {
            let mut own = member.own.clone();
            own.extend(action_in_erased(cx, member.id)?);
            reported.push((member.id, own));
            continue;
        }
        let found = refused.get(at).ok_or(CoreError::BadId)?.clone();
        let mut errors = member.own.clone();
        errors.reserve(found.len());
        for one in &found {
            errors.push(with_chain(cx, levels, info, &causes, one, no_size)?);
        }
        reported.push((member.id, errors));
    }
    Ok(reported)
}

/// LUS4021 for the first call that is no term in the body of an erased
/// definition: nothing runs there (rule 6 of `lang.md` 1.3).
fn action_in_erased(cx: &Cx, id: GlobalId) -> Result<Option<CheckError>, CoreError> {
    let Some(body) = cx.signature().global(id).ok_or(CoreError::BadId)?.body else {
        return Ok(None);
    };
    // An erased function holds every binder at `0`, so no variable of the
    // program is in scope.
    let Some(found) = call_in_erased(cx, &Locals::new(), body, 0)? else {
        return Ok(None);
    };
    let mut error = CheckError::new(found.origin, CheckCode::ActionNotInCode);
    if let Some(callee) = found.callee {
        error = error.with("definition", Datum::Global(callee));
    }
    Ok(Some(error.note(IN_AN_ERASED_FUNCTION)))
}

/// Whether the global is a function with no code: its type is a function
/// type of class `0`, one written `0 function` or `tracked function`, or
/// one whose result is of class `0` or a type and that takes nothing used
/// once (`lang.md` 2.2, 2.5). Such a global has no address, so it is never
/// a value at runtime.
pub fn is_zero_function(cx: &Cx, id: GlobalId) -> Result<bool, CoreError> {
    let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
    let ty = force_at(cx, eval_at(cx, &Env::empty(), decl.ty, 0)?, 0)?;
    if !matches!(ty, Value::Pi(..)) {
        return Ok(false);
    }
    Ok(class_of(cx, class::Locals::closed_in(cx), &ty)? == Class4::Zero)
}

// ---- the chain of LUS4002 ----------------------------------------------------

/// One error to report. A mention of an erased definition also names why that
/// definition is erased, down to the first cause that is not a definition
/// (`lang.md` section 8).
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
/// once more: a second count writes the same tables, and this runs only where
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
        GlobalKind::Extern => match ghost_constant(cx, decl.ty)? {
            Some(cause) => Ok(Some(cause)),
            None => Ok(declared_size(cx, levels, decl.ty, no_size)?.map(|sized| sized.cause)),
        },
        GlobalKind::Def if cx.signature().is_ghost(id) => {
            Ok(Some(cause_at(cx, decl.ty, decl.ty, A_GHOST_CONSTANT)))
        }
        GlobalKind::Def => match by_type(cx, decl.ty)? {
            // Its type says it, and nothing in its body is counted: a count
            // would write tables for a definition that never runs.
            ByType::Erased(cause) => Ok(Some(cause)),
            ByType::Runs | ByType::Tracked => Ok(None),
            ByType::Tried => {
                let Some(body) = decl.body else {
                    return Ok(None);
                };
                Ok(first_cause(&check_body(cx, levels, info, body)?))
            }
        },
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
    /// of its result, that result, and its class.
    Function {
        binders: Vec<Binder>,
        open: Vec<OpenBinder>,
        result: TermId,
        value: Value,
        class: PiClass,
    },
    /// Anything else, forced.
    Done(Value),
}

/// Opens one `Pi` of a type. A curried type is a `Pi` whose result is another
/// one, so a walk of what a type takes and what it gives goes through this
/// until it is done.
fn open_pi(cx: &Cx, value: Value, level: u32, depth: u32) -> Result<Opened, CoreError> {
    let forced = force_at(cx, value, depth)?;
    let Value::Pi(closure, class) = forced else {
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
        class,
    })
}

/// Why a declaration is a ghost constant: a declared value, neither a type
/// nor a function, whose type is of class `0` (`lang.md` 2.2). Nothing when it
/// is not one.
fn ghost_constant(cx: &Cx, ty: TermId) -> Result<Option<Cause>, CoreError> {
    let value = force_at(cx, eval_at(cx, &Env::empty(), ty, 0)?, 0)?;
    if matches!(value, Value::Sort(..) | Value::Pi(..)) {
        return Ok(None);
    }
    if class_of(cx, class::Locals::closed_in(cx), &value)? != Class4::Zero {
        return Ok(None);
    }
    Ok(Some(cause_at(cx, ty, ty, A_GHOST_CONSTANT)))
}

/// The kind of a definition by its type (`lang.md` 1.2): a `0 function` is
/// erased, a `tracked function` is tracked, a function type with a `mut`
/// parameter runs, a function whose result is a type is erased whatever its
/// binders are, and otherwise a binder declared used once makes it run, and
/// with none the class of the result decides, through every `Pi` of a
/// curried type. The result is read under the binders before it, whose types
/// say the class of a variable.
///
/// The type is closed, and it is read inside a branch too, where a local
/// function is declared: its binders are opened past every local a branch
/// defined, so that none is read as that local (`lang.md` 2.6).
fn by_type(cx: &Cx, ty: TermId) -> Result<ByType, CoreError> {
    by_type_written(cx, ty, true)
}

/// [`by_type`], with the `0` of a `0 function` read when `zero` is set, and
/// left out when it is not: the kind the type gives with no such mark on the
/// function itself.
fn by_type_written(cx: &Cx, ty: TermId, zero: bool) -> Result<ByType, CoreError> {
    let mut value = eval_at(cx, &Env::empty(), ty, 0)?;
    let mut term = ty;
    let base = cx.past_defs();
    let mut types: Vec<Value> = Vec::new();
    // Whether a binder met so far is declared used once, and whether one of
    // a list before the last one opened is.
    let mut takes = false;
    let mut took = false;
    for depth in 0..MAX_DEPTH {
        let under = Lvl(base.0.saturating_add(count(types.len())));
        let known = types.clone();
        let lookup = move |level: Lvl| {
            let inner = level.0.checked_sub(base.0)?;
            known.get(inner as usize).cloned()
        };
        match open_pi(cx, value, under.0, depth)? {
            Opened::Function {
                binders,
                open,
                result,
                value: next,
                class,
            } => {
                match class {
                    PiClass::Zero if depth == 0 && !zero => {}
                    PiClass::Zero => {
                        return Ok(ByType::Erased(cause_at(cx, term, ty, A_ZERO_FUNCTION)));
                    }
                    // The definition is tracked when its own type says so. A
                    // function that gives a tracked function gives a value
                    // of class `0`.
                    PiClass::Tracked if depth == 0 => return Ok(ByType::Tracked),
                    PiClass::Tracked if takes => return Ok(ByType::Runs),
                    PiClass::Tracked => {
                        return Ok(ByType::Erased(cause_at(cx, term, ty, A_ZERO_RESULT)));
                    }
                    PiClass::Runs => return Ok(ByType::Runs),
                    PiClass::Computed => {}
                }
                took = takes;
                for (binder, open) in binders.iter().zip(open) {
                    let known = types.clone();
                    let lookup = move |level: Lvl| {
                        let inner = level.0.checked_sub(base.0)?;
                        known.get(inner as usize).cloned()
                    };
                    let here = Lvl(base.0.saturating_add(count(types.len())));
                    let locals = class::Locals::Lookup(here, &lookup);
                    takes =
                        takes || used_once_under(cx, locals, binder.written, &open.ty)?.is_some();
                    types.push(open.ty);
                }
                term = result;
                value = next;
            }
            // A function whose result is a type is a type former: it only
            // mentions its binders, so one used once does not make it run.
            // A function that takes a value used once and gives such a
            // function has a result of class `0`, and runs.
            Opened::Done(Value::Sort(..)) if !took => {
                return Ok(ByType::Erased(a_type(cx, ty)));
            }
            _ if takes => return Ok(ByType::Runs),
            Opened::Done(result) => {
                return Ok(
                    match class_of(cx, class::Locals::Lookup(under, &lookup), &result)? {
                        Class4::Zero => ByType::Erased(cause_at(cx, term, ty, A_ZERO_RESULT)),
                        Class4::One | Class4::Many | Class4::Tracked => ByType::Runs,
                        Class4::Unknown => ByType::Tried,
                    },
                );
            }
        }
    }
    // A type nested that deep is one no source wrote.
    Err(CoreError::TooDeep)
}

/// Whether the type of a definition makes it erased (`lang.md` 1.2).
pub(super) fn erased_by_type(cx: &Cx, ty: TermId) -> Result<bool, CoreError> {
    Ok(matches!(by_type(cx, ty)?, ByType::Erased(_)))
}

/// The class a binder is declared of, when that class is used once and the
/// declaration counts: `1` or `tracked` (`lang.md` 1.2). Only a class that is known is declared:
/// the mark of the binder, or the class of its type with no variable
/// deciding it. `types` are the types of the variables the binder stands
/// under.
pub(super) fn used_once(
    cx: &Cx,
    types: &[Value],
    written: Written,
    ty: &Value,
) -> Result<Option<Mark>, CoreError> {
    used_once_under(cx, class::Locals::Types(types), written, ty)
}

/// [`used_once`], with the types of the variables as a caller has them.
pub(super) fn used_once_under(
    cx: &Cx,
    locals: class::Locals<'_>,
    written: Written,
    ty: &Value,
) -> Result<Option<Mark>, CoreError> {
    let declared = match written {
        Written::Ghost => Class::Zero,
        Written::Once => Class::One,
        Written::Tracked => Class::Tracked,
        Written::None => known_class_of(cx, locals, ty)?,
    };
    Ok(match declared {
        Class::Tracked => Some(Mark::Tracked),
        Class::One => Some(Mark::One),
        Class::Zero | Class::Many => None,
    })
}

/// LUS2018 for a `0 function` that its result erases already: its result is
/// a type, or is of class `0` with no binder declared used once, so the mark
/// says nothing (`lang.md` 1.2).
fn says_nothing(cx: &Cx, ty: TermId) -> Result<Option<CheckError>, CoreError> {
    let value = eval_at(cx, &Env::empty(), ty, 0)?;
    let Value::Pi(_, PiClass::Zero) = force_at(cx, value, 0)? else {
        return Ok(None);
    };
    if !matches!(by_type_written(cx, ty, false)?, ByType::Erased(_)) {
        return Ok(None);
    }
    let at = cx.store().origin(ty).unwrap_or_default();
    Ok(Some(
        CheckError::new(at, CheckCode::MarkMissing).note(SAYS_NOTHING),
    ))
}

/// LUS2018 for each binder of a `0 function` with nothing written whose type
/// is of class `1` or `tracked`: an erased function counts nothing, so the
/// binder writes its `0` (`lang.md` 1.2).
fn unmarked(cx: &Cx, ty: TermId) -> Result<Vec<CheckError>, CoreError> {
    let mut found = Vec::new();
    let value = eval_at(cx, &Env::empty(), ty, 0)?;
    let Opened::Function {
        binders,
        open,
        class: PiClass::Zero,
        ..
    } = open_pi(cx, value, 0, 0)?
    else {
        return Ok(found);
    };
    let mut types: Vec<Value> = Vec::new();
    for (binder, open) in binders.iter().zip(open) {
        if binder.written == Written::None
            && let Some(class) = used_once(cx, &types, binder.written, &open.ty)?
        {
            let at = cx.store().origin(binder.ty).unwrap_or_default();
            found.push(
                CheckError::new(at, CheckCode::MarkMissing)
                    .with("binder", Datum::Name(binder.name))
                    .with("class", Datum::Mark(class))
                    .note(WRITE_ZERO),
            );
        }
        types.push(open.ty);
    }
    Ok(found)
}

/// A cause at a part of a declared type, or at the whole type when the part
/// is one the checker wrote.
fn cause_at(cx: &Cx, part: TermId, whole: TermId, what: &'static str) -> Cause {
    let at = cx.store().origin(part).unwrap_or_default();
    let at = match at.is_checker() {
        true => cx.store().origin(whole).unwrap_or_default(),
        false => at,
    };
    Cause {
        at,
        what,
        names: None,
    }
}

/// Whether the result of a type, through every `Pi` of it, is of class `1`
/// or `*`: a `0 function` with such a result was written to run
/// (`lang.md` 2.2).
fn result_runs(cx: &Cx, ty: TermId) -> Result<bool, CoreError> {
    let mut value = eval_at(cx, &Env::empty(), ty, 0)?;
    let mut types: Vec<Value> = Vec::new();
    for depth in 0..MAX_DEPTH {
        match open_pi(cx, value, count(types.len()), depth)? {
            Opened::Function {
                open, value: next, ..
            } => {
                types.extend(open.into_iter().map(|binder| binder.ty));
                value = next;
            }
            Opened::Done(result) => {
                let found = class_of(cx, class::Locals::Types(&types), &result)?;
                return Ok(matches!(
                    found,
                    Class4::One | Class4::Many | Class4::Tracked
                ));
            }
        }
    }
    Err(CoreError::TooDeep)
}

/// The runtime binder of a `0 function` declaration, or its result, whose
/// type has a size: where it stands, the name of the parameter, its type and
/// why.
struct Sized {
    cause: Cause,
    parameter: Option<Name>,
    ty: TermId,
    reason: SizeReason,
}

/// LUS6001 at the declaration of a `0 function` written to run: the
/// parameter or the result, its type, and why that type has a size
/// (`lang.md` section 8).
fn handles_a_size(sized: Sized) -> CheckError {
    let mut error = CheckError::new(Origin::CHECKER, CheckCode::HandlesAValueWithASize);
    if let Some(name) = sized.parameter {
        error = error.with("parameter", Datum::Name(name));
    }
    error
        .with("type", Datum::Term(sized.ty))
        .with("reason", Datum::Size(Box::new(sized.reason)))
        .at(sized.cause.at, sized.cause.what)
        .note(HANDLES_A_SIZE)
}

/// For a declaration of a `0 function`, the first runtime binder of its type,
/// or its result, whose type has a size. Nothing for any other declaration,
/// which either runs or is no function.
///
/// A `0 function` produces no code, so it may be called in runtime code only
/// when every one of those has no size, and is erased when one of them has
/// one (`lang.md` 2.2). A binder written `0`, or whose type is of class `0`,
/// is no runtime binder: nothing of it is there to hand over.
///
/// A binder whose type is `NoSize(X)`, or a function that gives one, is a
/// hypothesis (`lang.md` 3.3, the last rule). A call gives every argument of
/// a parameter list at once, so every binder of the list is a hypothesis for
/// every other one of it, whatever its order, and for the lists after it and
/// the result (`lang.md` 2.2). Each list is opened, all of its hypotheses are
/// gathered, and only then are its runtime binders asked.
fn declared_size(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    ty: TermId,
    no_size: &NoSize<'_>,
) -> Result<Option<Sized>, CoreError> {
    let mut result = ty;
    let mut value = eval_at(cx, &Env::empty(), ty, 0)?;
    let forced = force_at(cx, value.clone(), 0)?;
    if !matches!(forced, Value::Pi(..))
        || class_of(cx, class::Locals::closed_in(cx), &forced)? != Class4::Zero
    {
        return Ok(None);
    }
    let mut types: Vec<Value> = Vec::new();
    let mut known: Vec<Value> = Vec::new();
    for depth in 0..MAX_DEPTH {
        let level = count(types.len());
        let (binders, open, next) = match open_pi(cx, value, level, depth)? {
            Opened::Function {
                binders,
                open,
                result: term,
                value,
                ..
            } => {
                result = term;
                (binders, open, value)
            }
            Opened::Done(value) => {
                let Some(reason) = no_size(cx, levels, Lvl(level), &value, &known)? else {
                    return Ok(None);
                };
                return Ok(Some(Sized {
                    cause: Cause {
                        at: cx.store().origin(result).unwrap_or_default(),
                        what: RESULT,
                        names: None,
                    },
                    parameter: None,
                    ty: result,
                    reason,
                }));
            }
        };
        // Forced, so that a type written under another name is the type it
        // stands for and not a name the answer does not know.
        for binder in &open {
            let ty = force_at(cx, binder.ty.clone(), depth)?;
            if is_hypothesis(cx, &ty, depth)? {
                known.push(ty.clone());
            }
            types.push(ty);
        }
        let under = Lvl(count(types.len()));
        let list = types.get(level as usize..).unwrap_or_default().to_vec();
        // Every binder is asked under the whole list. The type of one never
        // mentions a later one, so it reads the same there, and a hypothesis
        // after it may speak of it.
        for (binder, ty) in binders.iter().zip(list.iter()) {
            if binder.written == Written::Ghost
                || class_of(cx, class::Locals::Types(&types), ty)? == Class4::Zero
            {
                continue;
            }
            // A token has no size whatever its type.
            if binder.written == Written::Tracked {
                continue;
            }
            if let Some(reason) = no_size(cx, levels, under, ty, &known)? {
                return Ok(Some(Sized {
                    cause: Cause {
                        at: cx.store().origin(binder.ty).unwrap_or_default(),
                        what: PARAMETER,
                        names: None,
                    },
                    parameter: Some(binder.name),
                    ty: binder.ty,
                    reason,
                }));
            }
        }
        value = next;
    }
    // A type nested that deep is one no source wrote.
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

/// A length as a `u32`. No type holds more binders than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

// ---- the table ---------------------------------------------------------------

/// Whether the global only works erased, as the table has it. A global the
/// table does not reach yet is a no.
fn erased_global(info: &CheckInfo, id: GlobalId) -> bool {
    info.erased.get(id.index() as usize) == Some(&Kind::Erased)
}

/// Writes the kind of one global, growing the table to the id. A global the
/// table has not reached runs.
fn set_kind(info: &mut CheckInfo, id: GlobalId, kind: Kind) {
    let at = id.index() as usize;
    if info.erased.len() <= at {
        info.erased.resize(at.saturating_add(1), Kind::Runs);
    }
    if let Some(cell) = info.erased.get_mut(at) {
        *cell = kind;
    }
}
