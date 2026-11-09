//! The kind of each definition: erased, tracked, or one that runs
//! (`lang.md` 1.2 and 1.3).
//!
//! A definition has its kind by its type (`lang.md` 1.2). A result of class
//! `ghost`, or a type, with no binder declared used once, is erased with no
//! count: every binder of it is ghost. A result of class `linear`, `tracked` or
//! `free`, a binder declared used once, and a function type with a `mutable`
//! parameter, run, and every error in the body is reported where it stands.
//! A `ghost function` is erased whatever its result, and a `tracked function` is
//! tracked: it emits no code, and its body is counted as the body of one
//! (`check::usage`). A result whose class is not known, a bare `T` with `T:
//! Type`, counts as `linear`: the function runs, and every error in its body is
//! reported where it stands. A definition that may not end runs whatever its
//! type (`lang.md` 2.8); a tracked function ends, so there it is an error of
//! the count.
//!
//! A binder is declared used once when it is declared `linear` or `tracked`. A
//! binder of a type of class `linear` or `tracked` in a `ghost function` writes its
//! `ghost`, which is LUS2018. A binder is declared used once by a class that is
//! known: one whose type is a variable, whatever its sort, is not.
//!
//! A declaration exists at runtime unless its type is of class `ghost`. A
//! declaration of a `ghost function` produces no code: it may stand in runtime
//! code only when every runtime binder of its type and its result have no
//! size, and is erased when one of them has one (`lang.md` 2.2). That is no
//! error, unless its result is of class `linear` or `free`, which says it was written
//! to run: then it is LUS6001 at the declaration, with the parameter or the
//! result and why its type has a size, and it is not erased but read as if it
//! produced no code, so that its callers report only their own errors. Where
//! the library declares `Pointer`, an address is a value and an erased function
//! may take one and give one, as `at_cell` does (`lang.md` 2.10): there such
//! a declaration is erased, and LUS6001 is not raised.
//!
//! A definition is erased by its type alone, so the kind of every global of
//! one cycle is known before any body is counted, and each is counted once.

use super::action::call_in_erased;
use super::ends::global_may_not_end;
use super::function_type::{Reading, Step};
use super::nosize::{SizeReason, is_hypothesis};
use super::order;
use super::typing::Locals;
use super::usage::{UsageError, captures_in_erased, check_global};
use super::{CheckCode, CheckError, Datum};
use crate::class::{self, Class4, class_of, known_class_of};
use crate::eval::{Cx, eval_at, force_at};
use crate::level::LevelGraph;
use crate::value::{Env, Value};
use lus_term::check::{CheckInfo, Kind};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, GlobalId, Lvl, Mark, Name, Origin, TermId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{PiClass, Written};

/// Whether a type has no size (`lang.md` 3.3), asked of a value that stands
/// under that many variables, with the type of each hypothesis in scope. The
/// answer is `None` when it has none, and why it has one otherwise. The
/// driver answers it, and the pass never looks inside a type for it.
pub type NoSize<'a, 'r> = dyn Fn(
        &mut Cx<'r>,
        &mut LevelGraph,
        Lvl,
        &Value<'r>,
        &[Value<'r>],
    ) -> Result<Option<SizeReason>, CoreError>
    + 'a;

/// What LUS4002 says about a `ghost function` that handles a value with a size.
const PARAMETER: &str = "the parameter that has a size";
/// The same for its result.
const RESULT: &str = "the result that has a size";
/// What it says about a definition that gives a type (rule 3 of `lang.md` 1.3).
const A_TYPE: &str = "a definition of a type";
/// What it says about a definition whose result is of class `ghost`.
const A_ZERO_RESULT: &str = "a result of class `ghost`";
/// What it says about a definition written `ghost function`.
const A_ZERO_FUNCTION: &str = "a `ghost function`";

/// The note on an error in the body of a definition its type would erase,
/// which runs because it may not end (`lang.md` 2.8).
const RUNS_ENDLESS: &str = "this definition runs though its type would erase it, because it may not \
     end: an `unbounded` loop, or a definition that may not end, is in it. Drop `unbounded` for the \
     loop to end, and the definition is erased";

/// What it says about a declared value of class `ghost`.
const A_GHOST_CONSTANT: &str = "a ghost constant";

/// What LUS2018 says of a binder of a `ghost function` that is used once
/// (`lang.md` 1.2).
const WRITE_ZERO: &str = "a `ghost function` counts nothing, so it takes nothing that is used once: \
     write `ghost` on the binder, which then only mentions the value";

/// What LUS2018 says of a `ghost function` that its result erases already
/// (`lang.md` 1.2).
const SAYS_NOTHING: &str = "the `ghost` says nothing: the result erases the function already, so \
     write `function`";

/// What LUS4021 says of a call that is no term in an erased function (rule
/// 6 of `lang.md` 1.3).
const IN_AN_ERASED_FUNCTION: &str = "an erased function runs nothing, so no call that is no \
     term stands in it";

/// What LUS6001 says of a `ghost function` written to run (`lang.md` 2.2).
const HANDLES_A_SIZE: &str = "a `ghost function` produces no code, so no value that occupies \
     memory crosses it: declare a `function` if something runs, or write `ghost` on the \
     binder if only the checker reads it";

/// Why one global is erased: where the first thing that says so stands, and
/// what that thing is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Cause {
    /// Where it stands.
    at: Origin,
    /// What the message calls it.
    what: &'static str,
}

/// One global of the group, as the rules read it.
struct Member {
    /// Which global it is.
    id: GlobalId,
    /// Its body, when the rules count the uses in it.
    body: Option<TermId>,
    /// Whether it is a declared function whose type does not erase it, so
    /// its binders are held as a body would hold them and its type is read
    /// under them.
    declared: bool,
    /// What it reports whether or not it turns out erased: LUS6001 on a
    /// `ghost function` written to run.
    own: Vec<CheckError>,
    /// Whether it runs only because it may not end: its type would erase it.
    endless: bool,
}

/// What the type of a definition says of it (`lang.md` 1.2).
enum ByType {
    /// It is erased, and this is why.
    Erased(Cause),
    /// It is tracked.
    Tracked,
    /// It runs.
    Runs,
}

/// Counts the uses in every global of a group (a cycle of forward
/// declarations, or one definition) and decides for each whether it only
/// works erased. The answer is, in the order of the group, the errors to
/// report for each global: none for one that is not erased with no error, or
/// for one that turned out erased.
///
/// # Cost
///
/// Reads the type of each member a few times, each with an [`eval_at`] and a
/// walk of its `Pi`s through `Reading`: [`by_type`], and, by what the type
/// says, [`says_nothing`] and [`unmarked`], [`ghost_constant`] or
/// [`declared_size`], which asks the driver's `no_size`. Then it counts the
/// body of each member once with [`check_global`], and for a member that
/// turned out erased walks its body once more with [`captures_in_erased`]
/// and with [`action_in_erased`], which is one [`call_in_erased`]. For each
/// member that runs it also walks the body once more with
/// [`crate::check::order::check_global`], and it runs [`with_cause`] once per
/// error found. A definition's body is therefore walked up to three times, by
/// three different passes, each linear in the body; nothing is shared between
/// them.
///
/// # Invariants
///
/// Writes the kind of every member before it counts any body, so a member
/// of a cycle reads the kind of another by its type alone. Only grows
/// `orders`, the memo of the orders pass across groups.
///
/// # Called by
///
/// `lus_elab::passes::one_group`.
pub fn check_group<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    orders: &mut order::Orders,
    group: &[GlobalId],
    no_size: &NoSize<'_, 'r>,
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
            declared: false,
            own: Vec::new(),
            endless: false,
        };
        let by_type = by_type(cx, decl.ty)?;
        member.declared = decl.kind == GlobalKind::Extern && !matches!(by_type, ByType::Erased(_));
        // What may not end runs whatever its result, so only a written
        // `ghost` erases it, and its body is then an erased position, where
        // what may not end is an error (`lang.md` 1.2 and 2.8).
        let written_ghost = cx.signature().is_ghost(id) || zero_function(cx, decl.ty)?;
        let endless_ghost =
            decl.kind == GlobalKind::Def && global_may_not_end(info, id) && written_ghost;
        // A binder of a `ghost function` that is used once writes its `ghost`
        // (`lang.md` 1.2).
        // And `ghost function` on a function that its result erases already says
        // nothing: with it gone no binder owes a `ghost`. It says something on
        // one that may not end, which its result does not erase.
        if matches!(by_type, ByType::Erased(_)) && !endless_ghost {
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
                member.body = decl.body();
            }
            // A declaration has no body to count. A `ghost function` is checked
            // for the sizes it would hand over (`lang.md` 2.2).
            // A ghost constant has no bits: it is erased, and a runtime
            // mention of it is LUS4002 (`lang.md` 2.2).
            GlobalKind::Extern if let Some(cause) = ghost_constant(cx, decl.ty)? => {
                set_kind(info, id, Kind::Erased);
                causes.push((id, cause));
            }
            GlobalKind::Extern => {
                if let Some(sized) = declared_size(cx, levels, decl.ty, no_size)? {
                    // A result of class `linear` or `free` says the declaration was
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
                    // a library that declares no `Pointer`.
                    let addresses = cx
                        .signature()
                        .builtins()
                        .global(Known::MemoryPointer)
                        .is_some();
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
            // Written `ghost`, it is erased, and what may not end in its body
            // stands in an erased position (LUS5003).
            GlobalKind::Def if endless_ghost => {
                set_kind(info, id, Kind::Erased);
                causes.push((id, cause_at(cx, decl.ty, decl.ty, A_ZERO_FUNCTION)));
                let found = match decl.body() {
                    Some(body) => super::ends::erased_may_not_end_at(
                        cx.store(),
                        cx.signature(),
                        info,
                        body,
                        0,
                    )?,
                    None => None,
                };
                let at = found
                    .or_else(|| cx.store().origin(decl.ty))
                    .unwrap_or_default();
                member
                    .own
                    .push(CheckError::new(at, CheckCode::MayNotEndInErasedPosition));
            }
            // What may not end runs whatever its type, and keeps every error
            // (`lang.md` 2.8).
            GlobalKind::Def if global_may_not_end(info, id) => {
                member.endless = matches!(by_type, ByType::Erased(_));
                member.body = decl.body();
            }
            // A definition written `ghost T` is a ghost constant: erased whatever
            // the class of `T`, as a declared one of class `ghost` is, and a
            // runtime mention of it is LUS4002 (`lang.md` 1.2).
            GlobalKind::Def if cx.signature().is_ghost(id) => {
                set_kind(info, id, Kind::Erased);
                causes.push((id, cause_at(cx, decl.ty, decl.ty, A_GHOST_CONSTANT)));
            }
            GlobalKind::Def => match by_type {
                // Erased by its type, so no use in it is counted. Its type is
                // the whole reason.
                ByType::Erased(cause) => {
                    set_kind(info, id, Kind::Erased);
                    causes.push((id, cause));
                }
                ByType::Runs | ByType::Tracked => member.body = decl.body(),
            },
        }
        members.push(member);
    }
    // What the count of each member refused. Every member has its kind by
    // its type by now, so each is counted once.
    let mut refused: Vec<Vec<UsageError>> = Vec::with_capacity(members.len());
    for member in &members {
        refused.push(match member.body {
            Some(_) if !erased_global(info, member.id) => {
                check_global(cx, levels, info, member.id)?
            }
            // A declared function has no body, but its type is read under
            // its binders: a call through one in the program is no term
            // there (rule 6 of `lang.md` 1.3).
            None if member.declared && !erased_global(info, member.id) => {
                check_global(cx, levels, info, member.id)?
            }
            // Nothing of an erased definition is counted, but a lambda in it
            // is a function value all the same, and captures no fact that is
            // not objective (`lang.md` 2.5).
            _ if erased_global(info, member.id) => captures_in_erased(cx, levels, info, member.id)?,
            _ => Vec::new(),
        });
    }
    let mut reported = Vec::with_capacity(members.len());
    for (at, member) in members.iter().enumerate() {
        // The errors of a definition that turned out erased are dropped
        // (`lang.md` 1.2). A call that is no term in its body is not one of
        // them: it stands in code only (rule 6 of `lang.md` 1.3). Nor is a
        // capture of a fact that is not objective.
        if erased_global(info, member.id) {
            let mut own = member.own.clone();
            for one in refused.get(at).ok_or(CoreError::BadId)? {
                own.push(one.error.clone());
            }
            own.extend(action_in_erased(cx, member.id)?);
            reported.push((member.id, own));
            continue;
        }
        let found = refused.get(at).ok_or(CoreError::BadId)?.clone();
        let mut errors = member.own.clone();
        errors.reserve(found.len());
        for one in &found {
            let error = with_cause(cx, levels, info, &causes, one, no_size)?;
            // Its body is code only because it may not end, which a reader of
            // its type does not see.
            errors.push(match member.endless {
                true => error.note(RUNS_ENDLESS),
                false => error,
            });
        }
        // The orders its body gives atomic instructions (`lang.md` 4.10).
        if member.body.is_some() {
            errors.extend(order::check_global(cx, orders, member.id)?);
        }
        reported.push((member.id, errors));
    }
    Ok(reported)
}

/// LUS4021 for the first call that is no term in the body of an erased
/// definition: nothing runs there (rule 6 of `lang.md` 1.3).
fn action_in_erased<'r>(cx: &Cx<'r>, id: GlobalId) -> Result<Option<CheckError>, CoreError> {
    let Some(body) = cx.signature().global(id).ok_or(CoreError::BadId)?.body() else {
        return Ok(None);
    };
    // An erased function holds every binder at `ghost`, so no variable of the
    // program is in scope.
    let Some(found) = call_in_erased(cx, &Locals::new(cx.region()), body, 0)? else {
        return Ok(None);
    };
    let mut error = CheckError::new(found.origin, CheckCode::ActionNotInCode);
    if let Some(callee) = found.callee {
        error = error.with("definition", Datum::Global(callee));
    }
    Ok(Some(error.note(IN_AN_ERASED_FUNCTION)))
}

/// Whether the global is a function with no code: its type is a function
/// type of class `ghost`, one written `ghost function` or `tracked function`, or
/// one whose result is of class `ghost` or a type and that takes nothing used
/// once (`lang.md` 2.2, 2.5). Such a global has no address, so it is never
/// a value at runtime.
///
/// # Cost
///
/// Evaluates and forces the declared type once, then one [`class_of`] of
/// it. Reads no body. Usage asks it once for each mention of a global in a
/// runtime position, so the type of a global that is mentioned `k` times is
/// evaluated `k` times.
///
/// # Called by
///
/// `crate::check::usage::Walk::no_address`, `crate::check::usage::Walk::runs`.
pub fn is_zero_function<'r>(cx: &Cx<'r>, id: GlobalId) -> Result<bool, CoreError> {
    let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
    let ty = force_at(cx, eval_at(cx, &Env::empty(), decl.ty, 0)?, 0)?;
    if !matches!(ty, Value::Pi(..)) {
        return Ok(false);
    }
    Ok(class_of(cx, class::Locals::closed_in(cx), &ty)? == Class4::Zero)
}

// ---- why LUS4002 stands -------------------------------------------------------

/// One error to report. A mention of an erased definition also names why that
/// definition is erased (`lang.md` section 8).
fn with_cause<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    causes: &[(GlobalId, Cause)],
    found: &UsageError,
    no_size: &NoSize<'_, 'r>,
) -> Result<CheckError, CoreError> {
    let mut error = found.error.clone();
    if error.code != CheckCode::ErasedDefinitionAtRuntime {
        return Ok(error);
    }
    // A definition is erased by its type alone, so its type, or the
    // declaration of a size it handles, is the whole reason.
    let Some(id) = found
        .erased_definition()
        .filter(|&id| erased_global(info, id))
    else {
        return Ok(error);
    };
    if let Some(cause) = cause_of(cx, levels, causes, id, no_size)?
        && !cause.at.is_checker()
    {
        // A place the source did not write says nothing to a reader.
        error = error.at(cause.at, cause.what);
    }
    Ok(error)
}

/// Why one erased global is erased.
///
/// The globals of this group answered it as they were decided. One of an
/// earlier group is answered again here, from its type.
fn cause_of<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    causes: &[(GlobalId, Cause)],
    id: GlobalId,
    no_size: &NoSize<'_, 'r>,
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
        },
    }
}

/// Why a definition that gives a type is erased: its declared type, which is
/// where it is written.
fn a_type<'r>(cx: &Cx<'r>, ty: TermId) -> Cause {
    Cause {
        at: cx.store().origin(ty).unwrap_or_default(),
        what: A_TYPE,
    }
}

// ---- what a type says --------------------------------------------------------

/// Why a declaration is a ghost constant: a declared value, neither a type
/// nor a function, whose type is of class `ghost` (`lang.md` 2.2). Nothing when it
/// is not one.
fn ghost_constant<'r>(cx: &Cx<'r>, ty: TermId) -> Result<Option<Cause>, CoreError> {
    let value = force_at(cx, eval_at(cx, &Env::empty(), ty, 0)?, 0)?;
    if matches!(value, Value::Sort(..) | Value::Pi(..)) {
        return Ok(None);
    }
    if class_of(cx, class::Locals::closed_in(cx), &value)? != Class4::Zero {
        return Ok(None);
    }
    Ok(Some(cause_at(cx, ty, ty, A_GHOST_CONSTANT)))
}

/// The kind of a definition by its type (`lang.md` 1.2): a `ghost function` is
/// erased, a `tracked function` is tracked, a function type with a `mutable`
/// parameter runs, a function whose result is a type is erased whatever its
/// binders are, and otherwise a binder declared used once makes it run, and
/// with none the class of the result decides, through every `Pi` of a
/// curried type. The result is read under the binders before it, whose types
/// say the class of a variable.
///
/// The type is closed, and it is read inside a branch too, where a local
/// function is declared: its binders are opened past every local a branch
/// defined, so that none is read as that local (`lang.md` 2.6).
///
/// # Mirrors
///
/// `lus_kernel::action::kind_of` checks this again: the kind of a definition
/// from its type (`lang.md` 1.2).
/// `lus_kernel::class::kind_by_type` checks this again: the kind of a
/// definition from its type (`lang.md` 1.2).
/// `lus_kernel::class::kind_of_function` checks this again: the kind of a
/// function type (`lang.md` 1.2).
/// `lus_kernel::class::kind_of_global` checks this again: the kind of a
/// declared function (`lang.md` 1.2).
fn by_type<'r>(cx: &Cx<'r>, ty: TermId) -> Result<ByType, CoreError> {
    by_type_written(cx, ty, true)
}

/// [`by_type`], with the `ghost` of a `ghost function` read when `zero` is set, and
/// left out when it is not: the kind the type gives with no such mark on the
/// function itself.
fn by_type_written<'r>(cx: &Cx<'r>, ty: TermId, zero: bool) -> Result<ByType, CoreError> {
    let value = eval_at(cx, &Env::empty(), ty, 0)?;
    let mut reading = Reading::closed(cx.past_defs(), value);
    let mut term = ty;
    // Whether a binder met so far is declared used once, and whether one of
    // a list before the last one opened is.
    let mut takes = false;
    let mut took = false;
    let mut first = true;
    loop {
        match reading.next(cx)? {
            Step::Function {
                binders,
                open,
                result,
                class,
            } => {
                match class {
                    PiClass::Zero if first && !zero => {}
                    PiClass::Zero => {
                        return Ok(ByType::Erased(cause_at(cx, term, ty, A_ZERO_FUNCTION)));
                    }
                    // The definition is tracked when its own type says so. A
                    // function that gives a tracked function gives a value
                    // of class `ghost`.
                    PiClass::Tracked if first => return Ok(ByType::Tracked),
                    PiClass::Tracked if takes => return Ok(ByType::Runs),
                    PiClass::Tracked => {
                        return Ok(ByType::Erased(cause_at(cx, term, ty, A_ZERO_RESULT)));
                    }
                    PiClass::Computed => {}
                }
                took = takes;
                for (binder, open) in binders.iter().zip(open) {
                    takes = takes || reading.used_once(cx, binder.written, &open.ty)?.is_some();
                    reading.enter(open.ty);
                }
                term = result;
                first = false;
            }
            // A function whose result is a type is a type former: it only
            // mentions its binders, so one used once does not make it run.
            // A function that takes a value used once and gives such a
            // function has a result of class `ghost`, and runs.
            Step::Done(Value::Sort(..)) if !took => return Ok(ByType::Erased(a_type(cx, ty))),
            _ if takes => return Ok(ByType::Runs),
            Step::Done(result) => {
                return Ok(match reading.class_of(cx, &result)? {
                    Class4::Zero => ByType::Erased(cause_at(cx, term, ty, A_ZERO_RESULT)),
                    // A result whose class is not known, a bare `T`,
                    // counts as `linear`: `ghost function` is how such a function is
                    // erased (`lang.md` 1.2).
                    Class4::One | Class4::Many | Class4::Tracked | Class4::Unknown => ByType::Runs,
                });
            }
        }
    }
}

/// Whether the type of a definition makes it erased (`lang.md` 1.2).
///
/// # Cost
///
/// One [`by_type`]: evaluates the type, then reads each `Pi` of a curried
/// type, asking the class of each binder, until one settles the kind. Reads
/// no body. [`crate::check::action::fill_actions`] calls it once per member,
/// and [`crate::check::closed::closed_computations`] once per global it
/// meets in a term, so a global mentioned `k` times has its type read `k`
/// times.
///
/// # Mirrors
///
/// `lus_kernel::class::erased_by_type` checks this again: whether the type of a
/// definition makes it erased (`lang.md` 1.2).
///
/// # Called by
///
/// [`crate::check::action::fill_actions`],
/// `crate::check::action::erased_arguments`,
/// `crate::check::closed::Walk::visit`.
pub(super) fn erased_by_type<'r>(cx: &Cx<'r>, ty: TermId) -> Result<bool, CoreError> {
    Ok(matches!(by_type(cx, ty)?, ByType::Erased(_)))
}

/// Whether the type of a definition makes it one that runs: neither erased
/// nor tracked (`lang.md` 1.2).
///
/// # Cost
///
/// One [`by_type`]: evaluates the type and reads its `Pi`s until one settles
/// the kind. Reads no body.
///
/// # Called by
///
/// [`crate::check::ends::fill_may_not_end`].
pub(super) fn runs_by_type<'r>(cx: &Cx<'r>, ty: TermId) -> Result<bool, CoreError> {
    Ok(matches!(by_type(cx, ty)?, ByType::Runs))
}

/// [`super::function_type::Reading::used_once`], with the types of the variables as a caller has them.
/// A type that counts as `tracked`, `P` with `P: tracked Type`, holds what is
/// counted as a token at every instance, so it is used once here as a type
/// known to be is (rule 6 of `lang.md` 1.3).
///
/// # Cost
///
/// One [`known_class_of`] of the type when nothing is written on the binder,
/// and one [`class::class_of`] more where that class is `ghost` or `free`; else
/// constant.
///
/// # Called by
///
/// `crate::check::function_type::Reading::used_once`.
pub(super) fn used_once_under<'r>(
    cx: &Cx<'r>,
    locals: class::Locals<'_, 'r>,
    written: Written,
    ty: &Value<'r>,
) -> Result<Option<Mark>, CoreError> {
    let declared = match written {
        Written::Ghost => Class::Zero,
        Written::Once => Class::One,
        Written::Tracked => Class::Tracked,
        Written::None => match known_class_of(cx, locals, ty)? {
            Class::Zero | Class::Many
                if class::class_of(cx, locals, ty)? == class::Class4::Tracked =>
            {
                Class::Tracked
            }
            known => known,
        },
    };
    Ok(match declared {
        Class::Tracked => Some(Mark::Tracked),
        Class::One => Some(Mark::One),
        Class::Zero | Class::Many => None,
    })
}

/// LUS2018 for a `ghost function` that its result erases already: its result is
/// a type, or is of class `ghost` with no binder declared used once, so the mark
/// says nothing (`lang.md` 1.2).
///
/// # Mirrors
///
/// `lus_kernel::class::erased_unwritten` checks this again: a function marked
/// erased that its result already erases is refused (`lang.md` 1.2).
/// Whether a type is that of a function written `ghost function`.
fn zero_function<'r>(cx: &Cx<'r>, ty: TermId) -> Result<bool, CoreError> {
    let value = eval_at(cx, &Env::empty(), ty, 0)?;
    Ok(matches!(
        force_at(cx, value, 0)?,
        Value::Pi(_, PiClass::Zero)
    ))
}

fn says_nothing<'r>(cx: &Cx<'r>, ty: TermId) -> Result<Option<CheckError>, CoreError> {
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

/// LUS2018 for each binder of a `ghost function` with nothing written whose type
/// is of class `linear` or `tracked`: an erased function counts nothing, so the
/// binder writes its `ghost` (`lang.md` 1.2).
fn unmarked<'r>(cx: &Cx<'r>, ty: TermId) -> Result<Vec<CheckError>, CoreError> {
    let mut found = Vec::new();
    let value = eval_at(cx, &Env::empty(), ty, 0)?;
    let mut reading = Reading::closed(Lvl(0), value);
    let Step::Function {
        binders,
        open,
        class: PiClass::Zero,
        ..
    } = reading.next(cx)?
    else {
        return Ok(found);
    };
    for (binder, open) in binders.iter().zip(open) {
        if binder.written == Written::None
            && let Some(class) = reading.used_once(cx, binder.written, &open.ty)?
        {
            let at = cx.store().origin(binder.ty).unwrap_or_default();
            found.push(
                CheckError::new(at, CheckCode::MarkMissing)
                    .with("binder", Datum::Name(binder.name))
                    .with("class", Datum::Mark(class))
                    .note(WRITE_ZERO),
            );
        }
        reading.enter(open.ty);
    }
    Ok(found)
}

/// A cause at a part of a declared type, or at the whole type when the part
/// is one the checker wrote.
fn cause_at<'r>(cx: &Cx<'r>, part: TermId, whole: TermId, what: &'static str) -> Cause {
    let at = cx.store().origin(part).unwrap_or_default();
    let at = match at.is_checker() {
        true => cx.store().origin(whole).unwrap_or_default(),
        false => at,
    };
    Cause { at, what }
}

/// Whether the result of a type, through every `Pi` of it, is of class `linear`
/// or `free`: a `ghost function` with such a result was written to run
/// (`lang.md` 2.2).
fn result_runs<'r>(cx: &Cx<'r>, ty: TermId) -> Result<bool, CoreError> {
    let value = eval_at(cx, &Env::empty(), ty, 0)?;
    let mut reading = Reading::closed(Lvl(0), value);
    loop {
        match reading.next(cx)? {
            Step::Function { open, .. } => {
                for binder in open {
                    reading.enter(binder.ty);
                }
            }
            Step::Done(result) => {
                return Ok(matches!(
                    reading.class_of(cx, &result)?,
                    Class4::One | Class4::Many | Class4::Tracked
                ));
            }
        }
    }
}

/// The runtime binder of a `ghost function` declaration, or its result, whose
/// type has a size: where it stands, the name of the parameter, its type and
/// why.
struct Sized {
    cause: Cause,
    parameter: Option<Name>,
    ty: TermId,
    /// How many binders `ty` stands under in the declared type.
    depth: u32,
    reason: SizeReason,
}

/// LUS6001 at the declaration of a `ghost function` written to run: the
/// parameter or the result, its type, and why that type has a size
/// (`lang.md` section 8).
fn handles_a_size(sized: Sized) -> CheckError {
    let mut error = CheckError::new(Origin::CHECKER, CheckCode::HandlesAValueWithASize);
    if let Some(name) = sized.parameter {
        error = error.with("parameter", Datum::Name(name));
    }
    error
        .with("type", Datum::Term(sized.ty))
        .under(sized.depth)
        .with("reason", Datum::Size(Box::new(sized.reason)))
        .at(sized.cause.at, sized.cause.what)
        .note(HANDLES_A_SIZE)
}

/// For a declaration of a `ghost function`, the first runtime binder of its type,
/// or its result, whose type has a size. Nothing for any other declaration,
/// which either runs or is no function.
///
/// A `ghost function` produces no code, so it may be called in runtime code only
/// when every one of those has no size, and is erased when one of them has
/// one (`lang.md` 2.2). A binder written `ghost`, or whose type is of class `ghost`,
/// is no runtime binder: nothing of it is there to hand over.
///
/// A binder whose type is `NoSize(X)`, or a function that gives one, is a
/// hypothesis (`lang.md` 3.3, the last rule). A call gives every argument of
/// a parameter list at once, so every binder of the list is a hypothesis for
/// every other one of it, whatever its order, and for the lists after it and
/// the result (`lang.md` 2.2). Each list is opened, all of its hypotheses are
/// gathered, and only then are its runtime binders asked.
fn declared_size<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    ty: TermId,
    no_size: &NoSize<'_, 'r>,
) -> Result<Option<Sized>, CoreError> {
    let mut result = ty;
    let value = eval_at(cx, &Env::empty(), ty, 0)?;
    let forced = force_at(cx, value, 0)?;
    if !matches!(forced, Value::Pi(..))
        || class_of(cx, class::Locals::closed_in(cx), &forced)? != Class4::Zero
    {
        return Ok(None);
    }
    let mut reading = Reading::closed(Lvl(0), value);
    let mut known: Vec<Value> = Vec::new();
    for depth in 0..MAX_DEPTH {
        let (binders, open) = match reading.next(cx)? {
            Step::Function {
                binders,
                open,
                result: term,
                ..
            } => {
                result = term;
                (binders, open)
            }
            Step::Done(value) => {
                let Some(reason) = no_size(cx, levels, reading.level(), &value, &known)? else {
                    return Ok(None);
                };
                return Ok(Some(Sized {
                    cause: Cause {
                        at: cx.store().origin(result).unwrap_or_default(),
                        what: RESULT,
                    },
                    parameter: None,
                    ty: result,
                    depth: reading.level().0,
                    reason,
                }));
            }
        };
        // Forced, so that a type written under another name is the type it
        // stands for and not a name the answer does not know.
        let first = reading.level().0;
        let mut list = Vec::with_capacity(open.len());
        for binder in &open {
            let ty = force_at(cx, binder.ty, depth)?;
            if is_hypothesis(cx, &ty, depth)? {
                known.push(ty);
            }
            reading.enter(ty);
            list.push(ty);
        }
        let under = reading.level();
        // Every binder is asked under the whole list. The type of one never
        // mentions a later one, so it reads the same there, and a hypothesis
        // after it may speak of it.
        for (place, (binder, ty)) in binders.iter().zip(list.iter()).enumerate() {
            if binder.written == Written::Ghost || reading.class_of(cx, ty)? == Class4::Zero {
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
                    },
                    parameter: Some(binder.name),
                    ty: binder.ty,
                    depth: first.saturating_add(crate::count(place)),
                    reason,
                }));
            }
        }
    }
    // A type nested that deep is one no source wrote.
    Err(CoreError::TooDeep)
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
