//! Actions (rule 6 of `lang.md` 1.3). A definition is an action when it runs
//! or is tracked and has a binder or a result declared used once, or when
//! its body calls an action. A declared function is one by its type alone.
//! Nothing is written on the definition: the table is worked out here, as
//! the table of what may not end is (`check::ends`).
//!
//! **By its type.** A binder or a result is declared used once by a class
//! that is known: the mark `tracked`, or a type of class `tracked` with no
//! variable deciding it, and the same for `linear`. A `ghost function` counts
//! nothing and is no action.
//!
//! **By its body.** A mention of an action in a position that runs is
//! enough, as for what may not end: `apply(act)` hands `act` to someone who
//! calls it. A call through a parameter or a field of a key whose type takes
//! or gives a value used once is such a mention, read by that type. The body
//! is read as it is written, and a definition that is erased by its type is
//! no action whatever its body holds: a call of an action there is an error,
//! which [`call_in_erased`] finds.
//!
//! **A loop** is a function called where it is written (`lang.md` 2.14), so
//! it is an action where it stands when a function of its type would be
//! one: a state or its result is declared used once, a token it carries
//! among them. One whose body calls an action is one already, since its body
//! runs where it stands.
//!
//! **A call that is no term.** A call is a term only when its callee is no
//! action and every argument that holds a code address is closed and holds
//! no action; a call through a function value that is not known is no term
//! either. Such a call never
//! reduces, which is evaluation's part (`eval::call_is_term`). It stands in
//! code only, so one in an erased position is LUS4021: [`call_in_erased`]
//! finds the first. And a binding whose value runs one has no definition:
//! its name is a new value that only its type speaks of
//! ([`binds_a_new_value`]).
//!
//! **A function value that is not known** is one the program holds. A
//! variable held at `ghost` only mentions a function and holds no code address,
//! so a call through it in an erased position is a term: `Equal(f(a), f(b))`
//! in the type of `congruence` is one.
//!
//! Evaluation reads the signature, so [`fill_actions`] writes its answers
//! there and keeps no table of its own.

use std::collections::BTreeSet;

use super::close_over_group;
use super::count::held_in;
use super::erased::erased_by_type;
use super::function_type::{Reading, Step};
use super::typing::{Locals, field_type_at};
use crate::class::{self, Class4, class_of};
use crate::eval::may_be_given_code;
use crate::eval::project_at;
use crate::eval::{Code, Cx, code_given_written, eval_at, force_at, gives_a_new_value};
use crate::region::Region;
use crate::value::{Closure, Env, Value};
use lus_term::check::CheckInfo;
use lus_term::children::{branch_fields, children, running_parts};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, FixId, GlobalId, Lvl, Name, Origin, TermId};
use lus_term::signature::{GlobalKind, Signature};
use lus_term::store::TermStore;
use lus_term::term::{FixKind, PiClass, Range, Term, Written};

// ---- the table ---------------------------------------------------------------

/// Works out which globals of one group are actions: a cycle of forward
/// declarations, or one definition. The groups are run callees first, so a
/// mention outside the group is read from the signature as it stands. Each
/// action is written to the signature, which is where evaluation reads it.
///
/// # Cost
///
/// Calls [`action_by_type`] and [`erased_by_type`] once per member, then
/// hands the members whose type does not settle them to [`close_over_group`].
/// A round calls [`runs_an_action`] once on the whole body of each member not
/// yet an action, so the bodies are walked once per round. Each round but the
/// last marks a member, so a group of `m` members is walked at most `m + 1`
/// times over; a group of one costs one walk, or two when its body is an
/// action. Nothing is cached between groups.
///
/// # Invariants
///
/// Only adds to the actions of the signature, never removes one: that is what
/// lets [`close_over_group`] end.
///
/// # Mirrors
///
/// `lus_kernel::action::check_action` checks this again: which globals are
/// actions: by their type, or by what their body runs (`lang.md` 1.3).
///
/// # Called by
///
/// `lus_elab::passes::one_group`, `lus_elab::top::actions_of`.
pub fn fill_actions<'r>(
    cx: &mut Cx<'r>,
    info: &mut CheckInfo,
    group: &[GlobalId],
) -> Result<(), CoreError> {
    // Each entry that turns to yes takes the next rank, so what it rests on
    // in the group was set before it (`compiler.md` 3.4).
    let mut next: u32 = 1;
    // The members found to be actions so far. A member an earlier answer
    // marked counts only once this fill finds it again, so that every yes
    // here rests on one found before it.
    let mut found: BTreeSet<GlobalId> = BTreeSet::new();
    // The body of each member that its type does not settle.
    let mut bodies = Vec::with_capacity(group.len());
    for &id in group {
        info.of_global_mut(id).ranks.action = 0;
        let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
        let by_type = action_by_type(cx, decl.ty)?;
        if by_type {
            cx.signature_mut().set_action(id)?;
            found.insert(id);
        }
        // A function the checker runs is computed at every call, and the
        // call stands for the value form it gives: its body runs nowhere in
        // the program (`lang.md` 1.3, 2.15).
        let open = !by_type
            && decl.kind == GlobalKind::Def
            && !cx.signature().is_ghost(id)
            && !cx.signature().runs_in_checker(id)
            && !erased_by_type(cx, decl.ty)?;
        bodies.extend(decl.body().filter(|_| open).map(|body| (id, body)));
    }
    close_over_group(
        &mut (cx, info, found),
        bodies.len(),
        |(_, _, found), at| bodies.get(at).is_none_or(|(id, _)| found.contains(id)),
        |(cx, info, found), at| {
            let Some(&(id, body)) = bodies.get(at) else {
                return Ok(false);
            };
            let signature = cx.signature();
            let acts = |other: GlobalId| match group.contains(&other) {
                true => found.contains(&other),
                false => signature.is_action(other),
            };
            let raised = runs_an_action(cx, &Env::empty(), &acts, body, 0)?.is_some();
            if raised {
                cx.signature_mut().set_action(id)?;
                found.insert(id);
                info.of_global_mut(id).ranks.action = next;
                next = next.saturating_add(1);
            }
            Ok(raised)
        },
    )
}

/// Which binders of a function type its own type calls through: for each
/// binder of `telescope`, whether a binder after it, or `result`, holds a call
/// whose callee is that binder (rule 6 of `lang.md` 1.3). A call of a field
/// of it is none: a field of class `ghost`, as `F.Output` of a machine, runs
/// nothing whatever the other fields hold. It reads the text of the type,
/// under each binder it crosses.
///
/// # Cost
///
/// One walk of the type of each binder after the first and of the result,
/// each part reached once for each way to reach it.
///
/// # Mirrors
///
/// `lus_kernel::action::called_through` reads the same of a type.
///
/// # Called by
///
/// `crate::check::usage::Walk::app`, `crate::check::usage::Walk::lam`,
/// `lus_elab::function::open_signature_of`.
pub fn called_through<'r>(
    cx: &Cx<'r>,
    telescope: lus_term::ids::TelescopeId,
    result: TermId,
) -> Result<Vec<bool>, CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut called = vec![false; binders.len()];
    let mut roots: Vec<(TermId, u32)> = binders
        .iter()
        .enumerate()
        .skip(1)
        .map(|(place, binder)| (binder.ty, u32::try_from(place).unwrap_or(u32::MAX)))
        .collect();
    roots.push((result, u32::try_from(binders.len()).unwrap_or(u32::MAX)));
    for (root, scope) in roots {
        // Each part with how many binders of its own it stands under.
        let mut todo = vec![(root, 0u32, 0u32)];
        while let Some((term, under, depth)) = todo.pop() {
            if depth >= MAX_DEPTH {
                return Err(CoreError::TooDeep);
            }
            let node = cx.store().term(term).ok_or(CoreError::BadId)?;
            if let Term::App(callee, _) = node
                && let Some(Term::Var(ix)) = cx.store().term(callee)
                && let Some(from_inside) = ix.0.checked_sub(under)
                && from_inside < scope
                && let Some(flag) = called.get_mut((scope - 1 - from_inside) as usize)
            {
                *flag = true;
            }
            for child in children(cx.store(), cx.signature(), node)?.iter() {
                todo.push((
                    child.term,
                    under.saturating_add(child.binders),
                    depth.saturating_add(1),
                ));
            }
        }
    }
    Ok(called)
}

/// Whether a function of this type is an action by its type alone: it runs
/// or is tracked, and a binder or the result is declared used once, through
/// every `Pi` of a curried type. A `ghost function` counts nothing and is none;
/// neither is what its type erases: a function whose result is a type,
/// whatever its binders are, and one that has no such binder. A type that
/// is no function type is the type of no call.
///
/// # Cost
///
/// Evaluates the type once with [`eval_at`], then one [`acts_by_type`], which
/// opens the binders of the type one by one. Does not walk any body.
///
/// # Called by
///
/// [`fill_actions`], `lus_elab::ctx::Ctx::declare_global`.
pub fn action_by_type<'r>(cx: &Cx<'r>, ty: TermId) -> Result<bool, CoreError> {
    let value = eval_at(cx, &Env::empty(), ty, 0)?;
    // The type is closed and is read inside a branch too: its binders are
    // opened past every local a branch defined (`lang.md` 2.6).
    acts_by_type(cx, cx.past_defs(), &|_| None, &value)
}

/// The same of a type that stands under variables: `depth` of them, each
/// with the type `outer` gives. It is how a call through a variable is
/// read, a parameter, a field of a key or a function value held at `ghost`:
/// the call is no term when the type of its callee is such a type,
/// whatever its head (rule 6 of `lang.md` 1.3). A binder or a result of
/// a class known to be `linear` counts as one declared `tracked` does: a type
/// known to be used once (rule 2).
///
/// # Cost
///
/// Opens the binders of each `Pi` of the type through a `Reading`, one
/// `crate::check::function_type::Reading::next` per `Pi` of a curried type, and asks `used_once` of the
/// type of each binder and of the result. It stops at the first binder used
/// once. The cost is the number of binders times the cost of classifying
/// each type; the type is cloned once.
///
/// # Mirrors
///
/// `lus_kernel::class::takes_or_gives_once` checks this again: a function type
/// takes or gives a value used once (`lang.md` 1.3).
/// `lus_kernel::class::takes_or_gives_once_in` checks this again: a function
/// type under variables takes or gives a value used once (`lang.md` 1.3).
///
/// # Called by
///
/// [`action_by_type`], [`callee_acts`], [`loop_acts_by_type`],
/// `crate::check::closed::Walk::app`, `lus_elab::hoist::acts_by_type`.
pub fn acts_by_type<'r>(
    cx: &Cx<'r>,
    depth: Lvl,
    outer: &dyn Fn(Lvl) -> Option<Value<'r>>,
    ty: &Value<'r>,
) -> Result<bool, CoreError> {
    let mut reading = Reading::new(depth, outer, *ty);
    let mut first = true;
    loop {
        match reading.next(cx)? {
            // A type that is no function type is the type of no call. The
            // result: a type gives no value to hold, and anything else is
            // held at the class it is known to have.
            Step::Done(value) => {
                if first || matches!(value, Value::Sort(..)) {
                    return Ok(false);
                }
                return Ok(reading.used_once(cx, Written::None, &value)?.is_some());
            }
            Step::Function {
                binders,
                open,
                class,
                ..
            } => {
                if class == PiClass::Zero {
                    return Ok(false);
                }
                // A function whose result is a type is erased whatever its
                // binders are (`lang.md` 1.2): it only mentions them, and
                // counts nothing.
                if class == PiClass::Computed && matches!(reading.result(cx)?, Value::Sort(..)) {
                    return Ok(false);
                }
                for (binder, open) in binders.iter().zip(open) {
                    if reading.used_once(cx, binder.written, &open.ty)?.is_some() {
                        return Ok(true);
                    }
                    reading.enter(open.ty);
                }
            }
        }
        first = false;
    }
}

/// Whether a call through this callee is no term by the type of the callee
/// (rule 6 of `lang.md` 1.3): the callee is a variable, or a field of one,
/// whose type the environment knows, and that type is a function type that
/// acts. A callee the environment knows no type of is not read.
///
/// # Cost
///
/// One [`path_type`], which reads the type of the variable and projects it
/// field by field, then one [`acts_by_type`] on that type.
///
/// # Mirrors
///
/// `lus_kernel::action::acts_through` checks this again: a call through a
/// parameter or field of a key whose type takes or gives a value used once
/// (`lang.md` 1.3).
///
/// # Called by
///
/// `crate::eval::call_gives_a_new_value`, [`Scan::call`].
pub fn callee_acts<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    callee: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let Some(ty) = path_type(cx, env, callee, rec)? else {
        return Ok(false);
    };
    acts_by_type(cx, env.level(), &|at| env.type_at(at).cloned(), &ty)
}

/// The type of a path, a variable or a field of one, when the environment
/// knows the type of the variable and the types carry every field.
pub(crate) fn path_type<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    path: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Value::Rigid(crate::value::Head::Var(level), spine) = path else {
        return Ok(None);
    };
    let Some(ty) = env.type_at(*level) else {
        return Ok(None);
    };
    let mut ty = *ty;
    let mut base = Value::var(*level);
    for elim in spine {
        let crate::value::Elim::Proj(field, name) = elim else {
            return Ok(None);
        };
        let Ok((_, field_ty)) = field_type_at(cx, &base, &ty, *field, rec) else {
            return Ok(None);
        };
        base = project_at(cx, base, *field, *name, rec)?;
        ty = field_ty;
    }
    Ok(Some(ty))
}

// ---- what a term runs --------------------------------------------------------

/// Where the first mention of an action stands in a position of the term
/// that runs (`children::running_parts`), in the order of the source, as
/// `ends::runtime_may_not_end_at` reads it. `acts` says which globals are
/// actions. The term stands under the variables of `env`; a loop is read
/// by its type there.
///
/// A mention in an erased position is only a mention (rule 6 of `lang.md`
/// 1.3): the value of a binding written `ghost`, an argument of a former, of a
/// decided hole, or for a binder of a global held at `ghost`. The binders of a
/// callee that is a variable or a function written in place are not read
/// here, and their arguments are read as ones that run. A call through a
/// variable, or a field of one, is a mention of an action when the type of
/// its callee acts: the binders the term brings carry their types for it.
///
/// # Cost
///
/// Walks the running parts of the term once, in written order, stopping at
/// the first mention. At each node it calls [`projected`], which follows a
/// chain of projections, and for a call through a variable it evaluates and
/// forces the callee and classifies its type. At each running part it calls
/// [`running_parts_under`], which allocates, and [`typed_under`], which
/// evaluates the type of each binder the part goes under: a `match` with `b`
/// branches evaluates and forces its scrutinee `b` times, once per branch.
/// A part found to hold a mention is then checked with [`erased_part`], which
/// asks the declared type of a global callee once and keeps the answer in the
/// signature. A global that is not an action is not unfolded here. Nothing
/// else is memoized.
///
/// Whole body per call: [`fill_actions`] calls it once per member per round,
/// and evaluation calls it once per binding that it asks
/// [`binds_a_new_value`] of and once per function body in
/// `crate::eval::code_in`, so a
/// block with `n` bindings walks each binding's value once, and a value
/// that holds a block holds the walk of that block as well.
///
/// # Mirrors
///
/// `lus_kernel::running::mentions` checks this again: what a term runs, so
/// whether it is an action (`lang.md` 1.3).
/// `lus_kernel::action::loop_acts_at` checks this again: a loop is an action
/// when its type or its body says so (`lang.md` 2.14).
///
/// # Called by
///
/// [`fill_actions`], `crate::eval::call_gives_a_new_value`,
/// `crate::eval::code_in`.
pub fn runs_an_action<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    acts: &dyn Fn(GlobalId) -> bool,
    term: TermId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let store = cx.store();
    let node = store.term(term).ok_or(CoreError::BadId)?;
    // A field read off a closed value is the term the value holds there,
    // where it is read: `ops.run`, with `ops = .Ops(run = boxed)`, mentions
    // `boxed` (rule 6 of `lang.md` 1.3, read where it reduces as 3.1 reads a
    // closed call). A name held in a field that nothing projects runs
    // nothing.
    // The term held is the body of a global, which stands under no variable.
    if let Some(held) = projected(store, cx.signature(), term, next)? {
        return Ok(runs_an_action(cx, &Env::empty(), acts, held, next)?
            .map(|_| store.origin(term).unwrap_or(Origin::CHECKER)));
    }
    let here = match node {
        Term::Global(id, ..) => acts(id),
        // A form that makes or takes a token is an action where it stands:
        // the cell of a local, its end, a cut and a mend (`lang.md` 2.10).
        // The address of a field is an addition, and a term.
        Term::Form(id) => store.form(id).ok_or(CoreError::BadId)?.acts(),
        Term::Fix(id) => loop_acts_by_type(cx, env, &|at| env.type_at(at).cloned(), id)?,
        // A call through a parameter or a field of one is a mention of an
        // action when the type of its callee takes or gives a value used
        // once (rule 6 of `lang.md` 1.3). A value of a type of class `ghost`, an
        // erased or a tracked function, is held at `ghost`: nothing runs
        // through it, and the call is no mention.
        Term::App(fun, _) if matches!(store.term(fun), Some(Term::Var(_) | Term::Proj(..))) => {
            let callee = force_at(cx, eval_at(cx, env, fun, next)?, next)?;
            match path_type(cx, env, &callee, next)? {
                Some(ty) => {
                    let lookup = |at: Lvl| env.type_at(at).cloned();
                    let locals = class::Locals::Lookup(env.level(), &lookup);
                    class_of(cx, locals, &ty)? != Class4::Zero
                        && acts_by_type(cx, env.level(), &lookup, &ty)?
                }
                None => false,
            }
        }
        _ => false,
    };
    if here {
        return Ok(Some(store.origin(term).ok_or(CoreError::BadId)?));
    }
    for (at, (part, held, binders)) in running_parts_under(store, cx.signature(), node)?
        .into_iter()
        .enumerate()
    {
        // A field that is the bare name of a definition is held, not run:
        // an instance of a trait is a value form, and no action (`lang.md`
        // 2.15 and 4.7).
        if held && matches!(store.term(part), Some(Term::Global(..))) {
            continue;
        }
        let inner = typed_under(cx, env, node, at, binders, next)?;
        let Some(origin) = runs_an_action(cx, &inner, acts, part, next)? else {
            continue;
        };
        // The type of a callee is read only where an argument mentions an
        // action.
        if erased_part(cx, node, at)? {
            continue;
        }
        return Ok(Some(origin));
    }
    Ok(None)
}

/// Whether the part at `at` of those `running_parts_under` gives of `node` stands
/// in an erased position (`lang.md` 1.1): the value of a binding written
/// `ghost`, an argument of a former or of a decided hole, or an argument for a
/// binder of a global held at `ghost`. A call gives its callee first, and then
/// its arguments; a binding gives its value first.
///
/// # Cost
///
/// Constant for a binding or a call whose callee is not a global. For a
/// global callee it reads the declared type once, with [`erased_arguments`],
/// and keeps the flags in the signature, so each later call of the same
/// global is a lookup. A walk that calls it for each part of each node asks
/// the same global many times, and pays for it once.
///
/// # Called by
///
/// [`runs_an_action`], [`crate::check::order::check_global`].
pub(crate) fn erased_part<'r>(cx: &Cx<'r>, node: Term, at: usize) -> Result<bool, CoreError> {
    let store = cx.store();
    match node {
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            Ok(at == 0 && data.written == Written::Ghost)
        }
        Term::App(fun, _) => {
            let Some(arg) = at.checked_sub(1) else {
                return Ok(false);
            };
            match store.term(fun).ok_or(CoreError::BadId)? {
                // The binders of a former are erased (`lang.md` 2.3), and a
                // decided hole stands for a proof.
                Term::TypeCon(..) | Term::Decided(_) => Ok(true),
                // The answer reads the declared type alone, so it is kept
                // for the next call of the same global.
                Term::Global(id, ..) => {
                    if cx.signature().erased_binders(id).is_none() {
                        let (found, reads) =
                            lus_term::read_set::capture(|| erased_arguments(cx, id));
                        cx.signature().keep_erased_binders(id, found?, reads);
                    }
                    let flags = cx.signature().erased_binders(id).unwrap_or_default();
                    Ok(flags.get(arg).copied().unwrap_or(false))
                }
                _ => Ok(false),
            }
        }
        _ => Ok(false),
    }
}

/// Which binders of the first `Pi` of the type of the global `id` hold their
/// argument at `ghost` (`lang.md` 1.2): every binder of a function that its
/// type erases, one declared of class `ghost`, and in a tracked function one
/// declared `free`, which it holds at `ghost` as a value held `tracked` holds such
/// a field.
fn erased_arguments<'r>(cx: &Cx<'r>, id: GlobalId) -> Result<Vec<bool>, CoreError> {
    let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
    let erased = erased_by_type(cx, decl.ty)?;
    let value = eval_at(cx, &Env::empty(), decl.ty, 0)?;
    let mut reading = Reading::closed(cx.past_defs(), value);
    let Step::Function {
        binders,
        open,
        class,
        ..
    } = reading.next(cx)?
    else {
        return Ok(Vec::new());
    };
    if erased || class == PiClass::Zero {
        return Ok(vec![true; binders.len()]);
    }
    let mut found = Vec::with_capacity(binders.len());
    for (binder, open) in binders.iter().zip(open) {
        let declared = match binder.written {
            Written::Ghost => Class::Zero,
            Written::Once => Class::One,
            Written::Tracked => Class::Tracked,
            Written::None => reading.class_of(cx, &open.ty)?.counts_as(),
        };
        let held = match class {
            PiClass::Tracked => held_in(Class::Tracked, declared),
            PiClass::Computed | PiClass::Zero => declared,
        };
        found.push(held == Class::Zero);
        reading.enter(open.ty);
    }
    Ok(found)
}

/// For each binder of a global, whether its signature holds it in the
/// program, at class `linear` or `free`, read as [`erased_arguments`] reads
/// it: a binder whose type is a bare `T: Type` counts as `linear`. A key is
/// not, since a key is erased at the call (`lang.md` 2.15).
///
/// # Called by
///
/// [`crate::check::held`].
pub(crate) fn in_program_arguments<'r>(cx: &Cx<'r>, id: GlobalId) -> Result<Vec<bool>, CoreError> {
    let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
    let value = eval_at(cx, &Env::empty(), decl.ty, 0)?;
    let mut reading = Reading::closed(cx.past_defs(), value);
    let Step::Function {
        binders,
        open,
        class,
        ..
    } = reading.next(cx)?
    else {
        return Ok(Vec::new());
    };
    let mut found = Vec::with_capacity(binders.len());
    for (binder, open) in binders.iter().zip(open) {
        let declared = match binder.written {
            Written::Ghost => Class::Zero,
            Written::Once => Class::One,
            Written::Tracked => Class::Tracked,
            Written::None => reading.class_of(cx, &open.ty)?.counts_as(),
        };
        let held = match class {
            PiClass::Tracked => held_in(Class::Tracked, declared),
            PiClass::Computed => declared,
            PiClass::Zero => Class::Zero,
        };
        found.push(!binder.key && matches!(held, Class::One | Class::Many));
        reading.enter(open.ty);
    }
    Ok(found)
}

/// The term a projection of a closed value holds in its field: the value is
/// a global with a body, or a projection of one, and the body is a
/// constructor or a tuple written out. `None` for any other term, and for
/// a value whose field is not written out there.
fn projected(
    store: &TermStore,
    signature: &Signature,
    term: TermId,
    rec: u32,
) -> Result<Option<TermId>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let Some(Term::Proj(base, field, _)) = store.term(term) else {
        return Ok(None);
    };
    let value = match store.term(base).ok_or(CoreError::BadId)? {
        Term::Global(id, ..) => {
            let decl = signature.global(id).ok_or(CoreError::BadId)?;
            match (decl.kind, decl.body()) {
                (GlobalKind::Def, Some(body)) if !signature.is_action(id) => body,
                _ => return Ok(None),
            }
        }
        Term::Proj(..) => match projected(store, signature, base, rec.saturating_add(1))? {
            Some(held) => held,
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    let mut value = value;
    // What a `constant` stands for is its value form.
    while let Some(Term::Const(_, computed)) = store.term(value) {
        value = computed;
    }
    let fields = match store.term(value).ok_or(CoreError::BadId)? {
        Term::Tuple(_, fields) => store.terms(fields).to_vec(),
        Term::App(head, args) => {
            let Some(Term::Ctor(ctor, ..)) = store.term(head) else {
                return Ok(None);
            };
            let decl = signature.ctor(ctor).ok_or(CoreError::BadId)?;
            let owner = signature.type_con(decl.type_con).ok_or(CoreError::BadId)?;
            let params = store.telescope_len(owner.own_params) as usize;
            store.terms(args).iter().skip(params).copied().collect()
        }
        _ => return Ok(None),
    };
    Ok(fields.get(field as usize).copied())
}

/// Whether a `Fix` is a loop that is an action by its type where it
/// stands, under the variables of `env`, whose types `outer` gives. A loop
/// is a function called where it is written (`lang.md` 2.14): its states are
/// the binders of that function and the value of the loop is its result,
/// so it takes or gives a value used once as a function of that type does
/// (rule 6 of `lang.md` 1.3). A loop of no state is read the same way, by
/// its result. A local function is a value where it is written, and its
/// call is read by its type where it is called.
///
/// # Mirrors
///
/// `lus_kernel::action::loop_acts_by_type` checks this again: a loop read as a
/// function type that takes or gives a value used once (`lang.md` 2.14).
fn loop_acts_by_type<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    outer: &dyn Fn(Lvl) -> Option<Value<'r>>,
    id: FixId,
) -> Result<bool, CoreError> {
    let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
    if data.kind != FixKind::Loop {
        return Ok(false);
    }
    let closure = Closure {
        env: *env,
        telescope: data.telescope,
        body: data.result,
    };
    acts_by_type(
        cx,
        env.level(),
        outer,
        &Value::Pi(closure, PiClass::Computed),
    )
}

/// The parts of a node that run (`children::running_parts`), each with how
/// many binders past the node it stands under: the body of a function under
/// its binders, the body of a `Let` under one, a branch under its fields and
/// its hypotheses, and the body of a `Fix` under its binders and the
/// function itself (`term.rs`).
///
/// # Cost
///
/// Reads the one node and returns a new vector, one entry per running part.
/// A `match` reads the fields of each branch with [`branch_fields`]; every
/// other node is read by [`running_parts`]. Does not walk below the node.
///
/// # Called by
///
/// [`runs_an_action`], [`crate::check::order::check_global`].
pub(crate) fn running_parts_under(
    store: &TermStore,
    signature: &Signature,
    node: Term,
) -> Result<Vec<(TermId, bool, u32)>, CoreError> {
    Ok(match node {
        Term::Lam(telescope, body) => vec![(body, false, store.telescope_len(telescope))],
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            vec![(data.value, false, 0), (data.body, false, 1)]
        }
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            // A `match` on an address runs the address, and its scrutinee is
            // the erased value in the cell (`lang.md` 2.6).
            let mut parts = match data.place {
                Some(place) => vec![(place.at, false, 0)],
                None => vec![(data.scrutinee, false, 0)],
            };
            for branch in store.branches(data.branches) {
                let fields = branch_fields(store, signature, branch)?;
                let under = fields.saturating_add(store.telescope_len(branch.hypotheses));
                parts.push((branch.body, false, under));
            }
            parts.extend(data.default.map(|body| (body, false, 0)));
            parts
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            let under = store.telescope_len(data.telescope).saturating_add(1);
            vec![(data.body, false, under)]
        }
        _ => running_parts(store, signature, node)?
            .into_iter()
            .map(|(part, held)| (part, held, 0))
            .collect(),
    })
}

/// The environment of the part at `at` of those `running_parts_under` gives
/// of `node`, with its `count` binders, each a variable that stands for
/// itself. A binder gets its type where the term says it, so that a call
/// through it is read by that type: a binder of a function or of a `Fix`,
/// a binding, and a field of a branch whose scrutinee is a path of a known
/// type. The function a `Fix` is gets its own function type. Any other
/// binder, a hypothesis of a branch among them, has none.
pub(crate) fn typed_under<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    node: Term,
    at: usize,
    count: u32,
    rec: u32,
) -> Result<Env<'r>, CoreError> {
    let store = cx.store();
    let inner = match node {
        Term::Lam(telescope, _) => typed_telescope(cx, env, env, telescope, rec)?.0,
        Term::Let(id) if at == 1 => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            let ty = eval_at(cx, env, data.ty, rec)?;
            env.push_typed(cx.region(), Value::var(env.level()), ty)
        }
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            match at
                .checked_sub(1)
                .and_then(|branch| store.branches(data.branches).get(branch).copied())
            {
                // The hypotheses after the fields have no type here.
                Some(branch) => {
                    let fields = branch_typed(cx, env, data.scrutinee, branch.ctor, rec)?;
                    let typed = fields.len().saturating_sub(env.len());
                    fresh_under(cx.region(), &fields, count.saturating_sub(typed))
                }
                None => *env,
            }
        }
        // A call of the function itself is read where the function is
        // called, by the type of the name it is bound to: its body runs
        // only there.
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            let inner = typed_telescope(cx, env, env, data.telescope, rec)?.0;
            fresh_under(cx.region(), &inner, 1)
        }
        _ => *env,
    };
    // A term the checker built may bind what the reading above does not
    // know: those binders have no type.
    Ok(match inner.len().checked_sub(env.len()) {
        Some(pushed) if pushed == count => inner,
        _ => fresh_under(cx.region(), env, count),
    })
}

/// `env` with the binders of a telescope, each a variable of its type.
/// Their types are read in `types`, which stands for `env` or for the
/// binders a type declares them under, and which gains each variable too.
/// Gives both.
fn typed_telescope<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    types: &Env<'r>,
    telescope: lus_term::ids::TelescopeId,
    rec: u32,
) -> Result<(Env<'r>, Env<'r>), CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let (mut inner, mut types) = (*env, *types);
    for binder in &binders {
        let ty = eval_at(cx, &types, binder.ty, rec)?;
        let var = Value::var(inner.level());
        inner = inner.push_typed(cx.region(), var, ty);
        types = types.push(cx.region(), var);
    }
    Ok((inner, types))
}

/// `env` with the fields of a branch, each a variable of the type its
/// constructor declares at the type of the scrutinee, when the scrutinee
/// is a path whose type is known. Otherwise `env` itself.
fn branch_typed<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    scrutinee: TermId,
    ctor: Option<lus_term::ids::CtorId>,
    rec: u32,
) -> Result<Env<'r>, CoreError> {
    let value = force_at(cx, eval_at(cx, env, scrutinee, rec)?, rec)?;
    let Some(ty) = path_type(cx, env, &value, rec)? else {
        return Ok(*env);
    };
    let signature = cx.signature();
    match (force_at(cx, ty, rec)?, ctor) {
        // The fields of a constructor stand under the parameters of its
        // type, which the type of the scrutinee holds first.
        (Value::TypeCon(id, args, levels), Some(ctor)) => {
            let owner = signature.type_con(id).ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(owner.own_params) as usize;
            let decl = signature.ctor(ctor).ok_or(CoreError::BadId)?;
            let Some(given) = args.get(..params) else {
                return Ok(*env);
            };
            let types =
                crate::eval::former_env(cx, id, levels).extend(cx.region(), given.iter().cloned());
            Ok(typed_telescope(cx, env, &types, decl.own_fields, rec)?.0)
        }
        (Value::TupleTy(closure, _), None) => {
            Ok(typed_telescope(cx, env, &closure.env, closure.telescope, rec)?.0)
        }
        _ => Ok(*env),
    }
}

/// The environment with `count` more variables that stand for themselves.
fn fresh_under<'r>(region: &'r Region, env: &Env<'r>, count: u32) -> Env<'r> {
    let mut inner = *env;
    for _ in 0..count {
        inner = inner.push(region, Value::var(inner.level()));
    }
    inner
}

// ---- a binding with no definition ----------------------------------------------

/// Whether the value of a binding gives a new value: it is a call that is no
/// term, or it runs an action on its way (`lang.md` 2.7 and rule 6 of 1.3).
/// Such a binding has no definition, so nothing unfolds its name, and two
/// calls with equal arguments are two values. The value stands under the
/// binders of `locals`. It is evaluation's own test, asked where a pass
/// brings the binding into scope.
///
/// # Cost
///
/// One [`gives_a_new_value`], which evaluates the value and walks it with
/// [`runs_an_action`]. Every caller asks it of each binding, once, as the
/// binding comes into scope.
///
/// # Called by
///
/// [`crate::check::typing::push_let`], `crate::check::usage::Walk::binding`,
/// `crate::check::closed::Walk::visit`.
pub fn binds_a_new_value<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    value: TermId,
    rec: u32,
) -> Result<bool, CoreError> {
    gives_a_new_value(cx, locals.env(), value, rec)
}

/// Whether a type is a function type that runs: a value of it is a code
/// address (`lang.md` 2.5).
fn runs<'r>(
    cx: &Cx<'r>,
    locals: class::Locals<'_, 'r>,
    ty: Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let forced = force_at(cx, ty, rec)?;
    if !matches!(forced, Value::Pi(..)) {
        return Ok(false);
    }
    Ok(class_of(cx, locals, &forced)? == Class4::Many)
}

// ---- a call in an erased position ----------------------------------------------

/// A call that is no term, found where none may stand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NoTerm {
    /// Where the call stands.
    pub origin: Origin,
    /// The global it calls, when its callee is one.
    pub callee: Option<GlobalId>,
}

/// The first call that is no term in a term that stands in an erased
/// position: a type, an argument for a binder held at `ghost`, the value of a
/// binding written `ghost`, the body of an erased function (LUS4021). The term
/// stands under the binders of `locals`.
///
/// A function value that is not known is one a variable of the program
/// holds (`lang.md` 2.15), which `Cx::in_program` says of the binders of
/// `locals`. A variable held at `ghost` only mentions a function, as the `f` of
/// `congruence` does; so does every binder the term brings itself, which an
/// erased position holds at `ghost`. A call through such a variable, and a call
/// that is given one, is a term here.
///
/// # Cost
///
/// Walks the term once with [`Scan::term`], in written order, stopping at the
/// first hit, and reading each node's parts with [`children`]. A call
/// evaluates its callee with [`eval_at`] and asks [`code_given_written`] of a
/// global, or [`callee_acts`] and [`Scan::through_unknown`] of a path; a binding
/// evaluates its type and its value. A call nested in the arguments of
/// another is judged once for each, and each call hands its arguments to
/// [`code_given_written`], whose cost depends on what it reads of them.
/// `crate::check::erased::action_in_erased` asks it once for the body of each
/// erased definition.
///
/// # Called by
///
/// `crate::check::erased::action_in_erased`.
pub fn call_in_erased<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    term: TermId,
    rec: u32,
) -> Result<Option<NoTerm>, CoreError> {
    call_in_erased_past(cx, locals, term, rec, &|_| false)
}

/// [`call_in_erased`], with the parts `quiet` says yes of left unwalked: a
/// part the caller knows holds no node where [`may_be_no_term_at`] says yes.
///
/// # Cost
///
/// That of [`call_in_erased`] over the parts walked, and one question to
/// `quiet` at each part met. `crate::check::usage::Walk::position_at` asks it
/// for each erased position that may hold such a call, so a term that holds
/// erased positions nested in one another is walked once for each, but only
/// down to the parts that may hold one.
///
/// # Called by
///
/// `crate::check::usage::Walk::position_at`.
pub(crate) fn call_in_erased_past<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    term: TermId,
    rec: u32,
    quiet: &dyn Fn(TermId) -> bool,
) -> Result<Option<NoTerm>, CoreError> {
    let mut scan = Scan {
        cx,
        outer: locals,
        inner: 0,
        env: *locals.env(),
        quiet,
    };
    scan.term(term, rec)
}

/// Whether [`call_in_erased`] may find a call that is no term at this node: a
/// call of an action, or of a global that may be given code, or a call
/// through a path; a form of memory that acts; a `Fix`. A term none of whose
/// nodes is one, reached through its children, holds no such call, whatever
/// binders it stands under and whatever they hold.
///
/// # Cost
///
/// It reads the node, and the head of a call or the form. A call of a global
/// asks [`may_be_given_code`], which reads its declared type the first time
/// the run asks of it.
///
/// # Called by
///
/// `crate::check::usage::Walk::inside`.
pub(crate) fn may_be_no_term_at(cx: &Cx<'_>, node: Term, rec: u32) -> Result<bool, CoreError> {
    let store = cx.store();
    Ok(match node {
        Term::App(fun, _) => match store.term(fun).ok_or(CoreError::BadId)? {
            Term::Global(id, ..) => cx.signature().is_action(id) || may_be_given_code(cx, id, rec)?,
            Term::Var(_) | Term::Proj(..) => true,
            _ => false,
        },
        Term::Form(id) => store.form(id).ok_or(CoreError::BadId)?.acts(),
        Term::Fix(_) => true,
        _ => false,
    })
}

/// The walk of [`call_in_erased`].
struct Scan<'a, 'r> {
    cx: &'a Cx<'r>,
    /// The binders the term stands under.
    outer: &'a Locals<'r>,
    /// How many binders the walk has gone under.
    inner: u32,
    /// What every binder in scope stands for.
    env: Env<'r>,
    /// Whether a term is known to hold no node where [`may_be_no_term_at`]
    /// says yes, so nothing in it is found.
    quiet: &'a dyn Fn(TermId) -> bool,
}

impl<'r> Scan<'_, 'r> {
    /// The level the next binder takes.
    fn level(&self) -> Lvl {
        Lvl(self.outer.depth().0.saturating_add(self.inner))
    }

    /// Goes under one binder that stands for itself.
    fn push(&mut self) {
        self.env = self.env.push(self.cx.region(), Value::var(self.level()));
        self.inner = self.inner.saturating_add(1);
    }

    /// Leaves the binders past `inner`, with the environment that stood
    /// there.
    fn leave(&mut self, inner: u32, env: Env<'r>) {
        self.inner = inner;
        self.env = env;
    }

    /// Whether the variable at a level holds a function the program does
    /// not know: a binder of the scope the term stands in that is a
    /// variable of the program.
    fn holds_unknown(&self, level: Lvl) -> bool {
        level.0 < self.outer.depth().0 && self.cx.in_program(level)
    }

    fn term(&mut self, term: TermId, rec: u32) -> Result<Option<NoTerm>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if (self.quiet)(term) {
            return Ok(None);
        }
        let next = rec.saturating_add(1);
        let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        match node {
            Term::App(fun, args) => {
                if let Some(found) = self.call(term, fun, args, next)? {
                    return Ok(Some(found));
                }
            }
            Term::Let(id) => {
                let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
                for part in [data.ty, data.value] {
                    if let Some(found) = self.term(part, next)? {
                        return Ok(Some(found));
                    }
                }
                let (inner, env) = (self.inner, self.env);
                // The binding is transparent here: its value is what the
                // name stands for.
                let value = eval_at(self.cx, &self.env, data.value, next)?;
                self.env = self.env.push(self.cx.region(), value);
                self.inner = self.inner.saturating_add(1);
                let found = self.term(data.body, next);
                self.leave(inner, env);
                return found;
            }
            Term::Form(id) => {
                let form = self.cx.store().form(id).ok_or(CoreError::BadId)?;
                if form.acts() {
                    let origin = self.cx.store().origin(term).ok_or(CoreError::BadId)?;
                    return Ok(Some(NoTerm {
                        origin,
                        callee: None,
                    }));
                }
            }
            // The binders of a function stand for themselves, each at the
            // type it is declared, so a call through one, or through a field
            // of one, is read by its type (rule 6 of `lang.md` 1.3). The
            // default of a binder is not read, as below.
            Term::Lam(telescope, body) => {
                let binders = self
                    .cx
                    .store()
                    .telescope(telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let (inner, env) = (self.inner, self.env);
                let found = self.under_typed(&binders, body, next);
                self.leave(inner, env);
                return found;
            }
            // A loop is called where it is written (`lang.md` 2.14): one
            // that takes or gives a value used once is a call that is no
            // term.
            Term::Fix(id) => {
                let outer = self.outer;
                let env = &self.env;
                let lookup = |at: Lvl| env.type_at(at).or_else(|| outer.ty(at)).cloned();
                if loop_acts_by_type(self.cx, env, &lookup, id)? {
                    let origin = self.cx.store().origin(term).ok_or(CoreError::BadId)?;
                    return Ok(Some(NoTerm {
                        origin,
                        callee: None,
                    }));
                }
            }
            _ => {}
        }
        // Every binder a node brings stands for itself. The default of a
        // binder is not read: it stands at a call that leaves the binder
        // out, and is read there.
        let (inner, env) = (self.inner, self.env);
        for child in children(self.cx.store(), self.cx.signature(), node)? {
            if child.default {
                continue;
            }
            for _ in 0..child.binders {
                self.push();
            }
            let found = self.term(child.term, next);
            self.leave(inner, env);
            if let Some(found) = found? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// The types of `binders`, then `body` under them, each binder a
    /// variable of the type it is declared.
    fn under_typed(
        &mut self,
        binders: &[lus_term::term::Binder],
        body: TermId,
        rec: u32,
    ) -> Result<Option<NoTerm>, CoreError> {
        for binder in binders {
            if let Some(found) = self.term(binder.ty, rec)? {
                return Ok(Some(found));
            }
            let ty = eval_at(self.cx, &self.env, binder.ty, rec)?;
            self.env = self
                .env
                .push_typed(self.cx.region(), Value::var(self.level()), ty);
            self.inner = self.inner.saturating_add(1);
        }
        self.term(body, rec)
    }

    /// Whether one call is no term.
    fn call(
        &mut self,
        term: TermId,
        fun: TermId,
        args: Range<TermId>,
        rec: u32,
    ) -> Result<Option<NoTerm>, CoreError> {
        let origin = self.cx.store().origin(term).ok_or(CoreError::BadId)?;
        match self.cx.store().term(fun).ok_or(CoreError::BadId)? {
            Term::Global(id, ..) => {
                let found = Some(NoTerm {
                    origin,
                    callee: Some(id),
                });
                if self.cx.signature().is_action(id) {
                    return Ok(found);
                }
                let args = self.cx.store().terms(args).to_vec();
                let code = code_given_written(self.cx, id, &self.env, &args, rec)?;
                Ok(match code {
                    Code::Closed => None,
                    Code::Action | Code::Open => found,
                })
            }
            Term::Var(_) | Term::Proj(..) => {
                let found = Some(NoTerm {
                    origin,
                    callee: None,
                });
                // A field of an instance is the definition it holds there.
                let callee = eval_at(self.cx, &self.env, fun, rec)?;
                if let Some(id) = crate::eval::callee_global(self.cx, callee, rec)? {
                    let found = Some(NoTerm {
                        origin,
                        callee: Some(id),
                    });
                    if self.cx.signature().is_action(id) {
                        return Ok(found);
                    }
                    let args = self.cx.store().terms(args).to_vec();
                    let code = code_given_written(self.cx, id, &self.env, &args, rec)?;
                    return Ok(match code {
                        Code::Closed => None,
                        Code::Action | Code::Open => found,
                    });
                }
                // By the type of the callee, whatever holds it.
                let callee = force_at(self.cx, callee, rec)?;
                if callee_acts(self.cx, &self.env, &callee, rec)? {
                    return Ok(found);
                }
                match self.through_unknown(fun, rec)? {
                    true => Ok(found),
                    false => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    /// Whether a callee that is a path is a function value that is not
    /// known, of a function type that runs.
    fn through_unknown(&mut self, fun: TermId, rec: u32) -> Result<bool, CoreError> {
        // The fields of the path, the innermost first, and the variable it
        // stands on.
        let mut fields = Vec::new();
        let mut current = fun;
        let ix = loop {
            match self.cx.store().term(current).ok_or(CoreError::BadId)? {
                Term::Var(ix) => break ix,
                Term::Proj(base, field, _) => {
                    fields.push(field);
                    current = base;
                }
                _ => return Ok(false),
            }
            if fields.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
        };
        let level = Lvl::of_index(self.level(), ix).ok_or(CoreError::BadId)?;
        if !self.holds_unknown(level) {
            return Ok(false);
        }
        let Some(mut ty) = self.outer.ty(level).cloned() else {
            return Ok(false);
        };
        let mut value = Value::var(level);
        for field in fields.into_iter().rev() {
            // A path the types do not carry is no call this walk reads.
            let Ok((_, field_ty)) = field_type_at(self.cx, &value, &ty, field, rec) else {
                return Ok(false);
            };
            value = project_at(self.cx, value, field, Name(0), rec)?;
            ty = field_ty;
        }
        let lookup = |level: Lvl| self.outer.ty(level).cloned();
        let seen = class::Locals::Lookup(self.outer.depth(), &lookup);
        runs(self.cx, seen, ty, rec)
    }
}
