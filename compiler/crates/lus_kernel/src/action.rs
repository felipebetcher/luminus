//! Actions (rule 6 of `lang.md` 1.3). A definition is an action when it runs
//! or is tracked and takes or gives a value used once, or when its body calls
//! an action or binds a local with an address (2.10). A body calls an action
//! when it mentions one in a position that runs or is tracked, or calls
//! there through a function value of a type that takes or gives a value
//! used once, not held at `ghost`: a parameter, a field of a key. Typing, which
//! knows the types of the locals, finds such calls ([`acts_through`]). A
//! call of an action is no term: it never reduces, and what it gives is a new value that only
//! its result type speaks of. The signature carries
//! the table of actions, since evaluation reads it; the table is checked
//! here, entry by entry, as the table of what may not end is.
//!
//! A call is a term only when its callee is no action and every argument
//! that holds a code address is closed and holds no action. Typing asks here
//! which calls are terms, and refuses the others where no code is.

use lus_term::store::Terms;
use std::collections::BTreeSet;

use lus_term::check::Kind;
use lus_term::ids::{Class, FixId, GlobalId, Ix, Lvl, Origin, TelescopeId, TermId};
use lus_term::term::{FixKind, Form, PiClass, Term};

use crate::eval::{binder_type, binders, eval, whnf};
use crate::fx::FxSet;
use crate::tables::{self, Reason, Table};
use crate::typing::{self, Closedness, Context, Position};
use crate::value::{Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class, ending, forms, running};

/// Checks the entry of the global `id` in the table of actions
/// (`Why::Actions`), as a least table ([`tables::check_least`]): its own
/// reasons are its type, a local with an address its body binds, a loop that
/// acts which it runs, and a call through a value its typing found; and it
/// rests on each global its body calls where it runs. So a cycle of
/// definitions that call each other is a cycle of actions only when one of
/// them has a reason of its own, and the checker's ranks say which.
///
/// # Cost
///
/// For `id` alone: one evaluation of its type and one reading of its class,
/// then [`running::mentions`] twice and [`binds_cell_in`] once over its body,
/// unless a reason of its own settles it first. Then one read of the table
/// for each global it calls. A cycle of `m` members costs the `m` bodies
/// once each.
///
/// # Invariants
///
/// Sets `kernel.global` to `id`. Never writes the table of actions: it only
/// checks the entry the signature holds.
///
/// # Mirrors
///
/// `lus_core::check::action::fill_actions`, the table of actions of rule 6 of
/// `lang.md` 1.3.
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_action<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cycles: &ending::Cycles,
    id: GlobalId,
) -> Result<(), Refusal> {
    kernel.global = id;
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let place = decl.body().unwrap_or(decl.ty);
    let origin = kernel.store.origin(place).unwrap_or(Origin::CHECKER);
    let reasons = reasons_of(kernel, id, origin)?;
    match tables::check_least(kernel, cycles, Table::Action, id, &reasons) {
        Ok(()) => Ok(()),
        Err(_) => Err(kernel.refuse_at(place, Why::Actions(id))),
    }
}

/// The reasons rule 6 of `lang.md` 1.3 gives the entry of `id` in the table
/// of actions, its own first, each at `origin`.
fn reasons_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    origin: Origin,
) -> Result<Vec<Reason>, Refusal> {
    // A function the checker runs is computed at every call, and the call
    // stands for the value form it gives: only its type can make it an
    // action (`lang.md` 1.3, 2.15).
    if kernel.signature.runs_in_checker(id) {
        let own = acts_by_type(kernel, id)?;
        return Ok(own.then(|| Reason::own(origin)).into_iter().collect());
    }
    let own = acts_by_type(kernel, id)?
        || binds_cell(kernel, id)?
        || runs_loop_that_acts(kernel, id)?
        || kernel.calls_through_once.contains(&id);
    if own {
        return Ok(vec![Reason::own(origin)]);
    }
    Ok(called_by(kernel, id)?
        .into_iter()
        .map(|callee| Reason::through(Table::Action, callee, origin))
        .collect())
}

/// True when the type of the global `id` makes it an action: it runs or is
/// tracked, and a binder or its result is declared of a type known to be
/// used once (rule 6 of `lang.md` 1.3). A declared function is an action
/// by its type alone.
fn acts_by_type<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<bool, Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let ty = eval(kernel, &Env::new(), decl.ty)?;
    if kind_of(kernel, id, &ty)? == Kind::Erased {
        return Ok(false);
    }
    class::takes_or_gives_once(kernel, &ty)
}

/// True when a value given to a key, the term `term` among the locals of
/// `cx`, holds an action its type does not show: a code address of a
/// function that is an action, though its type takes and gives nothing used
/// once (rule 6 of `lang.md` 1.3, 2.15). A key is a closed value inside the
/// body, and a call through it a term there, which such an action is not.
/// What the term holds is read where it is written: a name of a definition
/// that is an action, the fields of a constructor or a tuple, the value of
/// a definition that is no function, and a lambda that runs an action. An
/// action its own type shows hides nothing, a name or a lambda that takes
/// or gives a value used once, and neither does a lambda of class `ghost`,
/// which runs nothing. A local hides nothing: a key of the caller, or a
/// binder its own function's type calls through, holds no action by what
/// its callers gave it.
///
/// # Cost
///
/// One walk of the term, each part read once; the body of a global that is
/// no function is read once, and a lambda is read by one [`holds_action`]
/// and, where that holds, one typing of the lambda.
///
/// # Mirrors
///
/// `lus_core::eval::hides_action`, which reads the same of the value given.
///
/// # Called by
///
/// `crate::typing::app_type`.
pub(crate) fn hides_action<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let mut todo = vec![term];
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(node) = store.term(at) else {
            return Ok(true);
        };
        match node {
            Term::Global(id, ..) => {
                if kernel.is_action(id) {
                    if !acts_by_type(kernel, id)? {
                        return Ok(true);
                    }
                    continue;
                }
                // A definition that is no function is read by what it holds:
                // the record of an instance holds the names of its fields.
                if let Some(body) = kernel.signature.global(id).and_then(|decl| decl.body())
                    && !matches!(store.term(body), Some(Term::Lam(..) | Term::Fix(_)))
                {
                    todo.push(body);
                }
            }
            Term::App(head, args) if matches!(store.term(head), Some(Term::Ctor(..))) => {
                todo.extend(store.terms(args).iter().copied());
            }
            Term::Tuple(_, fields) => todo.extend(store.terms(fields).iter().copied()),
            // A lambda is typed only when it holds an action: a family of
            // types, as `Send` of a driver, is typed at the top level alone.
            Term::Lam(..) => {
                if !holds_action(kernel, cx, at)? {
                    continue;
                }
                let ty = crate::typing::type_of(kernel, cx, at)?;
                if class::class_of(kernel, cx, &ty)? != class::Class4::Zero
                    && !class::takes_or_gives_once_in(kernel, cx, &ty)?
                {
                    return Ok(true);
                }
            }
            _ => {}
        }
    }
    Ok(false)
}

/// The kind of the global `id` of type `ty` (`lang.md` 1.2, 2.8): what may
/// not end runs, a definition written `ghost T` is erased, and any other is as
/// its type says. Where the type leaves it open, the table of kinds says it.
///
/// # Cost
///
/// Constant time when the table of what may not end or the ghost flag decides.
/// Otherwise one [`class::kind_by_type`] on `ty`, which opens the binders of
/// the function type and reads the class of each, so linear in the binders of
/// the type and the size of the types it reads. No cache: every call repeats
/// it.
///
/// # Invariants
///
/// Reads `kernel.info`, which holds the kinds the earlier checks wrote; the
/// entry of `id` is not read until the type leaves the kind open.
///
/// # Mirrors
///
/// `lus_core::check::erased::by_type`, the kind of a definition by its type,
/// `lang.md` 1.2 and 2.8.
///
/// # Called by
///
/// [`acts_by_type`], `crate::atomic::Walk::global`,
/// `crate::atomic::Walk::head`.
pub(crate) fn kind_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    ty: &Value,
) -> Result<Kind, Refusal> {
    if crate::listed_endless(kernel.info, id) {
        return Ok(Kind::Runs);
    }
    if kernel.signature.is_ghost(id) {
        return Ok(Kind::Erased);
    }
    Ok(match class::kind_by_type(kernel, ty)? {
        Some(kind) => kind,
        None => crate::listed_kind(kernel.info, id).unwrap_or_default(),
    })
}

/// True when the body of the global `id` binds a local with an address: the
/// cell of a local stands in it (`lang.md` 2.10).
fn binds_cell<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Result<bool, Refusal> {
    let Some(body) = kernel.signature.global(id).and_then(|decl| decl.body()) else {
        return Ok(false);
    };
    binds_cell_in(kernel, body)
}

/// True when the body of the global `id` runs, where it runs, a loop that
/// is an action by its type: a loop is a function called where it is
/// written (`lang.md` 2.14), so the body calls an action (rule 6 of 1.3). A
/// loop that is one by its body mentions what makes it one in the body of
/// `id` too.
fn runs_loop_that_acts<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
) -> Result<bool, Refusal> {
    let Some(body) = kernel.signature.global(id).and_then(|decl| decl.body()) else {
        return Ok(false);
    };
    if crate::listed_kind(kernel.info, id) == Some(Kind::Erased) {
        return Ok(false);
    }
    Ok(running::mentions(kernel, body, 0, &[])?.acting_loop)
}

/// True when `body` binds a local with an address (`lang.md` 2.10).
fn binds_cell_in<S: Terms>(kernel: &Kernel<'_, S>, body: TermId) -> Result<bool, Refusal> {
    let store = kernel.store;
    let mut seen: FxSet<TermId> = FxSet::default();
    let mut todo = vec![body];
    let mut parts = Vec::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = store.term(at) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        if matches!(forms::form_of(kernel, at), Some(Form::Cell(_))) {
            return Ok(true);
        }
        // The checker runs the term of a `constant`: the body holds its value
        // form only (`lang.md` 2.15).
        if let Term::Const(_, form) = term {
            todo.push(form);
            continue;
        }
        if ending::parts_into(store, kernel.signature, term, &mut parts).is_none() {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        }
        todo.extend(
            parts
                .iter()
                .filter(|part| part.edge != ending::Edge::Closed)
                .map(|part| part.term),
        );
    }
    Ok(false)
}

/// The globals the body of `id` mentions where it runs (see
/// [`running::mentions`]): `twice(f = boxed, n = a)` hands `boxed` to
/// `twice`, which calls it (rule 6 of `lang.md` 1.3, as 2.8 reads what may
/// not end). A definition erased by its type runs nothing, and a
/// declaration has no body.
fn called_by<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
) -> Result<BTreeSet<GlobalId>, Refusal> {
    let Some(body) = kernel.signature.global(id).and_then(|decl| decl.body()) else {
        return Ok(BTreeSet::new());
    };
    if crate::listed_kind(kernel.info, id) == Some(Kind::Erased) {
        return Ok(BTreeSet::new());
    }
    Ok(running::mentions(kernel, body, 0, &[])?.globals)
}

/// True when a part of `term`, typed already in `cx`, holds an action: a
/// function value made of it may be one (rule 6 of `lang.md` 1.3). The name
/// of an action holds one. A name is read through the value it stands for:
/// a global that is no function, as a record constant of the program, and a
/// local bound to a value (2.7, 2.15). A key is a closed value that is not
/// known here, so it is read by its type: it holds an action where a value
/// of the type of the part read off it may hold one.
///
/// # Cost
///
/// One walk of the term, each part read once for each depth of locals and
/// of binders it is reached at; the body of a global that is no function
/// is read once, and the value a local is bound to once. A key or a part
/// read off one costs one reading of its class.
///
/// # Called by
///
/// [`hides_action`], `crate::typing::app_type`.
pub(crate) fn holds_action<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    // Each entry is a term, how many locals of `cx` it stands among, and how
    // many binders of its own are around it.
    let mut todo: Vec<(TermId, Lvl, u32)> = vec![(term, cx.depth(), 0)];
    let mut seen: BTreeSet<(TermId, Lvl, u32)> = BTreeSet::new();
    let mut parts = Vec::new();
    while let Some((at, depth, under)) = todo.pop() {
        if !seen.insert((at, depth, under)) {
            continue;
        }
        let Some(node) = store.term(at) else {
            return Ok(true);
        };
        match node {
            Term::Global(id, ..) => {
                if signature.is_action(id) {
                    return Ok(true);
                }
                // A function that is no action holds none: what it calls
                // would make it one. Any other global is read through.
                if let Some(body) = signature.global(id).and_then(|decl| decl.body())
                    && !matches!(store.term(body), Some(Term::Lam(..) | Term::Fix(_)))
                {
                    todo.push((body, Lvl(0), 0));
                }
                continue;
            }
            Term::Var(ix) => {
                let Some(outer) = ix.0.checked_sub(under) else {
                    continue;
                };
                let Some(lvl) = Lvl::of_index(depth, Ix(outer)) else {
                    return Err(kernel.refuse_at(at, Why::Malformed));
                };
                let Some(local) = cx.at_level(lvl) else {
                    return Err(kernel.refuse_at(at, Why::Malformed));
                };
                let ty = local.ty.clone();
                // A value held at `ghost` or `tracked` holds no code address of
                // the program: it is out of it (`lang.md` 1.2, 2.4, 2.15).
                if cx.zero_at(lvl)
                    || cx.tracked_at(lvl)
                    || class::class_of(kernel, cx, &ty)? == class::Class4::Zero
                {
                    continue;
                }
                match cx.closedness(lvl) {
                    Closedness::As(value, below) => todo.push((value, below, 0)),
                    Closedness::Key => {
                        if class::may_hold_action(kernel, cx, &ty)? {
                            return Ok(true);
                        }
                    }
                    Closedness::ByType | Closedness::Closed | Closedness::Called => {}
                }
                continue;
            }
            // A part read off a key has the type of that part: the other
            // fields of the key are not read.
            Term::Proj(..) if under == 0 && depth == cx.depth() && off_a_key(kernel, cx, at) => {
                let ty = typing::type_of(kernel, cx, at)?;
                if class::may_hold_action(kernel, cx, &ty)? {
                    return Ok(true);
                }
                continue;
            }
            // A field read off a constructor value, an instance of a trait
            // named by a global included, is that field: the names held in
            // the other fields run nothing (rule 6 of `lang.md` 1.3).
            // `of_file.Open(file)` names no `read` of `of_file`. A field
            // found in the body of a global stands among no local.
            Term::Proj(base, field, _) => {
                if let Some((held, in_global)) = field_of_constructor(kernel, base, field) {
                    match in_global {
                        true => todo.push((held, Lvl(0), 0)),
                        false => todo.push((held, depth, under)),
                    }
                    continue;
                }
            }
            // The checker runs the term of a `constant`: the body holds its value
            // form only (`lang.md` 2.15).
            Term::Const(_, form) => {
                todo.push((form, depth, under));
                continue;
            }
            // A proof runs nothing: every part of `ap` is erased.
            Term::Ap(_) => continue,
            // A `cast` runs its value: its types and its proof are erased,
            // and a mention there runs nothing (`lang.md` 1.5).
            Term::Cast(range) => {
                if let Some(parts) = crate::eval::cast_parts(store, range) {
                    todo.push((parts.value, depth, under));
                    continue;
                }
            }
            // A type is an erased position, where a mention runs nothing:
            // the type of a binder of a function holds no action, though it
            // names a machine whose step is one (rule 6 of `lang.md` 1.3).
            Term::Pi(..) | Term::TupleTy(..) => continue,
            Term::Lam(telescope, body) => {
                let binders = store.telescope_len(telescope);
                todo.push((body, depth, under.saturating_add(binders)));
                continue;
            }
            _ => {}
        }
        match ending::parts_into(store, signature, node, &mut parts) {
            Some(()) => todo.extend(
                parts
                    .iter()
                    .filter(|part| part.edge != ending::Edge::Closed)
                    .map(|part| (part.term, depth, under.saturating_add(part.under))),
            ),
            None => return Ok(true),
        }
    }
    Ok(false)
}

/// The term of the field `field` of `base` where `base` is a constructor
/// applied in full, read through the bodies of globals that are no
/// function: `inline.Block` with `inline` a constructor value. True with it
/// when it was found in the body of a global.
fn field_of_constructor<S: Terms>(
    kernel: &Kernel<'_, S>,
    base: TermId,
    field: u32,
) -> Option<(TermId, bool)> {
    let store = kernel.store;
    let mut at = base;
    let mut in_global = false;
    for _ in 0..64 {
        match store.term(at)? {
            Term::Global(id, ..) => {
                at = kernel.signature.global(id)?.body()?;
                in_global = true;
            }
            Term::App(head, args) => {
                let Some(Term::Ctor(ctor, ..)) = store.term(head) else {
                    return None;
                };
                // The arguments are the parameters of the type, then the
                // fields, as `eval::project` reads them.
                let (params, fields) = crate::eval::ctor_shape(kernel, ctor)?;
                let args = store.terms(args);
                if args.len() != params + fields {
                    return None;
                }
                let held = args.get(params + field as usize).copied()?;
                return Some((held, in_global));
            }
            _ => return None,
        }
    }
    None
}

/// True when the value of a closed argument holds an action as it
/// computes (rule 6 of `lang.md` 1.3): in weak head normal form it is the
/// name of an action, or a constructor or a tuple with a field that holds
/// one. `pick(1)`, with `pick = function (a: u64) -> Option(Step) {
/// .Some(noisy) }`, computes to `.Some(noisy)` and holds `noisy`. A function
/// value holds nothing this way: the name of a function that is no action
/// holds none, and a lambda written in the argument is read by what it
/// names ([`holds_action`]).
///
/// # Cost
///
/// One weak head normal form of the value and of each field of each
/// constructor or tuple it computes to.
///
/// # Called by
///
/// `crate::typing::app_type`.
pub(crate) fn computes_to_action<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<bool, Refusal> {
    let mut todo = vec![value.clone()];
    while let Some(at) = todo.pop() {
        let normal = whnf(kernel, &at)?;
        match normal.kind() {
            ValueKind::Global(id, ..) if kernel.is_action(*id) => return Ok(true),
            ValueKind::Ctor(_, fields, ..) | ValueKind::Tuple(fields) => {
                todo.extend(fields.iter().cloned());
            }
            _ => {}
        }
    }
    Ok(false)
}

/// True when `term`, among the locals of `cx`, is a projection of a
/// projection, and so on, of a key of `cx`.
fn off_a_key<S: Terms>(kernel: &Kernel<'_, S>, cx: &Context, term: TermId) -> bool {
    let mut at = term;
    loop {
        match kernel.store.term(at) {
            Some(Term::Proj(base, _, _)) => at = base,
            Some(Term::Var(ix)) => {
                return Lvl::of_index(cx.depth(), ix)
                    .is_some_and(|lvl| cx.closedness(lvl) == Closedness::Key);
            }
            _ => return false,
        }
    }
}

/// True when the loop `id`, closed over `env`, is an action. A loop is a
/// function called where it is written (`lang.md` 2.14), so it is one as a
/// definition is (rule 6 of 1.3): its type takes or gives a value used once,
/// or its body mentions an action where it runs, or binds a local with an
/// address. It is read off the term and what the loop closes over, wherever
/// the loop is met: typing, evaluation and the strict evaluator ask the
/// same of it, in any order.
///
/// # Cost
///
/// The first call for a loop reads its body once ([`read_loop_body`]: one walk
/// of the body for a cell with a table of seen terms, and one
/// [`running::mentions`], a walk of the body as a tree). The result is kept in
/// `kernel.loop_bodies` by loop, so later calls skip it. Every call then reads
/// each outside local the body names with [`computes_to_action`], one `whnf`
/// per node of the value, and ends with [`loop_acts_by_type`], which reads the
/// type of the loop again each time. [`crate::eval::apply`] asks it at every
/// application of a loop with no state, and [`is_term`] at every call whose
/// callee is a loop, so a loop in a hot position pays the type read each time.
///
/// # Invariants
///
/// The memo is by `FixId` only, with the number of locals of `env` fixed at the
/// first call: a loop is met at one depth, so the number does not change.
///
/// # Mirrors
///
/// `lus_core::check::action::runs_an_action`, where a loop is read as a
/// function called where it is written, `lang.md` 2.14 and rule 6 of 1.3. The
/// core reads the type of the loop there and its body through the parts that
/// run.
///
/// # Called by
///
/// [`is_term`], [`is_action_call`], [`crate::eval::apply`],
/// `crate::strict::Machine::loop_acts`, `crate::typing::fix_type`.
pub(crate) fn loop_acts_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: FixId,
    env: &Env,
) -> Result<bool, Refusal> {
    let Some(data) = kernel.store.fix_data(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if data.kind != FixKind::Loop {
        return Ok(false);
    }
    let (named, outside) = match kernel.loop_bodies.get(&id) {
        Some((known, reads)) if lus_term::read_set::replay(reads) => known.clone(),
        _ => {
            let (read, reads) = lus_term::read_set::capture(|| {
                read_loop_body(kernel, data.body, data.telescope, env.len())
            });
            let read = read?;
            kernel.loop_bodies.insert(id, (read.clone(), reads));
            read
        }
    };
    if named {
        return Ok(true);
    }
    // A local of the scope the body names stands for the value the loop
    // closes over, read as it computes (2.7).
    for ix in outside {
        let Some(value) = env.get(Ix(ix)).cloned() else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        if computes_to_action(kernel, &value)? {
            return Ok(true);
        }
    }
    loop_acts_by_type(kernel, id, env)
}

/// True when the loop `id`, closed over `env`, is an action by its type: a
/// state or its result is of a type known to be used once, as one that
/// holds a token is (rule 6 of `lang.md` 1.3, 2.14). A type variable is of
/// a class not known whatever its sort (rule 2), so the type is read in no
/// context.
///
/// # Cost
///
/// Builds the type of the loop from its telescope and result, then reads it
/// twice: [`class::kind_of_function`] opens the binders and reads the class of
/// each and of the result, and [`class::takes_or_gives_once`] opens them again
/// and reads them again. Linear in the states of the loop and the types they
/// carry, with no cache. [`crate::running::mentions`] calls it for every loop
/// it meets in a body, so a body with `k` loops pays this `k` times.
///
/// # Mirrors
///
/// `lus_core::check::action::loop_acts_by_type`, the loop read by its type as
/// a function is, `lang.md` 2.14 and rule 6 of 1.3.
///
/// # Called by
///
/// [`loop_acts_at`], [`crate::running::mentions`].
pub(crate) fn loop_acts_by_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: FixId,
    env: &Env,
) -> Result<bool, Refusal> {
    let Some(data) = kernel.store.fix_data(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if data.kind != FixKind::Loop {
        return Ok(false);
    }
    let ty = typing::self_name_type(env, data.telescope, data.result, PiClass::Computed);
    if class::kind_of_function(kernel, &Context::new(), &ty)? == Some(Kind::Erased) {
        return Ok(false);
    }
    class::takes_or_gives_once(kernel, &ty)
}

/// What the body of a loop says of it whatever the loop closes over: true
/// when it mentions an action where it runs (see [`running::mentions`]) or
/// binds a local with an address; and the locals of the scope it names
/// where it runs, each by its index in what the loop closes over, `outer`
/// of them. The body stands under the states of the loop and its own name.
fn read_loop_body<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    body: TermId,
    telescope: TelescopeId,
    outer: u32,
) -> Result<(bool, Vec<u32>), Refusal> {
    if binds_cell_in(kernel, body)? {
        return Ok((true, Vec::new()));
    }
    let Some(states) = kernel.store.telescope(telescope) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let mut own: Vec<Option<(TermId, u32)>> = states
        .iter()
        .zip(outer..)
        .map(|(state, depth)| Some((state.ty, depth)))
        .collect();
    own.push(None);
    let found = running::mentions(kernel, body, outer, &own)?;
    let signature = kernel.signature;
    if found.acting_loop || found.globals.iter().any(|id| signature.is_action(*id)) {
        return Ok((true, Vec::new()));
    }
    Ok((false, found.outside.into_iter().collect()))
}

/// True when the value `fun`, typed already in `cx`, is a function of an
/// erased function type: a value of it is of class `ghost`, held at `ghost`
/// wherever it stands (`lang.md` 1.2).
fn held_at_zero<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    fun: TermId,
) -> Result<bool, Refusal> {
    let fun_ty = typing::type_of(kernel, cx, fun)?;
    let fun_ty = whnf(kernel, &fun_ty)?;
    if !matches!(fun_ty.kind(), ValueKind::Pi(..)) {
        return Ok(false);
    }
    Ok(class::kind_of_function(kernel, cx, &fun_ty)? == Some(Kind::Erased))
}

/// True when a call of `fun`, of type `fun_ty` and kind `kind`, in `cx` is a
/// call through a function value of a type that takes or gives a value used
/// once, where it runs (rule 6 of `lang.md` 1.3): a mention of an action, as
/// a call of an action by its name is. `via = function (ops: constant Ops(id),
/// n: u64) -> … { ops.take(n) }` is an action as the same body with a global
/// name in place of `ops.take` is. A global is read by the table of
/// actions. A function value held at `ghost` runs nothing: one of an erased or
/// a tracked function type, which is of class `ghost` (1.2, 2.5), or one read
/// off a local held at `ghost`.
///
/// # Cost
///
/// Constant when the position, the kind, the head or a local held at `ghost`
/// decides: the last walks the chain of projections of `fun` once. Otherwise
/// one [`class::takes_or_gives_once_in`] on `fun_ty`: a `whnf` of the type, and
/// a read of the class of each binder and of the result. [`crate::typing`] asks
/// it once per call it types.
///
/// # Mirrors
///
/// `lus_core::check::action::callee_acts`, a call through a parameter or a
/// field of a key whose type takes or gives a value used once, rule 6 of
/// `lang.md` 1.3.
///
/// # Called by
///
/// `crate::typing::app_type`.
pub(crate) fn acts_through<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    fun: TermId,
    fun_ty: &Value,
    kind: Option<Kind>,
) -> Result<bool, Refusal> {
    if cx.position() == Position::Erased
        || matches!(kind, Some(Kind::Erased | Kind::Tracked))
        || matches!(kernel.store.term(fun), Some(Term::Global(..)))
        || off_a_local_held_at_zero(kernel, cx, fun)
    {
        return Ok(false);
    }
    class::takes_or_gives_once_in(kernel, cx, fun_ty)
}

/// True when `term`, among the locals of `cx`, is a local held at `ghost`, or a
/// projection of a projection, and so on, of one: a field of a value held
/// at `ghost` is held there too (`lang.md` 2.4).
fn off_a_local_held_at_zero<S: Terms>(kernel: &Kernel<'_, S>, cx: &Context, term: TermId) -> bool {
    let mut at = term;
    loop {
        match kernel.store.term(at) {
            Some(Term::Proj(base, _, _)) => at = base,
            Some(Term::Var(ix)) => {
                return Lvl::of_index(cx.depth(), ix).is_some_and(|lvl| cx.zero_at(lvl));
            }
            _ => return false,
        }
    }
}

/// True when the call of `fun` with `arguments`, typed already in `cx`, is a term
/// (rule 6 of `lang.md` 1.3): its callee is no action, and every argument
/// that holds a code address is closed and holds no action. A call through a
/// function value that is not known is no term; a function held at `ghost` is
/// closed, so a call through it is one. A constructor, a type former and a
/// decided hole run nothing.
///
/// # Cost
///
/// Reads the head by its form: a constructor, a former or a decided hole costs
/// nothing. A `lambda` or an unknown head runs [`holds_action`] over the head
/// and [`crate::typing::is_closed`], each a walk of the head term (the first
/// keeps a table of seen terms). Then it types the head again with
/// [`crate::typing::type_of`] and takes its `whnf`. When the callee runs it
/// opens the telescope and, for each argument, evaluates the argument with
/// [`crate::eval::eval`], reads the class of the binder, and for a binder in
/// the program that holds code runs [`crate::typing::is_closed`],
/// [`computes_to_action`] and [`holds_action`] on it. So it is linear in the
/// number of arguments, and each such argument is evaluated and walked up to
/// three times. The arguments are evaluated here again although typing has
/// already checked them: for `f(g(h(x)))` the innermost argument is evaluated
/// once by each enclosing call that runs, so a chain of calls nested to depth
/// `d` costs the square of `d`. Typing calls it once per call, and
/// [`is_action_call`] once more when the call is bound.
///
/// # Invariants
///
/// The head was typed where the call stands, so reading its type again refuses
/// nothing new. Never writes the store.
///
/// # Mirrors
///
/// `lus_core::eval::call_is_term`, a call is a term when its callee is no
/// action and every argument that holds a code address is closed and holds no
/// action, rule 6 of `lang.md` 1.3.
///
/// # Called by
///
/// [`is_action_call`], `crate::typing::app_type`.
pub(crate) fn is_term<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    fun: TermId,
    args: &[TermId],
) -> Result<bool, Refusal> {
    let store = kernel.store;
    match store.term(fun) {
        Some(Term::Ctor(..) | Term::TypeCon(..) | Term::Decided(_)) => return Ok(true),
        Some(Term::Global(id, ..)) => {
            if kernel.is_action(id) {
                return Ok(false);
            }
            // A function the checker runs is an action by its type only, and
            // a call of it stands for the value form it gives, whatever its
            // arguments hold: the machine of an async function at its keys
            // is one (rule 6 of `lang.md` 1.3, 2.15).
            if kernel.signature.runs_in_checker(id) {
                return Ok(true);
            }
        }
        // A function written where it is called is known.
        Some(Term::Lam(..)) => {
            if holds_action(kernel, cx, fun)? {
                return Ok(false);
            }
        }
        // A loop is a function called where it is written (`lang.md` 2.14),
        // and its name is called in its own body only. So it is known, and
        // read off its term.
        Some(Term::Fix(id)) if store.fix_data(id).map(|data| data.kind) == Some(FixKind::Loop) => {
            if loop_acts_at(kernel, id, cx.env())? {
                return Ok(false);
            }
        }
        // The name of a loop that is no action, called in its body, is a
        // known function (`lang.md` 2.14).
        Some(Term::Var(ix))
            if Lvl::of_index(cx.depth(), ix).is_some_and(|lvl| cx.names_loop_at(lvl)) => {}
        // A function value held at `ghost` is closed, whatever it is read off:
        // a field of a record in the program included, or of the machine of
        // an async function at its keys, whose other fields hold its steps.
        // A value of an erased function type is of class `ghost` (`lang.md`
        // 1.2), so it is held at `ghost`, and nothing there runs (rule 6 of 1.3).
        _ => {
            if !held_at_zero(kernel, cx, fun)?
                && (holds_action(kernel, cx, fun)? || !typing::is_closed(kernel, cx, fun)?)
            {
                return Ok(false);
            }
        }
    }
    // The head was typed where the call stands, so its type is read again
    // and nothing of it is checked again: a global's name, which a
    // projection may have read for one field alone (`lang.md` 2.8), is read
    // by its declared type.
    let fun_ty = match store.term(fun) {
        Some(Term::Global(id, written)) => {
            typing::global_type(kernel, id, written, Origin::CHECKER)?
        }
        _ => typing::type_of(kernel, cx, fun)?,
    };
    let fun_ty = whnf(kernel, &fun_ty)?;
    let ValueKind::Pi(telescope, _, _) = fun_ty.kind() else {
        return Ok(true);
    };
    // A callee whose type is of class `ghost`, a type former, an erased function
    // or a tracked one, has no binder in the program (`lang.md` 1.2, 2.5):
    // each is held at `ghost` or `tracked`, so no argument of it is a code
    // address that the call could run.
    let kind = match store.term(fun) {
        Some(Term::Global(id, ..)) => class::kind_of_global(kernel, id, Origin::CHECKER)?,
        _ => class::kind_of_function(kernel, cx, &fun_ty)?,
    };
    // A function that runs or is tracked and takes or gives a value known
    // to be used once is an action by its type, whatever names it: a
    // definition, a field of a key, a parameter.
    if kind != Some(Kind::Erased) && class::takes_or_gives_once_in(kernel, cx, &fun_ty)? {
        return Ok(false);
    }
    if kind != Some(Kind::Runs) {
        return Ok(true);
    }
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut values = Vec::with_capacity(args.len());
    for (binder, &arg) in list.iter().zip(args) {
        let ty = binder_type(kernel, telescope, binder, &values)?;
        let class = class::counting(kernel, cx, binder.written, &ty)?;
        let in_program = matches!(class, Class::One | Class::Many);
        let value = eval(kernel, cx.env(), arg)?;
        // A key of the caller is closed, and holds only the actions its type
        // shows: one it hides was refused where the key was given, and a
        // call through one its type shows makes the callee an action (rule 6
        // of `lang.md` 1.3, 2.15). So given on, it holds no action the call
        // could run.
        let a_key = matches!(store.term(arg), Some(Term::Var(ix))
            if Lvl::of_index(cx.depth(), ix)
                .is_some_and(|lvl| matches!(cx.closedness(lvl), Closedness::Key)));
        if in_program && !a_key && class::holds_code(kernel, cx, &ty)? {
            if !typing::is_closed(kernel, cx, arg)? {
                return Ok(false);
            }
            // A closed argument is read as it computes, and then by what it
            // names (rule 6 of `lang.md` 1.3).
            if computes_to_action(kernel, &value)? || holds_action(kernel, cx, arg)? {
                return Ok(false);
            }
        }
        values.push(value);
    }
    Ok(true)
}

/// Which binders of a function type its own type calls through: for each
/// binder of `telescope`, whether the type of a binder after it, or `result`,
/// holds a call whose callee is that binder; a call of a field of it is none.
/// Such a binder held in the program is a function value whose calls are
/// terms, and every call of the function gives it what may stand in that
/// type (rule 6 of `lang.md` 1.3).
///
/// # Cost
///
/// One walk of the type of each binder after the first and of the result,
/// each part reached once for each way to reach it.
///
/// # Mirrors
///
/// `lus_core::check::action::called_through`.
///
/// # Called by
///
/// `crate::typing::type_of_term`, `crate::typing::asked_calls`,
/// `crate::typing::app_type`, `crate::marks::Walk::called_binders`.
pub(crate) fn called_through<S: Terms>(
    kernel: &Kernel<'_, S>,
    telescope: TelescopeId,
    result: TermId,
) -> Vec<bool> {
    let store = kernel.store;
    let Some(list) = store.telescope(telescope) else {
        return Vec::new();
    };
    let count = list.len();
    let mut called = vec![false; count];
    // Each root with how many binders of the telescope stand around it.
    let mut roots: Vec<(TermId, usize)> = list
        .iter()
        .enumerate()
        .skip(1)
        .map(|(place, binder)| (binder.ty, place))
        .collect();
    roots.push((result, count));
    for (root, around) in roots {
        // Each part with how many binders of its own stand around it.
        let mut todo: Vec<(TermId, usize)> = vec![(root, 0)];
        while let Some((term, inside)) = todo.pop() {
            let Some(node) = store.term(term) else {
                continue;
            };
            if let Term::App(callee, _) = node
                && let Some(Term::Var(Ix(index))) = store.term(callee)
                && let Some(outside) = (index as usize).checked_sub(inside)
                && outside < around
                && let Some(flag) = called.get_mut(around - 1 - outside)
            {
                *flag = true;
            }
            let Ok(parts) = lus_term::children::children(store, kernel.signature, node) else {
                continue;
            };
            for part in parts.iter() {
                todo.push((part.term, inside.saturating_add(part.binders as usize)));
            }
        }
    }
    called
}

/// True when `term` is a call that is no term, or a built-in form of memory
/// that makes or takes a token, which stands as such a call does (rule 6 of
/// `lang.md` 1.3, 2.10).
///
/// # Cost
///
/// A form reads its flag. A loop with no state calls [`loop_acts_at`]. A call
/// runs [`is_term`] once, with the cost of that routine. Anything else is
/// constant.
///
/// # Mirrors
///
/// `lus_core::eval::gives_a_new_value`, a call that is no term, or a form of
/// memory that makes or takes a token, gives a new value, rule 6 of `lang.md`
/// 1.3 and 2.7. This reads one term only; [`binds_action`] finds such a call
/// below it.
///
/// # Called by
///
/// [`value_of`], `crate::typing::let_body`,
/// [`crate::typing::binding_scale_in`].
pub fn is_action_call<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<bool, Refusal> {
    if forms::form_of(kernel, term).is_some_and(Form::acts) {
        return Ok(true);
    }
    // A loop with no state is called where it is written: the term is the
    // call (`lang.md` 2.14).
    if let Some(Term::Fix(id)) = kernel.store.term(term)
        && crate::eval::is_stateless_loop(kernel, id)
    {
        return loop_acts_at(kernel, id, cx.env());
    }
    let Some(Term::App(fun, args)) = kernel.store.term(term) else {
        return Ok(false);
    };
    let args = kernel.store.terms(args);
    Ok(!is_term(kernel, cx, fun, args)?)
}

/// True when `term`, the value of a binding, runs a call that is no term
/// below its head: a block or a branch that binds one, or a tuple built of
/// one. Such a binding gives its name a new value, as a binding of the call
/// itself does (`lang.md` 2.7). Typing has checked every binding inside
/// `term` already and put in `code_bindings` each one whose value stands in
/// code, so the walk reads that set and needs no context.
///
/// # Cost
///
/// Walks the blocks, `match`es and tuples of `term` as a tree, with a stack
/// of its own, and stops at the first binding in code. A part shared in two
/// places is read at each. Every other node is a leaf.
///
/// # Mirrors
///
/// `lus_core::eval::gives_a_new_value`, a binding whose value runs a call
/// that is no term at any depth gives a new value, `lang.md` 2.7.
///
/// # Called by
///
/// [`bound_new_value`].
pub(crate) fn binds_action<S: Terms>(kernel: &Kernel<'_, S>, term: TermId) -> bool {
    let store = kernel.store;
    let mut todo = vec![term];
    while let Some(at) = todo.pop() {
        match store.term(at) {
            Some(Term::Let(id)) => {
                if kernel.code_bindings.contains(&(kernel.global, id)) {
                    return true;
                }
                if let Some(data) = store.let_data(id) {
                    todo.push(data.value);
                    todo.push(data.body);
                }
            }
            Some(Term::Match(id)) => {
                let Some(data) = store.match_data(id) else {
                    continue;
                };
                todo.push(data.scrutinee);
                todo.extend(
                    store
                        .branches(data.branches)
                        .iter()
                        .map(|branch| branch.body),
                );
                todo.extend(data.default);
            }
            Some(Term::Tuple(_, fields)) => todo.extend(store.terms(fields)),
            _ => {}
        }
    }
    false
}

/// True when `term`, a statement's value, runs a call of a definition that
/// is an action or a tracked function in one of its parts that run: a
/// branch of a `match`, the value or the rest of a binding, a field of a
/// tuple. Such a value is code, though its type be of class `ghost`
/// (`lang.md` 2.7, rule 6 of 1.3). A lambda is not entered: its body runs
/// where it is called. Only the name a call is of is read, so the binders
/// the walk passes under change nothing.
///
/// # Cost
///
/// One step for each part of the value that runs, and one lookup of the
/// table of actions or of the kind of each definition called there.
///
/// # Called by
///
/// `crate::typing::let_type`, [`crate::typing::binding_scale_in`].
pub fn runs_code<S: Terms>(kernel: &mut Kernel<'_, S>, term: TermId) -> Result<bool, Refusal> {
    let store = kernel.store;
    let mut todo = vec![term];
    while let Some(at) = todo.pop() {
        match store.term(at) {
            Some(Term::App(fun, args)) => {
                if let Some(Term::Global(id, ..)) = store.term(fun)
                    && (kernel.is_action(id)
                        || class::kind_of_global(kernel, id, Origin::CHECKER)?
                            == Some(Kind::Tracked))
                {
                    return Ok(true);
                }
                todo.extend(store.terms(args));
            }
            Some(Term::Let(id)) => {
                if let Some(data) = store.let_data(id) {
                    todo.push(data.value);
                    todo.push(data.body);
                }
            }
            Some(Term::Match(id)) => {
                let Some(data) = store.match_data(id) else {
                    continue;
                };
                todo.push(data.scrutinee);
                todo.extend(
                    store
                        .branches(data.branches)
                        .iter()
                        .map(|branch| branch.body),
                );
                todo.extend(data.default);
            }
            Some(Term::Tuple(_, fields)) => todo.extend(store.terms(fields)),
            _ => {}
        }
    }
    Ok(false)
}

/// The value a binding gives its name when [`binds_action`] says its value
/// `term` runs a call that is no term below its head: a new value for `term`
/// under `env`, one value for every read under values that convert
/// (`lang.md` 2.7). `None` for any other binding, whose name is its value.
/// Every walk that binds a name to its value asks this first, so that each
/// sees one value where the call gives another at each run.
///
/// # Cost
///
/// One [`binds_action`], then one [`crate::eval::new_value_for`] where it says
/// yes.
///
/// # Called by
///
/// `crate::typing::let_body`, `crate::typing::checked_type`,
/// `crate::marks::Walk::count_term`, `crate::atomic::Walk::walk_term`.
pub fn bound_new_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    term: TermId,
    at: Origin,
) -> Result<Option<Value>, Refusal> {
    if !binds_action(kernel, term) {
        return Ok(None);
    }
    crate::eval::new_value_for(kernel, at, term, env).map(Some)
}

/// True when `term` is a call of a tracked function. Such a call is no term
/// whatever its type, and counts its tokens (rule 6 of `lang.md` 1.3): a
/// binding of it is in code even where its callee is no action.
///
/// # Cost
///
/// One look at the head. For a global, [`class::kind_of_global`]; for a
/// decided hole, one evaluation of its goal; for any other head, one
/// [`typing::type_of`]. Then one [`whnf`] and one
/// [`class::kind_of_function`].
///
/// # Mirrors
///
/// `lus_core::check::usage::Walk::app`, which counts the arguments of a call
/// of a tracked function at the classes of its binders (rule 6 of `lang.md`
/// 1.3).
///
/// # Called by
///
/// `crate::typing::let_body`, [`typing::binding_scale_in`].
pub fn calls_tracked<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<bool, Refusal> {
    let Some(Term::App(fun, _)) = kernel.store.term(term) else {
        return Ok(false);
    };
    let kind = match kernel.store.term(fun) {
        Some(Term::Global(id, ..)) => class::kind_of_global(kernel, id, Origin::CHECKER)?,
        // A hole that stands applied is checked where it stands, at its
        // arguments (`lang.md` 3.1): its kind is the one of its goal, and
        // its evidence is not read here, over its own binders alone.
        Some(Term::Decided(id)) => {
            let goal = typing::decided_goal(kernel, id, Origin::CHECKER)?;
            let goal = whnf(kernel, &goal)?;
            class::kind_of_function(kernel, cx, &goal)?
        }
        // Typing checked the head where the call stands: its type is read,
        // not checked again, so the lowering asks this at an instance too.
        _ => {
            let fun_ty = typing::checked_type(kernel, cx, fun)?;
            let fun_ty = whnf(kernel, &fun_ty)?;
            class::kind_of_function(kernel, cx, &fun_ty)?
        }
    };
    Ok(kind == Some(Kind::Tracked))
}

/// The value of `term`, typed already in `cx`. A call that is no term never
/// reduces and gives a new value (rule 6 of `lang.md` 1.3): new with respect
/// to every other call, whatever their arguments, and the same value for this
/// call read again under values that convert. Any other term is what it
/// evaluates to.
///
/// # Cost
///
/// One [`is_action_call`], then either a fresh variable in constant time or one
/// [`crate::eval::eval_kept`] of the term, whose cost is that of evaluating it.
/// A call that is no term is not evaluated at all.
///
/// # Invariants
///
/// Two calls that are no term are two values: each stands for its own call
/// under the values of its environment ([`crate::eval::new_value_for`]). One
/// call read twice under values that convert is one value: the binding's
/// (rule 6 of `lang.md` 1.3).
///
/// # Called by
///
/// [`crate::cells::array_content`], `crate::forms::sized_type`,
/// `crate::typing::value_at`.
pub(crate) fn value_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<Value, Refusal> {
    if is_action_call(kernel, cx, term)? {
        let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
        return crate::eval::new_value_for(kernel, at, term, cx.env());
    }
    crate::eval::eval_kept(kernel, cx.env(), term)
}
