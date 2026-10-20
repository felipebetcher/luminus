//! Actions (rule 6 of `lang.md` 1.3). A definition is an action when it runs
//! or is tracked and takes or gives a value used once, or when its body calls
//! an action or binds a local with an address (2.10). A call of one is no term: it never reduces, and what it gives
//! is a new value that only its result type speaks of. The signature carries
//! the table of actions, since evaluation reads it; the table is checked
//! here, entry by entry, as the table of what may not end is.
//!
//! A call is a term only when its callee is no action and every argument
//! that holds a code address is closed and holds no action. Typing asks here
//! which calls are terms, and refuses the others where no code is.

use std::collections::BTreeSet;

use lus_core::check::Kind;
use lus_core::ids::{Class, FixId, GlobalId, Origin, TermId};
use lus_core::term::{FixKind, Form, Term};

use crate::eval::{binder_type, binders, eval, whnf};
use crate::typing::{self, Context};
use crate::value::{Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class, ending, forms};

/// Checks the entry of the global `id` in the table of actions
/// (`Why::Actions`). The table is the least one closed under the rule: an
/// entry is true when the type of its definition makes it an action, or when
/// its body calls a true entry. So a cycle of definitions that call each
/// other is a cycle of actions only when one of them has a reason of its
/// own.
pub fn check_action(
    kernel: &mut Kernel,
    cycles: &ending::Cycles,
    id: GlobalId,
) -> Result<(), Refusal> {
    kernel.global = id;
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let place = decl.body.unwrap_or(decl.ty);
    let given = kernel.signature.is_action(id);
    let expected = is_action(kernel, cycles, id)?;
    if given == expected {
        Ok(())
    } else {
        Err(kernel.refuse_at(place, Why::Actions(id)))
    }
}

/// Whether the rule makes `id` an action, with the table read for every
/// global outside the cycle of `id`.
fn is_action(kernel: &mut Kernel, cycles: &ending::Cycles, id: GlobalId) -> Result<bool, Refusal> {
    let cycle: Vec<GlobalId> = match cycles.cycle(id) {
        [] => vec![id],
        members => members.to_vec(),
    };
    // What each member calls, and the members with a reason of their own.
    let mut calls: Vec<(GlobalId, BTreeSet<GlobalId>)> = Vec::with_capacity(cycle.len());
    let mut actions: BTreeSet<GlobalId> = BTreeSet::new();
    for &member in &cycle {
        let called = called_by(kernel, member)?;
        let outside = called
            .iter()
            .any(|callee| !cycle.contains(callee) && kernel.signature.is_action(*callee));
        if outside
            || acts_by_type(kernel, member)?
            || binds_cell(kernel, member)?
            || runs_loop_that_acts(kernel, member)?
        {
            actions.insert(member);
        }
        calls.push((member, called));
    }
    // A member that calls an action of the cycle is one, until nothing
    // changes.
    loop {
        let more: Vec<GlobalId> = calls
            .iter()
            .filter(|(member, called)| {
                !actions.contains(member) && called.iter().any(|callee| actions.contains(callee))
            })
            .map(|(member, _)| *member)
            .collect();
        if more.is_empty() {
            return Ok(actions.contains(&id));
        }
        actions.extend(more);
    }
}

/// True when the type of the global `id` makes it an action: it runs or is
/// tracked, and a binder or its result is declared of a type known to be
/// used once (rule 6 of `lang.md` 1.3). A declared function is an action
/// by its type alone.
fn acts_by_type(kernel: &mut Kernel, id: GlobalId) -> Result<bool, Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let ty = eval(kernel, &Env::new(), decl.ty)?;
    if kind_of(kernel, id, &ty)? == Kind::Erased {
        return Ok(false);
    }
    class::takes_or_gives_once(kernel, &ty)
}

/// The kind of the global `id` of type `ty` (`lang.md` 1.2, 2.8): what may
/// not end runs, a definition written `0 T` is erased, and any other is as
/// its type says. Where the type leaves it open, the table of kinds says it.
pub(crate) fn kind_of(kernel: &mut Kernel, id: GlobalId, ty: &Value) -> Result<Kind, Refusal> {
    let entry = id.index() as usize;
    if kernel.info.may_not_end.get(entry) == Some(&true) {
        return Ok(Kind::Runs);
    }
    if kernel.signature.is_ghost(id) {
        return Ok(Kind::Erased);
    }
    Ok(match class::kind_by_type(kernel, ty)? {
        Some(kind) => kind,
        None => kernel.info.erased.get(entry).copied().unwrap_or_default(),
    })
}

/// True when the body of the global `id` binds a local with an address: the
/// cell of a local stands in it (`lang.md` 2.10).
fn binds_cell(kernel: &Kernel, id: GlobalId) -> Result<bool, Refusal> {
    let Some(body) = kernel.signature.global(id).and_then(|decl| decl.body) else {
        return Ok(false);
    };
    binds_cell_in(kernel, body)
}

/// True when the body of the global `id` runs a loop that is an action: a
/// loop is a function called where it is written (`lang.md` 2.14), so the
/// body calls an action (rule 6 of 1.3). Typing has read every loop of a
/// global before its entry in the table is checked.
fn runs_loop_that_acts(kernel: &Kernel, id: GlobalId) -> Result<bool, Refusal> {
    let Some(body) = kernel.signature.global(id).and_then(|decl| decl.body) else {
        return Ok(false);
    };
    runs_action_loop(kernel, body)
}

/// True when `body` binds a local with an address (`lang.md` 2.10).
fn binds_cell_in(kernel: &Kernel, body: TermId) -> Result<bool, Refusal> {
    let store = kernel.store;
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo = vec![body];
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
        // The checker runs the term of a `const`: the body holds its value
        // form only (`lang.md` 2.15).
        if let Term::Const(_, form) = term {
            todo.push(form);
            continue;
        }
        let Some(parts) = ending::parts(store, kernel.signature, term) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        todo.extend(
            parts
                .iter()
                .filter(|part| part.edge != ending::Edge::Closed)
                .map(|part| part.term),
        );
    }
    Ok(false)
}

/// The globals the body of `id` calls: each global that stands as the head
/// of a call somewhere in the body. A declaration calls nothing.
fn called_by(kernel: &Kernel, id: GlobalId) -> Result<BTreeSet<GlobalId>, Refusal> {
    let store = kernel.store;
    let mut called = BTreeSet::new();
    let Some(body) = kernel.signature.global(id).and_then(|decl| decl.body) else {
        return Ok(called);
    };
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo = vec![body];
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = store.term(at) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        if let Term::App(head, _) = term
            && let Some(Term::Global(callee)) = store.term(head)
        {
            called.insert(callee);
        }
        // The checker runs the term of a `const`: the body holds its value
        // form only (`lang.md` 2.15).
        if let Term::Const(_, form) = term {
            todo.push(form);
            continue;
        }
        let Some(parts) = ending::parts(store, kernel.signature, term) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        todo.extend(
            parts
                .iter()
                .filter(|part| part.edge != ending::Edge::Closed)
                .map(|part| part.term),
        );
    }
    Ok(called)
}

/// True when a part of `term` names an action: a function value made of it
/// may be one.
fn holds_action(kernel: &Kernel, term: TermId) -> bool {
    let store = kernel.store;
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo = vec![term];
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(node) = store.term(at) else {
            return true;
        };
        if let Term::Global(id) = node
            && kernel.signature.is_action(id)
        {
            return true;
        }
        // The checker runs the term of a `const`: the body holds its value
        // form only (`lang.md` 2.15).
        if let Term::Const(_, form) = node {
            todo.push(form);
            continue;
        }
        match ending::parts(store, kernel.signature, node) {
            Some(parts) => todo.extend(
                parts
                    .iter()
                    .filter(|part| part.edge != ending::Edge::Closed)
                    .map(|part| part.term),
            ),
            None => return true,
        }
    }
    false
}

/// True when the loop of body `body` and of type `ty`, in `cx`, is an action.
/// A loop is a function called where it is written (`lang.md` 2.14), so it
/// is one as a definition is (rule 6 of 1.3): its type takes or gives a
/// value used once, or its body calls an action or binds a local with an
/// address. The type counts when the loop runs or is tracked.
pub(crate) fn loop_acts(
    kernel: &mut Kernel,
    cx: &Context,
    body: TermId,
    ty: &Value,
) -> Result<bool, Refusal> {
    if holds_action(kernel, body) || binds_cell_in(kernel, body)? {
        return Ok(true);
    }
    if class::kind_of_function(kernel, cx, ty)? == Some(Kind::Erased) {
        return Ok(false);
    }
    class::takes_or_gives_once_in(kernel, cx, ty)
}

/// True when `body` runs a loop that is an action: a loop of it that typing
/// has found one (`lang.md` 2.14, rule 6 of 1.3). The loops of `body` are
/// read already.
pub(crate) fn runs_action_loop(kernel: &Kernel, body: TermId) -> Result<bool, Refusal> {
    let store = kernel.store;
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo = vec![body];
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = store.term(at) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        if let Term::Fix(id) = term
            && kernel.action_loops.contains(&id)
        {
            return Ok(true);
        }
        // The checker runs the term of a `const`: the body holds its value
        // form only (`lang.md` 2.15).
        if let Term::Const(_, form) = term {
            todo.push(form);
            continue;
        }
        let Some(parts) = ending::parts(store, kernel.signature, term) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        todo.extend(
            parts
                .iter()
                .filter(|part| part.edge != ending::Edge::Closed)
                .map(|part| part.term),
        );
    }
    Ok(false)
}

/// True when the loop `id`, the term `term` in `cx`, is an action. Typing
/// says so once it has read the body, since a loop the body runs may be one
/// (`lang.md` 2.14): a loop whose body is not read yet is typed first.
fn loop_is_action(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    id: FixId,
) -> Result<bool, Refusal> {
    if !kernel.loops_read.contains(&id) {
        typing::type_of(kernel, cx, term)?;
    }
    Ok(kernel.action_loops.contains(&id))
}

/// True when the call of `fun` with `args`, typed already in `cx`, is a term
/// (rule 6 of `lang.md` 1.3): its callee is no action, and every argument
/// that holds a code address is closed and holds no action. A call through a
/// function value that is not known is no term; a function held at `0` is
/// closed, so a call through it is one. A constructor, a type former and a
/// decided hole run nothing.
pub(crate) fn is_term(
    kernel: &mut Kernel,
    cx: &Context,
    fun: TermId,
    args: &[TermId],
) -> Result<bool, Refusal> {
    let store = kernel.store;
    match store.term(fun) {
        Some(Term::Ctor(_) | Term::TypeCon(_) | Term::Decided(_)) => return Ok(true),
        Some(Term::Global(id)) => {
            if kernel.signature.is_action(id) {
                return Ok(false);
            }
        }
        // A function written where it is called is known.
        Some(Term::Lam(..)) => {
            if holds_action(kernel, fun) {
                return Ok(false);
            }
        }
        // A loop is a function called where it is written (`lang.md` 2.14),
        // and its name is called in its own body only. So it is known, and
        // typing says whether it is an action.
        Some(Term::Fix(id)) if store.fix_data(id).map(|data| data.kind) == Some(FixKind::Loop) => {
            if loop_is_action(kernel, cx, fun, id)? {
                return Ok(false);
            }
        }
        _ => {
            if holds_action(kernel, fun) {
                return Ok(false);
            }
            if !typing::is_closed(kernel, cx, fun)? {
                return Ok(false);
            }
        }
    }
    // The head was typed where the call stands, so reading its type again
    // refuses nothing new.
    let fun_ty = typing::type_of(kernel, cx, fun)?;
    let fun_ty = whnf(kernel, &fun_ty)?;
    let ValueKind::Pi(telescope, _, _) = fun_ty.kind() else {
        return Ok(true);
    };
    // A callee whose type is of class `0`, a type former, an erased function
    // or a tracked one, has no binder in the program (`lang.md` 1.2, 2.5):
    // each is held at `0` or `tracked`, so no argument of it is a code
    // address that the call could run.
    let kind = match store.term(fun) {
        Some(Term::Global(id)) => class::kind_of_global(kernel, id, Origin::CHECKER)?,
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
        if in_program && class::holds_code(kernel, cx, &ty)? {
            if holds_action(kernel, arg) {
                return Ok(false);
            }
            if !typing::is_closed(kernel, cx, arg)? {
                return Ok(false);
            }
        }
        values.push(eval(kernel, cx.env(), arg)?);
    }
    Ok(true)
}

/// True when `term` is a call that is no term, or a built-in form of memory
/// that makes or takes a token, which stands as such a call does (rule 6 of
/// `lang.md` 1.3, 2.10).
pub(crate) fn is_action_call(
    kernel: &mut Kernel,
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
        return loop_is_action(kernel, cx, term, id);
    }
    let Some(Term::App(fun, args)) = kernel.store.term(term) else {
        return Ok(false);
    };
    let args = kernel.store.terms(args);
    Ok(!is_term(kernel, cx, fun, args)?)
}

/// The value of `term`, typed already in `cx`. A call that is no term never
/// reduces and gives a new value each time it stands (rule 6 of `lang.md`
/// 1.3): a variable no other value shares, so two such calls are never the
/// same value, whatever their arguments. Any other term is what it
/// evaluates to.
pub(crate) fn value_of(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<Value, Refusal> {
    if is_action_call(kernel, cx, term)? {
        let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
        return crate::eval::new_value(kernel, at);
    }
    eval(kernel, cx.env(), term)
}
