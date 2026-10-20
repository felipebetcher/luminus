//! Actions (rule 6 of `lang.md` 1.3). A definition is an action when it runs
//! or is tracked and takes or gives a value used once, or when its body calls
//! an action or binds a local with an address (2.10). A body calls an action
//! when it mentions one in a position that runs or is tracked. A call of one
//! is no term: it never reduces, and what it gives is a new value that only
//! its result type speaks of. The signature carries
//! the table of actions, since evaluation reads it; the table is checked
//! here, entry by entry, as the table of what may not end is.
//!
//! A call is a term only when its callee is no action and every argument
//! that holds a code address is closed and holds no action. Typing asks here
//! which calls are terms, and refuses the others where no code is.

use std::collections::BTreeSet;

use lus_core::check::Kind;
use lus_core::ids::{Class, FixId, GlobalId, Ix, Lvl, Origin, TelescopeId, TermId};
use lus_core::term::{FixKind, Form, PiClass, Term};

use crate::eval::{binder_type, binders, eval, whnf};
use crate::typing::{self, Closedness, Context};
use crate::value::{Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class, ending, forms};

/// Checks the entry of the global `id` in the table of actions
/// (`Why::Actions`). The table is the least one closed under the rule: an
/// entry is true when the type of its definition makes it an action, or when
/// its body mentions a true entry where it runs. So a cycle of definitions that call each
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
        if outside || acts_by_type(kernel, member)? || binds_cell(kernel, member)? {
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

/// The globals the body of `id` mentions where it runs, as typing met
/// them. A mention is enough and a call is not needed: `twice(f = boxed, n
/// = a)` hands `boxed` to `twice`, which calls it (rule 6 of `lang.md` 1.3,
/// as 2.8 reads what may not end). A mention runs unless it stands in an
/// erased position (1.1): a type, an argument for a binder held at `0`, the
/// value of a binding written `0`. The name of a definition given as a
/// field of a constructor or a tuple is held there and runs nothing, as in
/// an instance of a trait. A declaration has no body and mentions nothing.
fn called_by(kernel: &Kernel, id: GlobalId) -> Result<BTreeSet<GlobalId>, Refusal> {
    let Some(mentions) = kernel.running_mentions.get(&id) else {
        return Ok(BTreeSet::new());
    };
    let held = match kernel.signature.global(id).and_then(|decl| decl.body) {
        Some(body) => held_names(kernel, body)?,
        None => BTreeSet::new(),
    };
    Ok(mentions
        .iter()
        .filter(|(_, term)| !held.contains(term))
        .map(|(global, _)| *global)
        .collect())
}

/// The bare names of globals that stand as fields of a constructor or of a
/// tuple in `body`: each is held there.
fn held_names(kernel: &Kernel, body: TermId) -> Result<BTreeSet<TermId>, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let mut held = BTreeSet::new();
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo = vec![body];
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = store.term(at) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let fields: &[TermId] = match term {
            Term::App(head, args) if matches!(store.term(head), Some(Term::Ctor(_))) => {
                store.terms(args)
            }
            Term::Tuple(_, fields) => store.terms(fields),
            _ => &[],
        };
        held.extend(
            fields
                .iter()
                .copied()
                .filter(|&field| matches!(store.term(field), Some(Term::Global(_)))),
        );
        let Some(parts) = ending::parts(store, signature, term) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        todo.extend(parts.iter().map(|part| part.term));
    }
    Ok(held)
}

/// True when a part of `term`, typed already in `cx`, holds an action: a
/// function value made of it may be one (rule 6 of `lang.md` 1.3). The name
/// of an action holds one. A name is read through the value it stands for:
/// a global that is no function, as a record constant of the program, and a
/// local bound to a value (2.7, 2.15). A key is a closed value that is not
/// known here, so it is read by its type: it holds an action where a value
/// of the type of the part read off it may hold one.
fn holds_action(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<bool, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    // Each entry is a term, how many locals of `cx` it stands among, and how
    // many binders of its own are around it.
    let mut todo: Vec<(TermId, Lvl, u32)> = vec![(term, cx.depth(), 0)];
    let mut seen: BTreeSet<(TermId, Lvl, u32)> = BTreeSet::new();
    while let Some((at, depth, under)) = todo.pop() {
        if !seen.insert((at, depth, under)) {
            continue;
        }
        let Some(node) = store.term(at) else {
            return Ok(true);
        };
        match node {
            Term::Global(id) => {
                if signature.is_action(id) {
                    return Ok(true);
                }
                // A function that is no action holds none: what it calls
                // would make it one. Any other global is read through.
                if let Some(body) = signature.global(id).and_then(|decl| decl.body)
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
                // A value held at `0` holds no code address of the program:
                // it is only mentioned (`lang.md` 1.2, 2.15).
                if cx.zero_at(lvl) || class::class_of(kernel, cx, &ty)? == class::Class4::Zero {
                    continue;
                }
                match cx.closedness(lvl) {
                    Closedness::As(value, below) => todo.push((value, below, 0)),
                    Closedness::Key => {
                        if class::may_hold_action(kernel, cx, &ty)? {
                            return Ok(true);
                        }
                    }
                    Closedness::ByType | Closedness::Closed => {}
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
            // The checker runs the term of a `const`: the body holds its value
            // form only (`lang.md` 2.15).
            Term::Const(_, form) => {
                todo.push((form, depth, under));
                continue;
            }
            _ => {}
        }
        match ending::parts(store, signature, node) {
            Some(parts) => todo.extend(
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

/// True when the value of a closed argument holds an action as it
/// computes (rule 6 of `lang.md` 1.3): in weak head normal form it is the
/// name of an action, or a constructor or a tuple with a field that holds
/// one. `pick(1)`, with `pick = function (a: u64) -> Option(Step) {
/// .Some(noisy) }`, computes to `.Some(noisy)` and holds `noisy`. A function
/// value holds nothing this way: the name of a function that is no action
/// holds none, and a lambda written in the argument is read by what it
/// names ([`holds_action`]).
fn computes_to_action(kernel: &mut Kernel, value: &Value) -> Result<bool, Refusal> {
    let mut todo = vec![value.clone()];
    while let Some(at) = todo.pop() {
        let normal = whnf(kernel, &at)?;
        match normal.kind() {
            ValueKind::Global(id, _) if kernel.signature.is_action(*id) => return Ok(true),
            ValueKind::Ctor(_, fields) | ValueKind::Tuple(fields) => {
                todo.extend(fields.iter().cloned());
            }
            _ => {}
        }
    }
    Ok(false)
}

/// True when `term`, among the locals of `cx`, is a projection of a
/// projection, and so on, of a key of `cx`.
fn off_a_key(kernel: &Kernel, cx: &Context, term: TermId) -> bool {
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
/// or its body names an action, or binds a local with an address. It is
/// read off the term and what the loop closes over, wherever the loop is
/// met: typing, evaluation and the strict evaluator ask the same of it, in
/// any order.
pub(crate) fn loop_acts_at(kernel: &mut Kernel, id: FixId, env: &Env) -> Result<bool, Refusal> {
    let Some(data) = kernel.store.fix_data(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if data.kind != FixKind::Loop {
        return Ok(false);
    }
    let (named, outside) = match kernel.loop_bodies.get(&id) {
        Some(known) => known.clone(),
        None => {
            let read = read_loop_body(kernel, data.body, data.telescope)?;
            kernel.loop_bodies.insert(id, read.clone());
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
    // A type variable is of a class not known whatever its sort (rule 2 of
    // 1.3), so the type is read in no context.
    let ty = typing::self_name_type(env, data.telescope, data.result, PiClass::Computed);
    if class::kind_of_function(kernel, &Context::new(), &ty)? == Some(Kind::Erased) {
        return Ok(false);
    }
    class::takes_or_gives_once(kernel, &ty)
}

/// What the body of a loop says of it whatever the loop closes over: true
/// when it names an action or a global that holds one, or binds a local
/// with an address; and the locals of the scope it names, each by its
/// index in what the loop closes over. The body stands under the state
/// binders of the loop, `telescope`, and its own name.
fn read_loop_body(
    kernel: &Kernel,
    body: TermId,
    telescope: TelescopeId,
) -> Result<(bool, Vec<u32>), Refusal> {
    if binds_cell_in(kernel, body)? {
        return Ok((true, Vec::new()));
    }
    let store = kernel.store;
    let signature = kernel.signature;
    let own = store.telescope_len(telescope).saturating_add(1);
    let mut outside: BTreeSet<u32> = BTreeSet::new();
    let mut todo: Vec<(TermId, u32)> = vec![(body, own)];
    let mut seen: BTreeSet<(TermId, u32)> = BTreeSet::new();
    while let Some((at, under)) = todo.pop() {
        if !seen.insert((at, under)) {
            continue;
        }
        let Some(node) = store.term(at) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        match node {
            Term::Global(id) => {
                if signature.is_action(id) {
                    return Ok((true, Vec::new()));
                }
                // A function that is no action holds none; any other global
                // is read through, at no local of the loop.
                if let Some(body) = signature.global(id).and_then(|decl| decl.body)
                    && !matches!(store.term(body), Some(Term::Lam(..) | Term::Fix(_)))
                {
                    todo.push((body, u32::MAX));
                }
                continue;
            }
            Term::Var(ix) => {
                if under != u32::MAX
                    && let Some(outer) = ix.0.checked_sub(under)
                {
                    outside.insert(outer);
                }
                continue;
            }
            // The checker runs the term of a `const`: the body holds its
            // value form only (2.15).
            Term::Const(_, form) => {
                todo.push((form, under));
                continue;
            }
            _ => {}
        }
        let Some(parts) = ending::parts(store, signature, node) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        todo.extend(
            parts
                .iter()
                .filter(|part| part.edge != ending::Edge::Closed)
                .map(|part| {
                    let deeper = match under {
                        u32::MAX => u32::MAX,
                        under => under.saturating_add(part.under),
                    };
                    (part.term, deeper)
                }),
        );
    }
    Ok((false, outside.into_iter().collect()))
}

/// True when the value `fun`, typed already in `cx`, is a function of an
/// erased function type: a value of it is of class `0`, held at `0`
/// wherever it stands (`lang.md` 1.2).
fn held_at_zero(kernel: &mut Kernel, cx: &Context, fun: TermId) -> Result<bool, Refusal> {
    let fun_ty = typing::type_of(kernel, cx, fun)?;
    let fun_ty = whnf(kernel, &fun_ty)?;
    if !matches!(fun_ty.kind(), ValueKind::Pi(..)) {
        return Ok(false);
    }
    Ok(class::kind_of_function(kernel, cx, &fun_ty)? == Some(Kind::Erased))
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
        _ => {
            if holds_action(kernel, cx, fun)? {
                return Ok(false);
            }
            // A function value held at `0` is closed, whatever it is read
            // off: a field of a record in the program included. A value of
            // an erased function type is of class `0` (`lang.md` 1.2), so
            // it is held at `0` (rule 6 of 1.3).
            if !typing::is_closed(kernel, cx, fun)? && !held_at_zero(kernel, cx, fun)? {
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
        let value = eval(kernel, cx.env(), arg)?;
        if in_program && class::holds_code(kernel, cx, &ty)? {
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
