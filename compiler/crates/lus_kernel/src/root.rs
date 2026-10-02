//! The `RootMask` of the first thread (`lang.md` 4.2, 4.8). A thread has one
//! `RootMask`. That of the first thread is a declared value no name of a
//! program reaches: it is in scope in `main` from its first statement, as
//! the value of one binding around the body of `main`, and `main` may leave
//! it. A mention of it anywhere else would be a second `RootMask` of one
//! thread, and is refused.
//!
//! `main` has the type `function (host: Host) -> (host)` and no other
//! (4.2). The core carries a name as a number, so the kernel is told which
//! global is `main`, and reads the binding in that global only: another
//! function of that type that started with the same binding is refused.

use std::collections::BTreeSet;

use lus_core::ids::{GlobalId, LetId, Lvl, Origin, TermId, TypeConId};
use lus_core::term::Term;

use crate::conv::conv;
use crate::ending::parts_and_defaults;
use crate::eval::eval;
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// The binding that puts the `RootMask` of the first thread in scope in the
/// global `id`, when it is `main` and its body is a function of the type of
/// `main` whose body starts with that binding: its id, the term it is, and
/// its value.
fn binding(kernel: &mut Kernel, id: GlobalId) -> Result<Option<(LetId, TermId, TermId)>, Refusal> {
    let store = kernel.store;
    let builtins = kernel.signature.builtins();
    let (Some(first_root), Some(host)) = (builtins.first_root, builtins.host) else {
        return Ok(None);
    };
    if !kernel.is_main(id) {
        return Ok(None);
    }
    let Some(body) = kernel.signature.global(id).and_then(|decl| decl.body) else {
        return Ok(None);
    };
    let Some(Term::Lam(telescope, inner)) = store.term(body) else {
        return Ok(None);
    };
    let Some(Term::Let(let_id)) = store.term(inner) else {
        return Ok(None);
    };
    let Some(data) = store.let_data(let_id) else {
        return Ok(None);
    };
    if store.term(data.value) != Some(Term::Global(first_root)) {
        return Ok(None);
    }
    // `main` takes the `Host` and nothing else (`lang.md` 4.2).
    let Some([only]) = store.telescope(telescope) else {
        return Ok(None);
    };
    let taken = eval(kernel, &Env::new(), only.ty)?;
    let expected = Value::new(ValueKind::Global(host, Vec::new()));
    if !conv(kernel, Lvl(0), &taken, &expected)? {
        return Ok(None);
    }
    Ok(Some((let_id, inner, data.value)))
}

/// The binding around the body of `main` in the global `id`, when it has
/// one: inside its body a `RootMask` of the first thread may be left.
pub fn binding_of_main(kernel: &mut Kernel, id: GlobalId) -> Result<Option<LetId>, Refusal> {
    Ok(binding(kernel, id)?.map(|(id, _, _)| id))
}

/// True when `ty`, under `depth` locals, is `RootMask(first)`, the type of
/// the `RootMask` of the first thread.
pub fn is_first_root(kernel: &mut Kernel, depth: Lvl, ty: &Value) -> Result<bool, Refusal> {
    let builtins = kernel.signature.builtins();
    let (Some(root_mask), Some(first)) = (builtins.root_mask, builtins.first) else {
        return Ok(false);
    };
    let thread = Value::new(ValueKind::Global(first, Vec::new()));
    let expected = Value::new(ValueKind::Global(root_mask, vec![Elim::App(vec![thread])]));
    conv(kernel, depth, ty, &expected)
}

/// Refuses a mention of the `RootMask` of the first thread in `terms` that
/// is not the value of the binding `allowed`, given as the term of the
/// binding and its value. Every part of every term is read, the erased ones
/// too, and each mention is counted where it stands: a term the store holds
/// once and that stands at two places is two mentions.
fn only_bound(
    kernel: &Kernel,
    terms: Vec<TermId>,
    allowed: Option<(TermId, TermId)>,
) -> Result<(), Refusal> {
    let store = kernel.store;
    let Some(first_root) = kernel.signature.builtins().first_root else {
        return Ok(());
    };
    let is_root = |term: TermId| store.term(term) == Some(Term::Global(first_root));
    if let Some(&at) = terms.iter().find(|term| is_root(**term)) {
        return Err(kernel.refuse_at(at, Why::Root));
    }
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo = terms;
    while let Some(holder) = todo.pop() {
        if !seen.insert(holder) {
            continue;
        }
        let Some(term) = store.term(holder) else {
            continue;
        };
        let Some(parts) = parts_and_defaults(store, kernel.signature, term) else {
            continue;
        };
        let mut bound = false;
        for part in parts {
            if !is_root(part.term) {
                todo.push(part.term);
                continue;
            }
            // The one mention that is the value of the binding of `main`.
            let value = allowed == Some((holder, part.term)) && !bound;
            if !value {
                let at = store.origin(part.term).unwrap_or(Origin::CHECKER);
                let at = if at.is_checker() {
                    store.origin(holder).unwrap_or(Origin::CHECKER)
                } else {
                    at
                };
                return Err(kernel.refuse(at, Why::Root));
            }
            bound = true;
        }
    }
    Ok(())
}

/// Checks that the type and the body of the global `id` mention the
/// `RootMask` of the first thread only as the value of the binding around
/// the body of `main` (`lang.md` 4.2, 4.8).
pub fn check_root(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    if kernel.signature.builtins().first_root.is_none() {
        return Ok(());
    }
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let allowed = binding(kernel, id)?.map(|(_, term, value)| (term, value));
    let terms: Vec<TermId> = [Some(decl.ty), decl.body].into_iter().flatten().collect();
    only_bound(kernel, terms, allowed)
}

/// Checks that the type former `id` does not mention the `RootMask` of the
/// first thread: in the types of its parameters and indices, and in the
/// fields and the indices of its constructors.
pub fn check_former_root(kernel: &Kernel, id: TypeConId) -> Result<(), Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let Some(decl) = signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let mut terms = Vec::new();
    let mut telescopes = vec![decl.params, decl.indices];
    for ctor in &decl.ctors {
        if let Some(ctor) = signature.ctor(*ctor) {
            telescopes.push(ctor.fields);
            terms.extend(store.terms(ctor.result_indices).iter().copied());
        }
    }
    for telescope in telescopes {
        if let Some(binders) = store.telescope(telescope) {
            for binder in binders {
                terms.push(binder.ty);
                terms.extend(binder.default);
            }
        }
    }
    only_bound(kernel, terms, None)
}
