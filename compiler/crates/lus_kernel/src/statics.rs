//! Cells of static memory (`lang.md` 2.2, 2.15, 4.2).
//!
//! A cell of static memory is a name with no body: an address that only
//! its type speaks of. What it starts with is a value form of the type it
//! holds, and its access is whole and says that content. The access is a
//! declared value no name of a program reaches. It is in scope in `main`
//! from its first statement, as the value of one binding at the start of
//! the body, and `main` may leave it. A mention of it anywhere else would
//! be a second access to one cell, and is refused. So is a call of
//! `memory.static`: it stands as the value of a definition at the top
//! level, and that definition is the cell.

use std::collections::BTreeSet;

use lus_core::ids::{GlobalId, LetId, Lvl, Origin, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::Term;
use num_bigint::BigUint;

use crate::conv::conv;
use crate::ending::parts_and_defaults;
use crate::eval::{eval, whnf};
use crate::typing::{self, Context, Forms};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// The bindings at the start of the body of `main` in the global `id`, each
/// with the term it is, its value and the declared value it binds: the
/// `RootMask` of the first thread, the access to each cell of static
/// memory and the `Device` of each declared value. No other global has them: the kernel is told which global is
/// `main`, and `function (host: Host) -> (host)` takes the `Host` and
/// nothing else (`lang.md` 4.2).
pub(crate) fn start_of_main(
    kernel: &mut Kernel,
    id: GlobalId,
) -> Result<Vec<(LetId, TermId, TermId, GlobalId)>, Refusal> {
    let store = kernel.store;
    let builtins = kernel.signature.builtins();
    let Some(host) = builtins.host else {
        return Ok(Vec::new());
    };
    if !kernel.is_main(id) {
        return Ok(Vec::new());
    }
    let first_root = builtins.first_root;
    let Some(body) = kernel.signature.global(id).and_then(|decl| decl.body) else {
        return Ok(Vec::new());
    };
    let Some(Term::Lam(telescope, mut at)) = store.term(body) else {
        return Ok(Vec::new());
    };
    let Some([only]) = store.telescope(telescope) else {
        return Ok(Vec::new());
    };
    let taken = eval(kernel, &Env::new(), only.ty)?;
    let expected = Value::new(ValueKind::Global(host, Vec::new()));
    if !conv(kernel, Lvl(0), &taken, &expected)? {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    while let Some(Term::Let(let_id)) = store.term(at) {
        let Some(data) = store.let_data(let_id) else {
            break;
        };
        let Some(Term::Global(bound)) = store.term(data.value) else {
            break;
        };
        let held = Some(bound) == first_root
            || kernel.signature.static_of_access(bound).is_some()
            || kernel.signature.value_of_device(bound).is_some();
        if !held {
            break;
        }
        out.push((let_id, at, data.value, bound));
        at = data.body;
    }
    Ok(out)
}

/// The bindings at the start of `main` in the global `id` that bind the
/// access to a cell of static memory: inside the body of each, an access to
/// such a cell may be left.
pub fn bindings_of_main(kernel: &mut Kernel, id: GlobalId) -> Result<Vec<LetId>, Refusal> {
    let signature = kernel.signature;
    Ok(start_of_main(kernel, id)?
        .into_iter()
        .filter(|(_, _, _, bound)| signature.static_of_access(*bound).is_some())
        .map(|(id, _, _, _)| id)
        .collect())
}

/// True when `ty` is the type of an access to a cell of static memory, whatever the cell holds and whatever the part: the
/// cell does not end, so `main` may leave it (`lang.md` 4.2).
pub fn is_access(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let Some(access) = kernel.signature.builtins().access else {
        return Ok(false);
    };
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(former, spine) = ty.kind() else {
        return Ok(false);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    let [_, at, _, _] = args.as_slice() else {
        return Ok(false);
    };
    if *former != access {
        return Ok(false);
    }
    let at = whnf(kernel, at)?;
    Ok(matches!(
        at.kind(),
        ValueKind::Global(cell, spine)
            if spine.is_empty() && kernel.signature.static_cell(*cell).is_some()
    ))
}

/// True when `ty` is the type of a token at an address inside a cell of
/// static memory: the access to the cell, to a field, to a cell or to a
/// range of it, or the `Shell` of a record there. Those cells do not end,
/// so `main` may leave each of them (`lang.md` 4.2).
pub fn is_inside(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let builtins = *kernel.signature.builtins();
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(former, spine) = ty.kind() else {
        return Ok(false);
    };
    if Some(*former) != builtins.access && Some(*former) != builtins.shell {
        return Ok(false);
    }
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    let [_, at, _, _] = args.as_slice() else {
        return Ok(false);
    };
    let mut at = whnf(kernel, at)?;
    // Each step goes one address outwards: from a field to its record, and
    // from a cell or a range to its array.
    loop {
        let outer = match at.kind() {
            ValueKind::Global(cell, spine) if spine.is_empty() => {
                return Ok(kernel.signature.static_cell(*cell).is_some());
            }
            ValueKind::FieldAt(record, _) => record.clone(),
            ValueKind::Global(step, spine)
                if Some(*step) == builtins.at_cell || Some(*step) == builtins.at_offset =>
            {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(false);
                };
                match args.get(2) {
                    Some(array) => array.clone(),
                    None => return Ok(false),
                }
            }
            _ => return Ok(false),
        };
        at = whnf(kernel, &outer)?;
    }
}

/// True when `term` is written as an address inside static memory
/// (`lang.md` 2.15): a declared value of type `Ref(T)` or the name of a
/// cell of static memory, `.ref` of a constant, the address of a field
/// inside one of them, or the address of the element at a number inside one
/// of them, where the number is inside the array or one past its end. It is
/// a value form: a symbol and a constant offset that the
/// linker resolves, so nothing in it runs and nothing in it is used.
pub fn is_address_form(kernel: &mut Kernel, term: TermId) -> Result<bool, Refusal> {
    let store = kernel.store;
    match store.term(term) {
        Some(Term::Global(id)) => {
            let declared = kernel
                .signature
                .global(id)
                .is_some_and(|decl| decl.body.is_none() && decl.kind == GlobalKind::Extern);
            if !declared {
                return Ok(false);
            }
            Ok(points_to(kernel, id)?.is_some())
        }
        Some(Term::Form(form)) => match store.form(form) {
            Some(lus_core::term::Form::ConstantRef(_)) => Ok(true),
            Some(lus_core::term::Form::Field(record, ..)) => is_address_form(kernel, record),
            _ => Ok(false),
        },
        Some(Term::App(head, args)) => {
            let Some(Term::Global(called)) = store.term(head) else {
                return Ok(false);
            };
            if Some(called) != kernel.signature.builtins().at_cell {
                return Ok(false);
            }
            // `at_cell(T, n, at, i)`: the length is the second, the array
            // the third and the index the fourth. The index is a number
            // inside the array or one past its end, as `index` owes
            // (`lang.md` 2.10): past that, no symbol and offset names it.
            let [_, length, array, index] = store.terms(args) else {
                return Ok(false);
            };
            let number = |term: TermId| match store.term(term) {
                Some(Term::Nat(id)) => store.nat(id),
                _ => None,
            };
            let (Some(length), Some(index)) = (number(*length), number(*index)) else {
                return Ok(false);
            };
            if index > length {
                return Ok(false);
            }
            is_address_form(kernel, *array)
        }
        _ => Ok(false),
    }
}

/// The type `T` when the declared type of the global `id` is `Ref(T)`.
fn points_to(kernel: &mut Kernel, id: GlobalId) -> Result<Option<Value>, Refusal> {
    let signature = kernel.signature;
    let (Some(decl), Some(reference)) = (signature.global(id), signature.builtins().ref_type)
    else {
        return Ok(None);
    };
    let declared = eval(kernel, &Env::new(), decl.ty)?;
    let declared = whnf(kernel, &declared)?;
    let ValueKind::Global(former, spine) = declared.kind() else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    let [held] = args.as_slice() else {
        return Ok(None);
    };
    Ok((*former == reference).then(|| held.clone()))
}

/// What a mention found in a term is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mention {
    /// A token `main` holds.
    Access(GlobalId),
    /// What makes one, called.
    Maker,
}

/// Refuses, in `terms`, a call of `maker` and every mention of a token
/// `main` holds, one of the globals `held` says, that is not the value of
/// one of the bindings `allowed`, each given as the term of the binding and
/// its value. Every part of every term is read, the erased ones too. A
/// token bound twice is refused at the second binding. `why` is the
/// refusal.
pub(crate) fn only_bound(
    kernel: &Kernel,
    terms: Vec<TermId>,
    allowed: &[(TermId, TermId)],
    (held, maker, why): (&dyn Fn(GlobalId) -> bool, Option<GlobalId>, Why),
) -> Result<(), Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let access_at = |term: TermId| match store.term(term) {
        Some(Term::Global(id)) if held(id) => Some(id),
        _ => None,
    };
    let mention = |holder: Term, part: TermId| match (holder, store.term(part)) {
        (Term::App(head, _), Some(Term::Global(id))) if head == part && Some(id) == maker => {
            Some(Mention::Maker)
        }
        _ => access_at(part).map(Mention::Access),
    };
    if let Some(&at) = terms.iter().find(|term| access_at(**term).is_some()) {
        return Err(kernel.refuse_at(at, why));
    }
    let mut bound: BTreeSet<GlobalId> = BTreeSet::new();
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo = terms;
    while let Some(holder) = todo.pop() {
        if !seen.insert(holder) {
            continue;
        }
        let Some(term) = store.term(holder) else {
            continue;
        };
        let Some(parts) = parts_and_defaults(store, signature, term) else {
            continue;
        };
        let mut value_taken = false;
        for part in parts {
            let Some(found) = mention(term, part.term) else {
                todo.push(part.term);
                continue;
            };
            let value = match found {
                Mention::Access(id) => {
                    allowed.contains(&(holder, part.term)) && !value_taken && bound.insert(id)
                }
                Mention::Maker => false,
            };
            if !value {
                let at = store.origin(part.term).unwrap_or(Origin::CHECKER);
                let at = if at.is_checker() {
                    store.origin(holder).unwrap_or(Origin::CHECKER)
                } else {
                    at
                };
                return Err(kernel.refuse(at, why));
            }
            value_taken = true;
        }
    }
    Ok(())
}

/// Checks what the global `id` says of static memory (`lang.md` 2.2, 2.15,
/// 4.2). A cell is a declared value of type `Ref(T)`; what it starts with
/// is a value form of `T` that mentions no token `main` holds; and its
/// access is a declared value of type `Access(cell, value)`, whole. The
/// type and the body of any global call `memory.static` nowhere, and
/// mention the access to a cell only as the value of a binding at the
/// start of `main`, once.
pub fn check_static(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    let signature = kernel.signature;
    let Some(decl) = signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let mut terms: Vec<TermId> = [Some(decl.ty), decl.body].into_iter().flatten().collect();
    if let Some(cell) = signature.static_of_access(id)
        && signature.static_cell(cell).map(|made| made.access) != Some(id)
    {
        return Err(kernel.refuse_at(decl.ty, Why::Static));
    }
    if let Some(cell) = signature.static_cell(id).copied() {
        let refuse = |kernel: &Kernel| kernel.refuse_at(decl.ty, Why::Static);
        let builtins = signature.builtins();
        let (Some(reference), Some(access), Some(init)) =
            (builtins.ref_type, builtins.access, builtins.init)
        else {
            return Err(refuse(kernel));
        };
        if decl.kind != GlobalKind::Extern || decl.body.is_some() {
            return Err(refuse(kernel));
        }
        // The name is the address of the cell, a `Ref(T)`.
        let cx = Context::new();
        typing::is_type(kernel, &cx.erased(), cell.ty)?;
        let held = eval(kernel, &Env::new(), cell.ty)?;
        let declared = eval(kernel, &Env::new(), decl.ty)?;
        let address = Value::new(ValueKind::Global(
            reference,
            vec![Elim::App(vec![held.clone()])],
        ));
        if !conv(kernel, Lvl(0), &declared, &address)? {
            return Err(refuse(kernel));
        }
        // What it starts with is computed: a value form of `T`, or a
        // `const` that carries one. Nothing is in scope, so no key is.
        typing::check(kernel, &cx, cell.value, &held)?;
        if !typing::is_value_form(kernel, &cx, cell.value, Forms::Key)? {
            return Err(kernel.refuse_at(cell.value, Why::Static));
        }
        // The access is whole, with the content the cell starts with.
        if signature.static_of_access(cell.access) != Some(id) {
            return Err(refuse(kernel));
        }
        let Some(token) = signature.global(cell.access).copied() else {
            return Err(refuse(kernel));
        };
        if token.kind != GlobalKind::Extern || token.body.is_some() {
            return Err(refuse(kernel));
        }
        let value = eval(kernel, &Env::new(), cell.value)?;
        let content = Value::new(ValueKind::Ctor(init, vec![held.clone(), value]));
        let whole = Value::new(ValueKind::Part(BigUint::from(1u32), BigUint::from(1u32)));
        let at = Value::new(ValueKind::Global(id, Vec::new()));
        let expected = Value::new(ValueKind::Global(
            access,
            vec![Elim::App(vec![held, at, content, whole])],
        ));
        let found = eval(kernel, &Env::new(), token.ty)?;
        if !conv(kernel, Lvl(0), &found, &expected)? {
            return Err(kernel.refuse_at(token.ty, Why::Static));
        }
        terms.extend([cell.ty, cell.value]);
    }
    let allowed: Vec<(TermId, TermId)> = start_of_main(kernel, id)?
        .into_iter()
        .map(|(_, term, value, _)| (term, value))
        .collect();
    let held = |id: GlobalId| signature.static_of_access(id).is_some();
    let maker = signature.builtins().static_cell;
    only_bound(kernel, terms, &allowed, (&held, maker, Why::Static))
}
