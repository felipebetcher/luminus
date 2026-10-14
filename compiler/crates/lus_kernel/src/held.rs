//! What `main` holds and may leave (`lang.md` 4.2, 4.8; 2.2 for static
//! memory and the registers).
//!
//! Three kinds of token are declared values no name of a program reaches:
//! the `RootMask` of the first thread, the access to each cell of static
//! memory and the `Device` of each declared value. Each is in scope in
//! `main` from its first statement, as the value of one binding at the
//! start of the body, and `main` may leave it. A mention of one anywhere
//! else would be a second token of one thread, one cell or one register,
//! and is refused. The three are one rule; what differs between them is the
//! data of `Held`.
//!
//! `main` has the type `function (host: Host) -> (host)` and no other
//! (4.2). The core carries a name as a number, so the kernel is told which
//! global is `main`, and reads the bindings in that global only: another
//! function of that type that starts with the same bindings is refused.

use std::collections::BTreeSet;

use lus_core::ids::{GlobalId, LetId, Lvl, Origin, TermId, TypeConId};
use lus_core::signature::{GlobalKind, Signature};
use lus_core::term::Term;
use num_bigint::BigUint;

use crate::conv::conv;
use crate::ending::parts_and_defaults;
use crate::eval::{eval, whnf};
use crate::statics::{check_cell, points_to};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// A kind of token `main` holds from its first statement (`lang.md` 4.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Held {
    /// The `RootMask` of the first thread (4.8).
    Root,
    /// The access to a cell of static memory (2.2).
    Access,
    /// The `Device` of a declared value (2.2).
    Device,
}

impl Held {
    /// Every kind, in the order the kernel checks them.
    pub const ALL: [Held; 3] = [Held::Root, Held::Access, Held::Device];

    /// True when the global `id` is a token of this kind.
    fn holds(self, signature: &Signature, id: GlobalId) -> bool {
        match self {
            Held::Root => signature.builtins().first_root == Some(id),
            Held::Access => signature.static_of_access(id).is_some(),
            Held::Device => signature.value_of_device(id).is_some(),
        }
    }

    /// The refusal of a token of this kind where it may not stand.
    pub fn why(self) -> Why {
        match self {
            Held::Root => Why::Root,
            Held::Access => Why::Static,
            Held::Device => Why::Device,
        }
    }

    /// What makes a token of this kind, which no term calls: `memory.static`
    /// stands as the value of a definition at the top level, and that
    /// definition is the cell.
    fn maker(self, signature: &Signature) -> Option<GlobalId> {
        match self {
            Held::Access => signature.builtins().static_cell,
            Held::Root | Held::Device => None,
        }
    }

    /// True when `ty`, under `depth` locals, is the type of the token of
    /// this kind a binding at the start of `main` binds: `RootMask(first)`,
    /// an access at a cell of static memory, whatever it holds and whatever
    /// the part, or a `Device`, whatever its address and its part.
    pub fn is_bound_type(
        self,
        kernel: &mut Kernel,
        depth: Lvl,
        ty: &Value,
    ) -> Result<bool, Refusal> {
        match self {
            Held::Root => is_first_root(kernel, depth, ty),
            Held::Access => is_access(kernel, ty),
            Held::Device => is_device(kernel, ty),
        }
    }
}

/// The bindings at the start of the body of `main` in the global `id`, each
/// with the term it is, its value and the declared value it binds. The run
/// ends at the first binding of anything else. No other global has them.
fn start_of_main(
    kernel: &mut Kernel,
    id: GlobalId,
) -> Result<Vec<(LetId, TermId, TermId, GlobalId)>, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let Some(host) = signature.builtins().host else {
        return Ok(Vec::new());
    };
    if !kernel.is_main(id) {
        return Ok(Vec::new());
    }
    let Some(body) = signature.global(id).and_then(|decl| decl.body) else {
        return Ok(Vec::new());
    };
    let Some(Term::Lam(telescope, mut at)) = store.term(body) else {
        return Ok(Vec::new());
    };
    // `main` takes the `Host` and nothing else (`lang.md` 4.2).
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
        if !Held::ALL.iter().any(|kind| kind.holds(signature, bound)) {
            break;
        }
        out.push((let_id, at, data.value, bound));
        at = data.body;
    }
    Ok(out)
}

/// The bindings at the start of `main` in the global `id` that bind a token
/// of the kind `held`, each as its id, its term and its value. The
/// `RootMask` is bound by the first of them, around all the others.
fn bound_at_start(
    kernel: &mut Kernel,
    id: GlobalId,
    held: Held,
) -> Result<Vec<(LetId, TermId, TermId)>, Refusal> {
    let signature = kernel.signature;
    Ok(start_of_main(kernel, id)?
        .into_iter()
        .enumerate()
        .filter(|(index, (.., bound))| {
            held.holds(signature, *bound) && (held != Held::Root || *index == 0)
        })
        .map(|(_, (let_id, term, value, _))| (let_id, term, value))
        .collect())
}

/// The bindings at the start of `main` in the global `id`, each with the
/// kind of token it binds: inside the body of each, `main` may leave a
/// token of that kind.
pub fn bindings_of_main(kernel: &mut Kernel, id: GlobalId) -> Result<Vec<(LetId, Held)>, Refusal> {
    let mut out = Vec::new();
    for held in Held::ALL {
        let bound = bound_at_start(kernel, id, held)?;
        out.extend(bound.into_iter().map(|(let_id, ..)| (let_id, held)));
    }
    Ok(out)
}

/// True when `ty`, under `depth` locals, is `RootMask(first)`, the type of
/// the `RootMask` of the first thread.
fn is_first_root(kernel: &mut Kernel, depth: Lvl, ty: &Value) -> Result<bool, Refusal> {
    let builtins = kernel.signature.builtins();
    let (Some(root_mask), Some(first)) = (builtins.root_mask, builtins.first) else {
        return Ok(false);
    };
    let thread = Value::new(ValueKind::Global(first, Vec::new()));
    let expected = Value::new(ValueKind::Global(root_mask, vec![Elim::App(vec![thread])]));
    conv(kernel, depth, ty, &expected)
}

/// True when `ty` is the type of an access to a cell of static memory,
/// whatever the cell holds and whatever the part.
fn is_access(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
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

/// True when `ty` is the type of a `Device`, whatever its address and its
/// part.
fn is_device(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let Some(device) = kernel.signature.builtins().device else {
        return Ok(false);
    };
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(former, spine) = ty.kind() else {
        return Ok(false);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    Ok(*former == device && args.len() == 3)
}

/// True when `ty`, under `depth` locals, is the type of a token `main` may
/// leave at its `}` (`lang.md` 4.2): the `RootMask` of the first thread,
/// which ends with the thread; a token at an address inside a cell of
/// static memory; or a `Device`. A cell and a register do not end.
pub fn may_leave(kernel: &mut Kernel, depth: Lvl, ty: &Value) -> Result<bool, Refusal> {
    Ok(is_first_root(kernel, depth, ty)? || is_inside(kernel, ty)? || is_device(kernel, ty)?)
}

/// True when `ty` is the type of a token at an address inside a cell of
/// static memory: the access to the cell, to a field, to a cell or to a
/// range of it, or the `Shell` of a record there.
fn is_inside(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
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

/// What a mention found in a term is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mention {
    /// A token of the kind.
    Token(GlobalId),
    /// What makes one, called.
    Maker,
}

/// Refuses, in `terms`, a call of the maker of `held` and every mention of
/// a token of the kind `held` that is not the value of one of the bindings
/// `allowed`, each given as the term of the binding and its value. Every
/// part of every term is read, the erased ones too, and each mention is
/// counted where it stands. A token bound twice is refused at the second
/// binding.
fn only_bound(
    kernel: &Kernel,
    terms: Vec<TermId>,
    allowed: &[(TermId, TermId)],
    held: Held,
) -> Result<(), Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let why = held.why();
    let maker = held.maker(signature);
    let token_at = |term: TermId| match store.term(term) {
        Some(Term::Global(id)) if held.holds(signature, id) => Some(id),
        _ => None,
    };
    let mention = |holder: Term, part: TermId| match (holder, store.term(part)) {
        (Term::App(head, _), Some(Term::Global(id))) if head == part && Some(id) == maker => {
            Some(Mention::Maker)
        }
        _ => token_at(part).map(Mention::Token),
    };
    if let Some(&at) = terms.iter().find(|term| token_at(**term).is_some()) {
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
                Mention::Token(id) => {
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

/// Checks what the global `id` says of the tokens `main` holds, one kind
/// after the other: the declaration of each token of the kind it is, and
/// that its type and its body mention a token only as the value of a
/// binding at the start of `main`, once (`lang.md` 2.2, 2.15, 4.2, 4.8).
/// `former` is the type former the global is bound to, if any.
pub fn check_held(
    kernel: &mut Kernel,
    id: GlobalId,
    former: Option<TypeConId>,
) -> Result<(), Refusal> {
    kernel.global = id;
    let signature = kernel.signature;
    let Some(decl) = signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let own: Vec<TermId> = [Some(decl.ty), decl.body].into_iter().flatten().collect();
    for held in Held::ALL {
        let checked = check_kind(kernel, id, own.clone(), held);
        kernel.cache.clear();
        checked?;
        // The type former `id` is bound to mentions no `RootMask` either.
        if let (Held::Root, Some(former)) = (held, former) {
            check_former_root(kernel, former)?;
        }
    }
    Ok(())
}

/// The check of `check_held` for the kind `held`.
fn check_kind(
    kernel: &mut Kernel,
    id: GlobalId,
    mut terms: Vec<TermId>,
    held: Held,
) -> Result<(), Refusal> {
    match held {
        Held::Root if kernel.signature.builtins().first_root.is_none() => return Ok(()),
        Held::Root => {}
        Held::Access => terms.extend(check_cell(kernel, id)?),
        Held::Device => check_device(kernel, id)?,
    }
    let allowed: Vec<(TermId, TermId)> = bound_at_start(kernel, id, held)?
        .into_iter()
        .map(|(_, term, value)| (term, value))
        .collect();
    only_bound(kernel, terms, &allowed, held)
}

/// Checks the global `id` when it is the `Device` of a declared value
/// (`lang.md` 2.2, 4.2): a declared value of type `Device(value)`, whole,
/// where that value is a name with no body, of type `Ref(T)`, that is no
/// cell of static memory.
fn check_device(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    let signature = kernel.signature;
    let (Some(decl), Some(value)) = (signature.global(id).copied(), signature.value_of_device(id))
    else {
        return Ok(());
    };
    let refuse = |kernel: &Kernel| kernel.refuse_at(decl.ty, Why::Device);
    let (Some(device), Some(at)) = (signature.builtins().device, signature.global(value)) else {
        return Err(refuse(kernel));
    };
    // One value has one `Device`, and neither is defined.
    let declared =
        |kind: GlobalKind, body: Option<TermId>| kind == GlobalKind::Extern && body.is_none();
    if signature.device_of(value) != Some(id)
        || value == id
        || !declared(decl.kind, decl.body)
        || !declared(at.kind, at.body)
        || signature.static_cell(value).is_some()
        || signature.static_of_access(value).is_some()
        || signature.value_of_device(value).is_some()
    {
        return Err(refuse(kernel));
    }
    // The value is an address, and the `Device` is whole and at it.
    let Some(held) = points_to(kernel, value)? else {
        return Err(refuse(kernel));
    };
    let whole = Value::new(ValueKind::Part(BigUint::from(1u32), BigUint::from(1u32)));
    let at = Value::new(ValueKind::Global(value, Vec::new()));
    let expected = Value::new(ValueKind::Global(
        device,
        vec![Elim::App(vec![held, at, whole])],
    ));
    let found = eval(kernel, &Env::new(), decl.ty)?;
    if !conv(kernel, Lvl(0), &found, &expected)? {
        return Err(refuse(kernel));
    }
    Ok(())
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
    if signature.builtins().first_root.is_none() {
        return Ok(());
    }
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
    only_bound(kernel, terms, &[], Held::Root)
}
