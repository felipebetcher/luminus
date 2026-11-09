//! What `main` holds and may leave (`lang.md` 4.2, 4.8; 2.2 for static
//! memory and the registers).
//!
//! Four kinds of token are declared values no name of a program reaches:
//! the `Mask` and the `Blocking` of the first thread, the access to each
//! cell of static memory and the `Device` of each declared value. Each is
//! in scope in `main` from its first statement, as the value of one
//! binding at the start of the body, and `main` may leave it. A mention of
//! one anywhere else would be a second token of one thread, one cell or one
//! register, and is refused. The four are one rule; what differs between
//! them is the data of `Held`.
//!
//! `main` has the type `function (host: Host(.Nil)) -> (host: Host(_))` and no other
//! (4.2). The core carries a name as a number, so the kernel is told which
//! global is `main`, and reads the bindings in that global only: another
//! function of that type that starts with the same bindings is refused.

use lus_term::store::Terms;
use std::collections::BTreeSet;

use lus_term::ids::{GlobalId, LetId, Lvl, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::{GlobalKind, Signature};
use lus_term::term::Term;

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::ending::{FormerTerm, former_terms, parts_and_defaults_into};
use crate::eval::{eval, whnf};
use crate::fx::FxSet;
use crate::statics::{check_cell, points_to};
use crate::typing::Context;
use crate::value::Few;
use crate::value::few;
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// A kind of token `main` holds from its first statement (`lang.md` 4.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Held {
    /// The `Mask` of the first thread (4.8).
    Root,
    /// The `Blocking` of the first thread (4.2).
    Blocking,
    /// The access to a cell of static memory (2.2).
    Access,
    /// The `Device` of a declared value (2.2).
    Device,
}

impl Held {
    /// Every kind, in the order the kernel checks them.
    pub const ALL: [Held; 4] = [Held::Root, Held::Blocking, Held::Access, Held::Device];

    /// True when the global `id` is a token of this kind.
    fn holds(self, signature: &Signature, id: GlobalId) -> bool {
        match self {
            Held::Root => signature.builtins().first_root() == Some(id),
            Held::Blocking => signature.builtins().first_blocking() == Some(id),
            Held::Access => signature.static_of_access(id).is_some(),
            Held::Device => signature.value_of_device(id).is_some(),
        }
    }

    /// The refusal of a token of this kind where it may not stand.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn why(self) -> Why {
        match self {
            Held::Root => Why::Root,
            Held::Blocking => Why::Blocking,
            Held::Access => Why::Static,
            Held::Device => Why::Device,
        }
    }

    /// What makes a token of this kind, which no term calls: `memory.static`
    /// stands as the value of a definition at the top level, and that
    /// definition is the cell.
    fn maker(self, signature: &Signature) -> Option<GlobalId> {
        match self {
            Held::Access => signature.builtins().global(Known::MemoryStatic),
            Held::Root | Held::Blocking | Held::Device => None,
        }
    }

    /// True when `ty`, under `depth` locals, is the type of the token of
    /// this kind a binding at the start of `main` binds: `Mask(first, .Top)`,
    /// `Blocking`, an access at a cell of static memory, whatever it holds
    /// and whatever the part, or a `Device`, whatever its address and its
    /// part.
    ///
    /// # Cost
    ///
    /// One test of the kind. The `Mask` costs one [`conv`] against a type built for
    /// the test; a `Blocking` one [`whnf`] of the type; an access costs two
    /// [`whnf`], one of the type and one of its address; a `Device` costs one
    /// [`whnf`] of the type.
    ///
    /// # Called by
    ///
    /// `crate::marks::Walk::count_term`.
    pub fn is_bound_type<S: Terms>(
        self,
        kernel: &mut Kernel<'_, S>,
        depth: Lvl,
        ty: &Value,
    ) -> Result<bool, Refusal> {
        match self {
            Held::Root => is_first_root(kernel, depth, ty),
            Held::Blocking => is_blocking(kernel, ty),
            Held::Access => is_access(kernel, ty),
            Held::Device => is_device(kernel, ty),
        }
    }
}

/// The bindings at the start of the body of `main` in the global `id`, each
/// with the term it is, its value and the declared value it binds. The run
/// ends at the first binding of anything else. No other global has them.
fn start_of_main<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
) -> Result<Vec<(LetId, TermId, TermId, GlobalId)>, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let Some(host) = signature.builtins().global(Known::EffectsHost) else {
        return Ok(Vec::new());
    };
    if !kernel.is_main(id) {
        return Ok(Vec::new());
    }
    let Some(body) = signature.global(id).and_then(|decl| decl.body()) else {
        return Ok(Vec::new());
    };
    let Some(Term::Lam(telescope, mut at)) = store.term(body) else {
        return Ok(Vec::new());
    };
    // `main` takes the `Host` with nothing done and nothing else (`lang.md`
    // 4.2).
    let Some([only]) = store.telescope(telescope) else {
        return Ok(Vec::new());
    };
    let taken = eval(kernel, &Env::new(), only.ty)?;
    if !is_host_at_start(kernel, &taken, host)? {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    while let Some(Term::Let(let_id)) = store.term(at) {
        let Some(data) = store.let_data(let_id) else {
            break;
        };
        let Some(Term::Global(bound, ..)) = store.term(data.value) else {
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

/// True when `ty` is `Host(.Nil)`: the `Host` before any effect, which
/// `main` takes (`lang.md` 4.2).
fn is_host_at_start<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    host: GlobalId,
) -> Result<bool, Refusal> {
    let Some(nil) = kernel.signature.builtins().ctor(Known::PreludeListNil) else {
        return Ok(false);
    };
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(id, spine, ..) = ty.kind() else {
        return Ok(false);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    let ([done], true) = (args.as_slice(), *id == host) else {
        return Ok(false);
    };
    let done = whnf(kernel, done)?;
    Ok(matches!(done.kind(), ValueKind::Ctor(ctor, ..) if *ctor == nil))
}

/// The bindings at the start of `main` in the global `id` that bind a token
/// of the kind `held`, each as its id, its term and its value. The four
/// kinds come in any order (`lang.md` 4.2).
fn bound_at_start<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    held: Held,
) -> Result<Vec<(LetId, TermId, TermId)>, Refusal> {
    let signature = kernel.signature;
    Ok(start_of_main(kernel, id)?
        .into_iter()
        .filter(|(.., bound)| held.holds(signature, *bound))
        .map(|(let_id, term, value, _)| (let_id, term, value))
        .collect())
}

/// The bindings at the start of the body of `main` in the global `id`, each
/// with the kind of token it binds: inside the body of each, `main` may leave a
/// token of that kind.
///
/// # Cost
///
/// Reads the start of `main` once for each of the three kinds, so three times
/// the cost of one reading: an [`eval`] of the type of the parameter, one
/// [`conv`] against `Host`, and a walk of the leading bindings. A global that is
/// not `main` returns before the [`eval`]. The reading is not kept between the
/// kinds.
///
/// # Mirrors
///
/// `lus_core::check::usage::Walk::binding`, the tokens the entry function holds
/// from its first statement, `lang.md` 4.2.
///
/// # Called by
///
/// `crate::marks::Walk::global`.
pub fn bindings_of_main<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
) -> Result<Vec<(LetId, Held)>, Refusal> {
    let mut out = Vec::new();
    for held in Held::ALL {
        let bound = bound_at_start(kernel, id, held)?;
        out.extend(bound.into_iter().map(|(let_id, ..)| (let_id, held)));
    }
    Ok(out)
}

/// True when `ty`, under `depth` locals, is `Mask(first, .Top)`, the type
/// of the `Mask` of the first thread with every invariant closed.
fn is_first_root<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    ty: &Value,
) -> Result<bool, Refusal> {
    let builtins = kernel.signature.builtins();
    let (Some(mask), Some(first), Some(top)) = (
        builtins.global(Known::InvariantMask),
        builtins.global(Known::InvariantFirst),
        builtins.ctor(Known::InvariantBoundTop),
    ) else {
        return Ok(false);
    };
    let thread = Value::new(ValueKind::Global(first, Few::new(), None));
    let top = Value::new(ValueKind::ctor(top, Few::new()));
    let expected = Value::new(ValueKind::Global(
        mask,
        few![Elim::App(few![thread, top])],
        None,
    ));
    conv(kernel, depth, ty, &expected)
}

/// True when `ty` is the type of an access to a cell of static memory,
/// whatever the cell holds and whatever the part.
fn is_access<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<bool, Refusal> {
    let Some(access) = kernel.signature.builtins().global(Known::MemoryAccess) else {
        return Ok(false);
    };
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(former, spine, ..) = ty.kind() else {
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
        ValueKind::Global(cell, spine, ..)
            if spine.is_empty() && kernel.signature.static_cell(*cell).is_some()
    ))
}

/// True when `ty` is `Blocking` of `effects.lus`.
///
/// # Cost
///
/// One [`whnf`] of the type.
///
/// # Mirrors
///
/// `lus_core::check::usage::Walk::is_first_root`, which takes a `Blocking`
/// as a token `main` may leave (`lang.md` 4.2).
///
/// # Called by
///
/// [`Held::is_bound_type`], [`may_leave`].
fn is_blocking<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<bool, Refusal> {
    let Some(blocking) = kernel.signature.builtins().global(Known::EffectsBlocking) else {
        return Ok(false);
    };
    let ty = whnf(kernel, ty)?;
    Ok(
        matches!(ty.kind(), ValueKind::Global(former, spine, ..) if *former == blocking && spine.is_empty()),
    )
}

/// True when `ty` is the type of a `Device`, whatever its address and its
/// part.
fn is_device<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<bool, Refusal> {
    let Some(device) = kernel.signature.builtins().type_con(Known::DeviceDevice) else {
        return Ok(false);
    };
    let ty = whnf(kernel, ty)?;
    let ValueKind::TypeCon(former, args, ..) = ty.kind() else {
        return Ok(false);
    };
    Ok(*former == device && args.len() == 3)
}

/// True when `ty`, under `depth` locals, is the type of a token `main` may
/// leave at its `}` (`lang.md` 4.2): the `Mask` and the `Blocking` of the
/// first thread, which end with the thread; a token at an address inside a
/// cell of static memory; or a `Device`. A cell and a register do not end.
///
/// # Cost
///
/// Up to four tests in turn: a [`conv`] for the `Mask`, one [`whnf`] for a
/// `Blocking`, then for an address inside static memory one [`whnf`] of the
/// type and one for each step outwards from the address to its cell, linear in
/// the nesting of the address, then one [`whnf`] for a `Device`.
///
/// # Mirrors
///
/// `lus_core::check::usage::Walk::is_first_root`, the tokens the entry function
/// may leave at its closing brace, `lang.md` 4.2.
///
/// # Called by
///
/// `crate::marks::Walk::may_be_left`.
pub fn may_leave<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    ty: &Value,
) -> Result<bool, Refusal> {
    Ok(is_first_root(kernel, depth, ty)?
        || is_blocking(kernel, ty)?
        || is_inside(kernel, ty)?
        || is_device(kernel, ty)?)
}

/// True when `ty` is the type of a token at an address inside a cell of
/// static memory: the access to the cell, to a field, to a cell or to a
/// range of it, or the `Shell` of a record there.
fn is_inside<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<bool, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let Some((_, at, _)) = cell_token(kernel, ty)? else {
        return Ok(false);
    };
    let mut at = whnf(kernel, &at)?;
    // Each step goes one address outwards: from a field to its record, and
    // from a cell or a range to its array.
    loop {
        let outer = match at.kind() {
            ValueKind::Global(cell, spine, ..) if spine.is_empty() => {
                return Ok(kernel.signature.static_cell(*cell).is_some());
            }
            ValueKind::FieldAt(record, _) | ValueKind::ArmAt(record, ..) => record.clone(),
            // A cell, a range, or the same address at another type
            // (`lang.md` 2.10): each names its base third.
            ValueKind::Global(step, spine, ..)
                if Some(*step) == builtins.global(Known::MemoryAtCell)
                    || Some(*step) == builtins.global(Known::MemoryAtOffset)
                    || Some(*step) == builtins.global(Known::MemoryRetype) =>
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

/// True when `ty` is the type of a token at an address inside a cell of
/// static memory, an access or a `Shell`, whose content is neither `.Uninitialized`
/// nor of a type of class `free`. `lang.md` 4.2, "What `main` may leave": a
/// cell of static memory left at the `}` of `main` holds `.Uninitialized` or a
/// content of class `free`, the condition the end of the cell of a local asks.
/// A content the kernel cannot read as `.Uninitialized` is taken as full.
///
/// # Cost
///
/// One [`whnf`] of the type, the walk of [`is_inside`] outwards from the
/// address, one [`whnf`] of the content, and one class walk of the type of
/// the cell where the content is not `.Uninitialized`.
///
/// # Mirrors
///
/// `lus_core::check::usage::Walk::static_that_dies`, what a cell of static
/// memory may hold at the end of main (`lang.md` 4.2).
///
/// # Called by
///
/// `crate::marks::Walk::may_be_left`.
pub fn dies_in_static<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    if !is_inside(kernel, ty)? {
        return Ok(false);
    }
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let Some((cell_ty, _, content)) = cell_token(kernel, ty)? else {
        return Ok(false);
    };
    let content = whnf(kernel, &content)?;
    if let ValueKind::Ctor(ctor, ..) = content.kind()
        && Some(*ctor) == builtins.ctor(Known::PreludeContentUninitialized)
    {
        return Ok(false);
    }
    Ok(class::class_of(kernel, cx, &cell_ty)? != Class4::Many)
}

/// The cell of static memory whose access `ty` is: the global its address
/// names (`lang.md` 4.2), for what LUS4006 shows.
///
/// # Cost
///
/// One [`cell_token`] and one [`whnf`] of the address.
pub(crate) fn static_cell<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<GlobalId>, Refusal> {
    let Some((_, at, _)) = cell_token(kernel, ty)? else {
        return Ok(None);
    };
    // The address names the cell before it unfolds to its value.
    if let ValueKind::Global(id, ..) = at.kind() {
        return Ok(Some(*id));
    }
    Ok(match whnf(kernel, &at)?.kind() {
        ValueKind::Global(id, ..) => Some(*id),
        _ => None,
    })
}

/// The type, the address and the content of `ty` when it is an access,
/// `Access(T, at, content, part)`, or a shell, `Shell(T, at, content, part,
/// taken)` (`lang.md` 2.10): each states those three first.
fn cell_token<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<(Value, Value, Value)>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(former, spine, ..) = ty.kind() else {
        return Ok(None);
    };
    let arity = if Some(*former) == builtins.global(Known::MemoryAccess) {
        4
    } else if Some(*former) == builtins.global(Known::MemoryShell) {
        6
    } else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    Ok(match args.as_slice() {
        [cell_ty, at, content, ..] if args.len() == arity => {
            Some((cell_ty.clone(), at.clone(), content.clone()))
        }
        _ => None,
    })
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
fn only_bound<S: Terms>(
    kernel: &Kernel<'_, S>,
    terms: Vec<TermId>,
    allowed: &[(TermId, TermId)],
    held: Held,
) -> Result<(), Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let why = held.why();
    let maker = held.maker(signature);
    let token_at = |term: TermId| match store.term(term) {
        Some(Term::Global(id, ..)) if held.holds(signature, id) => Some(id),
        _ => None,
    };
    // The head of a call is its first part. It is told by its place, since
    // an argument may be the same node as the head.
    let mention = |holder: Term, place: usize, part: TermId| match (holder, store.term(part)) {
        (Term::App(..), Some(Term::Global(id, ..))) if place == 0 && Some(id) == maker => {
            Some(Mention::Maker)
        }
        _ => token_at(part).map(Mention::Token),
    };
    if let Some(&at) = terms.iter().find(|term| token_at(**term).is_some()) {
        return Err(kernel.refuse_at(at, why));
    }
    let mut bound: BTreeSet<GlobalId> = BTreeSet::new();
    let mut seen: FxSet<TermId> = FxSet::default();
    let mut todo = terms;
    let mut parts = Vec::new();
    while let Some(holder) = todo.pop() {
        if !seen.insert(holder) {
            continue;
        }
        let Some(term) = store.term(holder) else {
            continue;
        };
        if parts_and_defaults_into(store, signature, term, &mut parts).is_none() {
            continue;
        }
        let mut value_taken = false;
        for (place, part) in parts.iter().enumerate() {
            let Some(found) = mention(term, place, part.term) else {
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
///
/// # Cost
///
/// One walk over every distinct term of the type and the body to find the
/// globals they mention, then, for each of the three kinds, the checks of the
/// declaration ([`crate::statics::check_cell`] or the one of a `Device`), the
/// start of `main` read again, and, only when the global mentions a token of
/// the kind or its maker, one more walk over every distinct term. So at most
/// four walks of the global, linear in its size each. It clears the cache of the
/// kernel after each kind, so what one kind evaluated is evaluated again by the
/// next. The type former, when there is one, adds [`check_former_held`].
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_held<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    former: Option<TypeConId>,
) -> Result<(), Refusal> {
    kernel.global = id;
    let signature = kernel.signature;
    let Some(decl) = signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let own: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
    let mentioned = globals_in(kernel, own.clone());
    for held in Held::ALL {
        let checked = check_kind(kernel, id, own.clone(), &mentioned, held);
        kernel.cache.clear();
        checked?;
    }
    // The type former `id` is bound to mentions none of the four either.
    match former {
        Some(former) => check_former_held(kernel, former),
        None => Ok(()),
    }
}

/// The check of `check_held` for the kind `held`. `mentioned` are the
/// globals `terms` mention.
fn check_kind<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    mut terms: Vec<TermId>,
    mentioned: &FxSet<GlobalId>,
    held: Held,
) -> Result<(), Refusal> {
    let mut more = Vec::new();
    match held {
        Held::Root if kernel.signature.builtins().first_root().is_none() => return Ok(()),
        Held::Root => {}
        Held::Blocking if kernel.signature.builtins().first_blocking().is_none() => return Ok(()),
        Held::Blocking => {}
        Held::Access => more = check_cell(kernel, id)?,
        Held::Device => check_device(kernel, id)?,
    }
    let allowed: Vec<(TermId, TermId)> = bound_at_start(kernel, id, held)?
        .into_iter()
        .map(|(_, term, value)| (term, value))
        .collect();
    // Only a mention of a token of the kind or of its maker is refused, so
    // terms that mention none have nothing to walk for.
    let signature = kernel.signature;
    let maker = held.maker(signature);
    if more.is_empty()
        && !mentioned
            .iter()
            .any(|&global| held.holds(signature, global) || Some(global) == maker)
    {
        return Ok(());
    }
    terms.extend(more);
    only_bound(kernel, terms, &allowed, held)
}

/// The globals `terms` mention, in every part [`only_bound`] reads.
fn globals_in<S: Terms>(kernel: &Kernel<'_, S>, terms: Vec<TermId>) -> FxSet<GlobalId> {
    let store = kernel.store;
    let mut found = FxSet::default();
    let mut seen: FxSet<TermId> = FxSet::default();
    let mut todo = terms;
    let mut parts = Vec::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = store.term(at) else {
            continue;
        };
        if let Term::Global(id, ..) = term {
            found.insert(id);
        }
        if parts_and_defaults_into(store, kernel.signature, term, &mut parts).is_some() {
            todo.extend(parts.iter().map(|part| part.term));
        }
    }
    found
}

/// Checks the global `id` when it is the `Device` of a declared value
/// (`lang.md` 2.2, 4.2): a definition of type `Device(value)`, whole, whose
/// value is the constructor of `Device` at that type, that address and the
/// part 1, where `value` is a name with no body, of type `Pointer(T)`, that is
/// no cell of static memory.
fn check_device<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    let signature = kernel.signature;
    let (Some(decl), Some(value)) = (signature.global(id).copied(), signature.value_of_device(id))
    else {
        return Ok(());
    };
    let refuse = |kernel: &Kernel<'_, S>| kernel.refuse_at(decl.ty, Why::Device);
    let (Some(device), Some(ctor), Some(at)) = (
        signature.builtins().type_con(Known::DeviceDevice),
        signature.builtins().ctor(Known::DeviceDeviceDevice),
        signature.global(value),
    ) else {
        return Err(refuse(kernel));
    };
    // One value has one `Device`; the value is declared, and the `Device`
    // is defined.
    let declared =
        |kind: GlobalKind, body: Option<TermId>| kind == GlobalKind::Extern && body.is_none();
    let (Some(body), GlobalKind::Def) = (decl.body(), decl.kind) else {
        return Err(refuse(kernel));
    };
    if signature.device_of(value) != Some(id)
        || value == id
        || !declared(at.kind, at.body())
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
    let whole = crate::forms::whole(kernel, Origin::CHECKER)?;
    let at = Value::new(ValueKind::Global(value, Few::new(), None));
    let params = few![held, at, whole];
    let expected = Value::new(ValueKind::type_con(device, params.clone()));
    let found = eval(kernel, &Env::new(), decl.ty)?;
    if !conv(kernel, Lvl(0), &found, &expected)? {
        return Err(refuse(kernel));
    }
    // Its value is the constructor at the parameters of that type, and no
    // field: the one `Device` made outside `device.lus`.
    let made = Value::new(ValueKind::ctor(ctor, params));
    let found = eval(kernel, &Env::new(), body)?;
    if !conv(kernel, Lvl(0), &found, &made)? {
        return Err(refuse(kernel));
    }
    Ok(())
}

/// Checks that the type former `id` mentions no token `main` holds: no
/// `Mask` of the first thread, no access to a cell of static memory and
/// no `Device`, and calls no `memory.static`. They stand at the start of
/// `main` and nowhere else (`lang.md` 4.2), and a former is not `main`: its
/// parameters and indices, and the fields and indices of its constructors,
/// are read.
///
/// # Cost
///
/// Three walks, one for each kind of token, each over every distinct term of
/// the parameters, the indices, and the fields and indices of the constructors
/// of the former; so linear in the size of the former, three times.
///
/// # Called by
///
/// [`check_held`], [`crate::check_former`].
pub fn check_former_held<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId) -> Result<(), Refusal> {
    let Some(found) = former_terms(kernel.store, kernel.signature, id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let terms: Vec<TermId> = found
        .into_iter()
        .filter_map(|found| match found {
            FormerTerm::Term { term, .. } => Some(term),
            FormerTerm::NoTelescope(_) | FormerTerm::NoCtor => None,
        })
        .collect();
    for held in Held::ALL {
        only_bound(kernel, terms.clone(), &[], held)?;
    }
    Ok(())
}
