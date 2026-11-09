//! The sets of `Type` binders the checker writes for each definition that
//! runs, which a call may not all give types of class `ghost` (`lang.md`
//! section 5, LUS6008).
//!
//! A generic body is checked with `T: Type` counting as `linear`, so it may
//! read a value whose type names `T`. At an instance that gives `T` a type
//! of class `ghost` the value is erased, and two reads then have nothing to
//! read: a value handed to an extern at a binder its signature holds in the
//! program, and a `match` of more than one arm, which reads a tag. A call of
//! a definition reads what the definition reads.
//!
//! The checker writes, for each definition, sets of its binders: an instance
//! that gives every binder of one set a type of class `ghost` erases a read.
//! The kernel checks that the sets cover every read of the body, as typing
//! met it where code runs: each way to give binders types of class `ghost`
//! that erases the read gives every binder of some set such a type. A set
//! more only refuses more calls, so the sets need not be the least ones, and
//! a cycle needs no rank: each read is covered on its own, and a read an
//! instance erases is reached by a finite chain of calls, each covered by
//! the next. A call that erases a set of its callee whatever the caller is
//! given is the writer's error, which the checker reports.
//!
//! Erasing more binders erases more, so the ways that erase are closed
//! upwards and only the largest ways that give no set whole need asking:
//! the binders but a least set that meets every set (Berge's transversals).
//!
//! A `match` whose type names a key may take one arm at an instance where
//! the generic body sees two: the checker gives it no set, and the backend
//! checks it where it lowers the instance. The kernel leaves out every
//! `match` whose type may name a key.

use std::collections::{BTreeMap, BTreeSet};

use lus_term::ids::{GlobalId, Lvl, Origin};
use lus_term::signature::GlobalKind;
use lus_term::store::Terms;
use lus_term::term::PiClass;

use crate::class::{self, Class4};
use crate::eval::{apply, binder_type, binders, eval, fresh, open, placeholders, whnf};
use crate::typing::{Context, Position};
use crate::value::{Closure, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// How many sets of binders a read may ask about: past it the read is a
/// limit of the kernel.
const MOST_ASKED: usize = 4096;

/// A read typing met where code runs, with the locals it stands under.
#[derive(Clone, Debug)]
pub(crate) struct Read {
    cx: Context,
    what: Reads,
    at: Origin,
}

/// What a read reads.
#[derive(Clone, Debug)]
enum Reads {
    /// A call of a global: an extern, or a definition with sets. The values
    /// of its arguments.
    Call(GlobalId, Vec<Value>),
    /// A `match` of more than one arm on a value of this type.
    Match(Value),
}

/// Notes a call of `fun` with the values `values`, which typing met in `cx`,
/// when it stands where code runs and calls an extern or a definition the
/// checker gave sets.
///
/// # Cost
///
/// One read of the callee's declaration and its sets, and a copy of the
/// context and the values.
///
/// # Called by
///
/// `crate::typing::app_type`.
pub(crate) fn note_call<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    callee: GlobalId,
    values: &[Value],
    at: Origin,
) {
    if !in_code(cx) {
        return;
    }
    let reads = match kernel.signature.global(callee).map(|decl| decl.kind) {
        Some(GlobalKind::Extern) => true,
        Some(GlobalKind::Def) => !sets_of(kernel, callee).is_empty(),
        None => false,
    };
    if reads {
        note(kernel, cx, Reads::Call(callee, values.to_vec()), at);
    }
}

/// Notes a `match` of `arms` arms on a value of type `ty`, which typing met
/// in `cx`, when it stands where code runs and has more than one arm.
///
/// # Cost
///
/// A copy of the context.
///
/// # Called by
///
/// `crate::typing::match_type`.
pub(crate) fn note_match<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    arms: usize,
    at: Origin,
) {
    if arms >= 2 && in_code(cx) {
        note(kernel, cx, Reads::Match(ty.clone()), at);
    }
}

/// True where what stands is code: a runtime position outside a tracked
/// function, which emits none.
fn in_code(cx: &Context) -> bool {
    cx.position() == Position::Runtime && !cx.in_tracked_function()
}

fn note<S: Terms>(kernel: &mut Kernel<'_, S>, cx: &Context, what: Reads, at: Origin) {
    kernel
        .held_reads
        .entry(kernel.global)
        .or_default()
        .push(Read {
            cx: cx.clone(),
            what,
            at,
        });
}

/// The sets the checker wrote of `id`, each a set of places of binders.
fn sets_of<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Vec<BTreeSet<u32>> {
    crate::note_info(id);
    kernel
        .info
        .held
        .get(id.index() as usize)
        .map(|sets| {
            sets.iter()
                .map(|set| set.binders.iter().copied().collect())
                .collect()
        })
        .unwrap_or_default()
}

/// Checks that the sets the checker wrote of `id` cover every read typing
/// met in its body, and that no call erases a set of its callee whatever
/// `id` is given.
///
/// # Errors
///
/// `Why::Held` where an instance erases a read that no set covers;
/// `Why::ErasedAtInstance` where a call gives the binders of a set of its
/// callee types of class `ghost` at every instance.
///
/// # Cost
///
/// For each read, one class of each type it reads at each of the largest
/// ways that give no set whole, which are as many as the least sets that
/// meet every set: one when the definition has no set. A call of a
/// definition asks this for each set of its callee.
///
/// # Called by
///
/// `crate::check_rest`.
pub(crate) fn check_instances<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
) -> Result<(), Refusal> {
    let Some(reads) = kernel.held_reads.remove(&id) else {
        return Ok(());
    };
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let ty = eval(kernel, &Env::new(), decl.ty)?;
    let ghosts = binder_ghosts(kernel, &ty)?;
    let keys: BTreeSet<u32> = ghosts.keys.iter().copied().collect();
    let free: BTreeSet<u32> = ghosts.types.keys().map(|level| level.0).collect();
    let claimed: Vec<BTreeSet<u32>> = sets_of(kernel, id)
        .into_iter()
        .filter(|set| set.is_subset(&free))
        .collect();
    let largest = largest_uncovered(&free, &claimed);
    if largest.len() > MOST_ASKED {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    for read in reads {
        match &read.what {
            Reads::Match(ty) => {
                if ty.names_any_of(&keys) {
                    continue;
                }
                let erases = |kernel: &mut Kernel<'_, S>, cx: &Context| erased(kernel, cx, ty);
                covered(kernel, &read, &ghosts, &largest, erases)?;
            }
            Reads::Call(callee, values) => {
                call(kernel, &read, *callee, values, &ghosts, &largest)?;
            }
        }
    }
    Ok(())
}

/// The binders of a definition that may be given a type of class `ghost`,
/// with the type each has then, and its keys.
struct Ghosts {
    types: BTreeMap<Lvl, Value>,
    keys: Vec<u32>,
}

/// The ghosts of a definition of type `ty`: a binder of type `Type` has
/// `ghost Type`, one of a family that gives `Type` a family that gives
/// `ghost Type`; any other is never given such a type.
fn binder_ghosts<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<Ghosts, Refusal> {
    let mut ghosts = Ghosts {
        types: BTreeMap::new(),
        keys: Vec::new(),
    };
    let ty = whnf(kernel, ty)?;
    let ValueKind::Pi(telescope, _, _) = ty.kind() else {
        return Ok(ghosts);
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut vars = Vec::with_capacity(list.len());
    for (place, binder) in list.iter().enumerate() {
        let level =
            Lvl(u32::try_from(place).map_err(|_| kernel.refuse(Origin::CHECKER, Why::Limit))?);
        let declared = binder_type(kernel, telescope, binder, &vars)?;
        if let Some(ghost) = ghostly(kernel, &declared, 0)? {
            ghosts.types.insert(level, ghost);
        }
        if binder.key {
            ghosts.keys.push(level.0);
        }
        vars.push(Value::var(level));
    }
    Ok(ghosts)
}

/// The type `ty` with the sort it ends in made `ghost`: `ghost Type` for
/// `Type`, and for a family, the family that gives it. `None` for a type
/// that ends in no bare `Type`.
fn ghostly<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    rec: u32,
) -> Result<Option<Value>, Refusal> {
    if rec >= lus_term::error::MAX_DEPTH {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    let ty = whnf(kernel, ty)?;
    match ty.kind() {
        ValueKind::Sort(level, lus_term::term::SortClass::Any) => Ok(Some(Value::new(
            ValueKind::Sort(*level, lus_term::term::SortClass::Zero),
        ))),
        ValueKind::Pi(telescope, closure, pi_class) => {
            let count = binders(kernel, telescope, Origin::CHECKER)?.len();
            let number =
                u32::try_from(count).map_err(|_| kernel.refuse(Origin::CHECKER, Why::Limit))?;
            let first = placeholders(kernel, number, Origin::CHECKER)?;
            let vars = fresh(first, count);
            let result = open(kernel, closure, &vars, Origin::CHECKER)?;
            let Some(ghost) = ghostly(kernel, &result, rec.saturating_add(1))? else {
                return Ok(None);
            };
            let body = Closure::Value {
                first,
                count: number,
                value: ghost,
            };
            Ok(Some(Value::new(ValueKind::Pi(
                telescope.clone(),
                body,
                *pi_class,
            ))))
        }
        _ => Ok(None),
    }
}

/// The largest sets of `free` that hold no set of `claimed` whole: `free`
/// but each least set that meets every set of `claimed`.
fn largest_uncovered(free: &BTreeSet<u32>, claimed: &[BTreeSet<u32>]) -> Vec<BTreeSet<u32>> {
    // Berge: the least sets that meet every set, one set at a time.
    let mut hitting: Vec<BTreeSet<u32>> = vec![BTreeSet::new()];
    for set in claimed {
        let mut next: Vec<BTreeSet<u32>> = Vec::new();
        for meets in &hitting {
            if !meets.is_disjoint(set) {
                next.push(meets.clone());
                continue;
            }
            for binder in set {
                let mut grown = meets.clone();
                grown.insert(*binder);
                next.push(grown);
            }
        }
        next.sort_by_key(BTreeSet::len);
        let mut least: Vec<BTreeSet<u32>> = Vec::new();
        for meets in next {
            if !least.iter().any(|smaller| smaller.is_subset(&meets)) {
                least.push(meets);
            }
        }
        hitting = least;
        if hitting.len() > MOST_ASKED {
            break;
        }
    }
    hitting
        .into_iter()
        .map(|meets| free.difference(&meets).copied().collect())
        .collect()
}

/// `cx` with each binder of `given` of the definition given its type of
/// class `ghost`.
fn given_ghosts(cx: &Context, ghosts: &Ghosts, given: &BTreeSet<u32>) -> Context {
    let types: BTreeMap<Lvl, Value> = ghosts
        .types
        .iter()
        .filter(|(level, _)| given.contains(&level.0))
        .map(|(level, ty)| (*level, ty.clone()))
        .collect();
    cx.retyped(&types)
}

/// Checks that each of the largest ways that give no set whole leaves the
/// read: `erases` says whether it erases it in a context. A read erased
/// with no binder given another type is erased at every instance: no
/// instance decides it, and the counting of the body judges it.
fn covered<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    read: &Read,
    ghosts: &Ghosts,
    largest: &[BTreeSet<u32>],
    mut erases: impl FnMut(&mut Kernel<'_, S>, &Context) -> Result<bool, Refusal>,
) -> Result<(), Refusal> {
    if erases(kernel, &read.cx)? {
        return Ok(());
    }
    for given in largest {
        let cx = given_ghosts(&read.cx, ghosts, given);
        if erases(kernel, &cx)? {
            return Err(kernel.refuse(read.at, Why::Held));
        }
    }
    Ok(())
}

/// True when a value of type `ty` is erased in `cx`.
fn erased<S: Terms>(kernel: &mut Kernel<'_, S>, cx: &Context, ty: &Value) -> Result<bool, Refusal> {
    Ok(class::class_of(kernel, cx, ty)? == Class4::Zero)
}

/// A call: an extern reads each argument its signature holds in the
/// program, and a definition reads what each of its sets says.
fn call<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    read: &Read,
    callee: GlobalId,
    values: &[Value],
    ghosts: &Ghosts,
    largest: &[BTreeSet<u32>],
) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.global(callee).copied() else {
        return Err(kernel.refuse(read.at, Why::Malformed));
    };
    let callee_ty = eval(kernel, &Env::new(), decl.ty)?;
    let callee_ty = whnf(kernel, &callee_ty)?;
    let ValueKind::Pi(telescope, _, pi_class) = callee_ty.kind() else {
        return Ok(());
    };
    let (telescope, pi_class) = (telescope.clone(), *pi_class);
    let list = binders(kernel, &telescope, read.at)?;
    if list.len() != values.len() {
        return Ok(());
    }
    match decl.kind {
        GlobalKind::Extern => {
            let held = held_in_program(kernel, &telescope, pi_class)?;
            for (place, binder) in list.iter().enumerate() {
                if !held.get(place).copied().unwrap_or(false) {
                    continue;
                }
                let earlier = values.get(..place).unwrap_or_default();
                let ty = binder_type(kernel, &telescope, binder, earlier)?;
                let erases = |kernel: &mut Kernel<'_, S>, cx: &Context| erased(kernel, cx, &ty);
                covered(kernel, read, ghosts, largest, erases)?;
            }
        }
        GlobalKind::Def => {
            for set in sets_of(kernel, callee) {
                // The type of each binder of the set, as the callee declares
                // it with the arguments before it.
                let mut given = Vec::with_capacity(set.len());
                for place in &set {
                    let at = *place as usize;
                    let (Some(binder), Some(value)) = (list.get(at), values.get(at)) else {
                        return Err(kernel.refuse(read.at, Why::Malformed));
                    };
                    let earlier = values.get(..at).unwrap_or_default();
                    let declared = binder_type(kernel, &telescope, binder, earlier)?;
                    given.push((value.clone(), declared));
                }
                let erases = |kernel: &mut Kernel<'_, S>, cx: &Context| {
                    for (value, declared) in &given {
                        if !erased_given(kernel, cx, value, declared, 0)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                };
                // Erased whatever the caller is given: the call is refused.
                if erases(kernel, &read.cx)? {
                    return Err(kernel.refuse(read.at, Why::ErasedAtInstance));
                }
                covered(kernel, read, ghosts, largest, erases)?;
            }
        }
    }
    Ok(())
}

/// True when `value`, given to a binder declared of type `declared`, is a
/// type of class `ghost` in `cx`, or a family that gives one.
fn erased_given<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
    declared: &Value,
    rec: u32,
) -> Result<bool, Refusal> {
    if rec >= lus_term::error::MAX_DEPTH {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    let declared = whnf(kernel, declared)?;
    match declared.kind() {
        ValueKind::Pi(telescope, closure, _) => {
            let (inner, vars) = class::open_binders(kernel, cx, telescope)?;
            let result = open(kernel, closure, &vars, Origin::CHECKER)?;
            let applied = apply(kernel, value, vars, Origin::CHECKER)?;
            erased_given(kernel, &inner, &applied, &result, rec.saturating_add(1))
        }
        _ => erased(kernel, cx, value),
    }
}

/// Which binders of an extern's type its signature holds in the program:
/// those of class `free` or `linear` there that are no key.
fn held_in_program<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    telescope: &crate::value::Telescope,
    pi_class: PiClass,
) -> Result<Vec<bool>, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let (inner, vars) = class::open_binders(kernel, &Context::new(), telescope)?;
    let mut found = Vec::with_capacity(list.len());
    for (place, binder) in list.iter().enumerate() {
        let earlier = vars.get(..place).unwrap_or_default();
        let ty = binder_type(kernel, telescope, binder, earlier)?;
        let declared = class::counting(kernel, &inner, binder.written, &ty)?;
        let held = match pi_class {
            PiClass::Tracked => class::held(lus_term::ids::Class::Tracked, declared),
            PiClass::Computed => declared,
            PiClass::Zero => lus_term::ids::Class::Zero,
        };
        found.push(
            !binder.key && matches!(held, lus_term::ids::Class::One | lus_term::ids::Class::Many),
        );
    }
    Ok(found)
}
