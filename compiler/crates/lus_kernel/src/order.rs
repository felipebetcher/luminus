//! The orders an atomic instruction admits (`lang.md` 4.10). An order is a
//! key, `order: constant MemoryOrder`, so it is closed at every call and chooses the
//! instruction (2.15). A load, and the `failure` of a compare and exchange,
//! admit `.Relaxed`, `.Acquire` and `.Sequential`; a store admits
//! `.Relaxed`, `.Release` and `.Sequential`; a fence admits `.Acquire`,
//! `.Release` and `.Sequential`; the `success` of a compare and exchange, an
//! add and a subtract admit any. An order outside its instruction's list is
//! refused at the call (`Why::MemoryOrder`).
//!
//! An order that rests on a key of the definition the call stands in is
//! judged where that definition is called: a definition is compiled once
//! per value of its keys (2.15), so each value its callers give is an
//! instance, read with the keys at those values. Keys stand on definitions
//! at the top level only, so the instances are those of globals. Typing
//! records each call of a global with keys, where it runs, with the values
//! of its keys ([`KeyCall`]), and a global the run was not given is typed
//! when a walk first reaches it. A call whose keys rest on no key of its
//! global is the root of a walk through the instances it reaches, each
//! instance read once. What is refused is the root, at its call. An erased
//! position runs nothing and chooses nothing, so a call there is not read.

use lus_term::store::Terms;
use std::collections::BTreeMap;

use lus_term::check::{CheckCode, CheckError, Datum};
use lus_term::ids::{CtorId, GlobalId, Lvl, Origin};
use lus_term::library::Known;

use crate::conv::conv;
use crate::eval::{binders, declared_type, substitute, whnf};
use crate::value::{Value, ValueKind};
use crate::{Kernel, Refusal, Why, matching};

/// How many instances one walk reads before it stops with `Why::Limit`. The
/// instances a call reaches are finite, since no key grows back into itself
/// along a cycle (`lang.md` 2.15, `crate::expansion`), but they may be
/// exponential in the calls: `f_i(n)` calling `f_{i+1}(2n)` and
/// `f_{i+1}(2n + 1)` reaches `2^d` of them. A program the kernel cannot
/// finish is not one it said yes to.
const INSTANCES: usize = 65_536;

/// A call of a global with keys, where it runs, as typing met it.
///
/// # Invariants
///
/// `keys` holds one value for each binder of `callee` that is a key, in the order
/// of the binders, and is not empty. Typing records it where the call runs, so a
/// call in an erased position is not here.
///
/// # Mirrors
///
/// `lus_core::check::order::Walk::call`, which judges the same call with its
/// keys for `lang.md` 4.10.
#[derive(Clone, Debug)]
pub struct KeyCall {
    /// The global called.
    pub callee: GlobalId,
    /// The value given to each key of the callee, in the order of its
    /// binders, among the locals of the global the call stands in.
    pub keys: Vec<Value>,
    /// Where the call stands.
    pub at: Origin,
}

/// The orders of `lang.md` 4.10, each by its constructor in the library.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Order {
    Relaxed,
    Acquire,
    Release,
    AcquireRelease,
    Sequential,
}

impl Order {
    /// The order as the source writes it.
    fn written(self) -> &'static str {
        match self {
            Order::Relaxed => ".Relaxed",
            Order::Acquire => ".Acquire",
            Order::Release => ".Release",
            Order::AcquireRelease => ".AcquireRelease",
            Order::Sequential => ".Sequential",
        }
    }
}

/// Checks the orders the calls of the global `id` give, and those of every
/// instance its calls reach with their keys closed (`Why::MemoryOrder`).
///
/// # Cost
///
/// One [`check_calls`] over the key calls typing recorded in `id`: for each one
/// whose keys rest on no key of `id`, a walk of the instances it reaches, each
/// instance of a global with its keys read once, up to 65 536 instances
/// ([`INSTANCES`]) before [`Why::Limit`]. An instance asks
/// [`crate::conv::conv`] to compare its keys with every instance of that global
/// read before it, so a walk of `n` instances of one global is quadratic in
/// `n`. A global the run did not type is typed here, by
/// [`crate::typing::check_global`], the first time a walk reaches it. The walk
/// keeps no table between calls: two globals that reach the same instance each
/// read it. Clears the caches before and after.
///
/// # Mirrors
///
/// `lus_core::check::order::check_global`, the orders of `lang.md` 4.10 at each
/// call and each instance it reaches.
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_orders<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    let checked = check_calls(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_calls<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    let calls = kernel.key_calls.get(&id).cloned().unwrap_or_default();
    let own = key_levels(kernel, id)?;
    let mut walk = Instances::default();
    for call in calls {
        // A key resting on a key of `id` is read at each instance of `id`.
        let rests = call
            .keys
            .iter()
            .any(|key| own.iter().any(|lvl| matching::mentions(key, *lvl)));
        if rests {
            continue;
        }
        if let Some(bad) = walk.admits(kernel, call.callee, &call.keys, call.at)? {
            return Err(refused(kernel, call.at, bad));
        }
    }
    Ok(())
}

/// An order an instruction does not admit: the instruction, the place of
/// its key among its binders, the order given, what it admits, and the call
/// of the instruction.
#[derive(Clone, Copy, Debug)]
struct Bad {
    instruction: GlobalId,
    key: usize,
    order: Order,
    admitted: &'static [Order],
    at: Origin,
}

/// LUS4026 at `at`, the call the walk started from (`lang.md` section 8).
fn refused<S: Terms>(kernel: &mut Kernel<'_, S>, at: Origin, bad: Bad) -> Refusal {
    let key = declared_type(kernel, bad.instruction, Origin::CHECKER)
        .and_then(|ty| whnf(kernel, &ty))
        .ok()
        .and_then(|ty| match ty.kind() {
            ValueKind::Pi(telescope, ..) => {
                let keys: Vec<_> = crate::eval::binders(kernel, telescope, Origin::CHECKER)
                    .ok()?
                    .into_iter()
                    .filter(|binder| binder.key)
                    .collect();
                keys.get(bad.key).map(|binder| binder.name)
            }
            _ => None,
        });
    let mut error = CheckError::new(at, CheckCode::OrderNotAdmitted)
        .with("instruction", Datum::Global(bad.instruction));
    if let Some(key) = key {
        error = error.with("key", Datum::Name(key));
    }
    error = error
        .with("order", Datum::Text(bad.order.written()))
        .with("admitted", Datum::Text(listed(bad.admitted)));
    if bad.at != at && !bad.at.is_checker() {
        error = error.at(bad.at, "the call that takes the order");
    }
    kernel.refuse_with(at, Why::Order, error)
}

/// The orders an instruction admits, as LUS4026 lists them.
fn listed(orders: &[Order]) -> &'static str {
    match orders {
        [Order::Relaxed, Order::Acquire, Order::Sequential] => {
            "`.Relaxed`, `.Acquire`, `.Sequential`"
        }
        [Order::Relaxed, Order::Release, Order::Sequential] => {
            "`.Relaxed`, `.Release`, `.Sequential`"
        }
        [Order::Acquire, Order::Release, Order::Sequential] => {
            "`.Acquire`, `.Release`, `.Sequential`"
        }
        [Order::Release, Order::Sequential] => "`.Release`, `.Sequential`",
        _ => "",
    }
}

/// The levels of the keys of the global `id` in its body: its binders are
/// its first locals.
fn key_levels<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<Vec<Lvl>, Refusal> {
    let ty = declared_type(kernel, id, Origin::CHECKER)?;
    let ty = whnf(kernel, &ty)?;
    let ValueKind::Pi(telescope, _, _) = ty.kind() else {
        return Ok(Vec::new());
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    Ok(list
        .iter()
        .zip(0u32..)
        .filter(|(binder, _)| binder.key)
        .map(|(_, at)| Lvl(at))
        .collect())
}

/// The instances one walk has read, by global, each with its keys and
/// whether every order it reaches is admitted. One still being read counts
/// as admitted: what it reaches is read where it was first met.
#[derive(Default)]
struct Instances {
    read: BTreeMap<GlobalId, Vec<Instance>>,
    count: usize,
}

/// One instance read: its keys, and the first order it reaches that is not
/// admitted.
type Instance = (Vec<Value>, Option<Bad>);

impl Instances {
    /// The first order the call of `callee` with the closed `keys`, at
    /// `at`, gives that its instruction does not admit, in it or in an
    /// instance it reaches; `None` when every one is admitted.
    fn admits<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        callee: GlobalId,
        keys: &[Value],
        at: Origin,
    ) -> Result<Option<Bad>, Refusal> {
        if let Some(admitted) = instruction(kernel, callee) {
            return Ok(
                orders_admitted(kernel, admitted, keys)?.map(|(key, order, admitted)| Bad {
                    instruction: callee,
                    key,
                    order,
                    admitted,
                    at,
                }),
            );
        }
        if let Some(known) = self.find(kernel, callee, keys)? {
            return Ok(known);
        }
        self.count += 1;
        if self.count > INSTANCES {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        }
        self.read
            .entry(callee)
            .or_default()
            .push((keys.to_vec(), None));
        let levels = key_levels(kernel, callee)?;
        let map: BTreeMap<Lvl, Value> = levels.into_iter().zip(keys.iter().cloned()).collect();
        let calls = calls_of(kernel, callee)?;
        for call in calls {
            let mut given = Vec::with_capacity(call.keys.len());
            for key in &call.keys {
                given.push(substitute(kernel, key, &map)?);
            }
            if let Some(bad) = self.admits(kernel, call.callee, &given, call.at)? {
                self.set(kernel, callee, keys, Some(bad))?;
                return Ok(Some(bad));
            }
        }
        Ok(None)
    }

    /// What the walk found of the instance of `callee` at `keys`, when it
    /// read it already.
    fn find<S: Terms>(
        &self,
        kernel: &mut Kernel<'_, S>,
        callee: GlobalId,
        keys: &[Value],
    ) -> Result<Option<Option<Bad>>, Refusal> {
        for (read, bad) in self.read.get(&callee).into_iter().flatten() {
            if same_keys(kernel, read, keys)? {
                return Ok(Some(*bad));
            }
        }
        Ok(None)
    }

    fn set<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        callee: GlobalId,
        keys: &[Value],
        admitted: Option<Bad>,
    ) -> Result<(), Refusal> {
        let Some(list) = self.read.get_mut(&callee) else {
            return Ok(());
        };
        for entry in list.iter_mut() {
            if same_keys(kernel, &entry.0, keys)? {
                entry.1 = admitted;
            }
        }
        Ok(())
    }
}

/// The calls with keys that typing met in the body of the global `id`. A
/// global the run was not given is typed here, the first time a walk reaches
/// it: the orders of an instance are judged wherever its definition stands,
/// so they do not hang on which definitions one run checks. Its refusal, if
/// it has one, names it.
///
/// The calls of a global typed by an earlier check are what that check left:
/// the global is noted in `kernel.depends`, and one typed here in
/// `kernel.typed_here`.
fn calls_of<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<Vec<KeyCall>, Refusal> {
    if kernel.typed.contains(&id) {
        kernel.depends.insert(id);
    } else {
        let global = kernel.global;
        let typed = crate::typing::check_global(kernel, id);
        kernel.global = global;
        kernel.typed_here.insert(id);
        typed?;
    }
    Ok(kernel.key_calls.get(&id).cloned().unwrap_or_default())
}

/// True when two lists of closed keys are the same values.
fn same_keys<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    left: &[Value],
    right: &[Value],
) -> Result<bool, Refusal> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (a, b) in left.iter().zip(right) {
        if !conv(kernel, Lvl(0), a, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}

const READ: &[Order] = &[Order::Relaxed, Order::Acquire, Order::Sequential];
const WRITE: &[Order] = &[Order::Relaxed, Order::Release, Order::Sequential];
const FENCE: &[Order] = &[Order::Acquire, Order::Release, Order::Sequential];
const RISE: &[Order] = &[Order::Release, Order::Sequential];

/// For an instruction of `lang.md` 4.10, the orders each of its keys
/// admits, in the order of its keys: `None` for a key that admits any.
fn instruction<S: Terms>(
    kernel: &Kernel<'_, S>,
    callee: GlobalId,
) -> Option<&'static [Option<&'static [Order]>]> {
    let at = kernel
        .signature
        .builtins()
        .globals(Known::INSTRUCTIONS)
        .iter()
        .position(|one| *one == Some(callee))?;
    // `load`, `store`, `compare_exchange` (`success`, then `failure`),
    // `read_modify_write` (`operation`, which is no order, then `order`), `fence`, `rise_load`,
    // and `rise_store`, which releases.
    Some(match at {
        0 | 5 => &[Some(READ)],
        1 => &[Some(WRITE)],
        2 => &[None, Some(READ)],
        3 => &[None, None],
        4 => &[Some(FENCE)],
        6 => &[Some(RISE)],
        _ => &[],
    })
}

/// True when each closed key of an instruction is an order its place
/// admits. A key that is no order constructor is not judged here: one
/// that rests on a key is read at each instance.
fn orders_admitted<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    admitted: &[Option<&'static [Order]>],
    keys: &[Value],
) -> Result<Option<NotAdmitted>, Refusal> {
    for (number, (allowed, key)) in admitted.iter().zip(keys).enumerate() {
        let Some(allowed) = allowed else {
            continue;
        };
        let normal = whnf(kernel, key)?;
        let ValueKind::Ctor(ctor, ..) = normal.kind() else {
            continue;
        };
        let Some(order) = order_of(kernel, *ctor) else {
            continue;
        };
        if !allowed.contains(&order) {
            return Ok(Some((number, order, allowed)));
        }
    }
    Ok(None)
}

/// A key an instruction is given an order it does not admit: its place
/// among the instruction's keys, the order, and what the key admits.
type NotAdmitted = (usize, Order, &'static [Order]);

/// The order the constructor `ctor` of `MemoryOrder` is.
fn order_of<S: Terms>(kernel: &Kernel<'_, S>, ctor: CtorId) -> Option<Order> {
    let builtins = kernel.signature.builtins();
    [
        (
            builtins.ctor(Known::AtomicMemoryOrderRelaxed),
            Order::Relaxed,
        ),
        (
            builtins.ctor(Known::AtomicMemoryOrderAcquire),
            Order::Acquire,
        ),
        (
            builtins.ctor(Known::AtomicMemoryOrderRelease),
            Order::Release,
        ),
        (
            builtins.ctor(Known::AtomicMemoryOrderAcquireRelease),
            Order::AcquireRelease,
        ),
        (
            builtins.ctor(Known::AtomicMemoryOrderSequential),
            Order::Sequential,
        ),
    ]
    .into_iter()
    .find(|(one, _)| *one == Some(ctor))
    .map(|(_, order)| order)
}
