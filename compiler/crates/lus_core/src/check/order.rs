//! The orders an atomic instruction admits (`lang.md` 4.10).
//!
//! An order is a key of its instruction, `order: constant MemoryOrder`, closed at
//! every call, and an order the instruction does not admit is LUS4026. One
//! closed where the call is written is judged there. One that rests on a key
//! of the function the call stands in is judged where that function is
//! called with its keys closed: the function is walked again with its keys
//! at those values, once per function and values, as it is compiled once per
//! values (`lang.md` 2.15), and what it refuses is reported at that call. A
//! call in an erased position runs nothing and chooses nothing, so it is not
//! judged.

use crate::region::Region;
use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigUint;

use super::action::{erased_part, running_parts_under};
use super::{CheckCode, CheckError, Datum};
use crate::eval::{Cx, callee_global, eval_at, force_at, gives_a_new_value};
use crate::value::{Env, Head, UnfoldHead, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, Name, Origin, StrId, TermId, TypeConId};
use lus_term::integer::IntegerType;
use lus_term::library::Known;
use lus_term::signature::Builtins;
use lus_term::term::{FixKind, Term};

/// A memory order, a constructor of `MemoryOrder` of `atomic.lus`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Order {
    Relaxed,
    Acquire,
    Release,
    AcquireRelease,
    Sequential,
}

impl Order {
    /// The name of its constructor.
    ///
    /// # Cost
    ///
    /// Constant: one match.
    pub fn name(self) -> &'static str {
        match self {
            Order::Relaxed => "Relaxed",
            Order::Acquire => "Acquire",
            Order::Release => "Release",
            Order::AcquireRelease => "AcquireRelease",
            Order::Sequential => "Sequential",
        }
    }

    /// The constructor as a program writes it.
    ///
    /// # Cost
    ///
    /// Constant: one match.
    pub fn written(self) -> &'static str {
        match self {
            Order::Relaxed => ".Relaxed",
            Order::Acquire => ".Acquire",
            Order::Release => ".Release",
            Order::AcquireRelease => ".AcquireRelease",
            Order::Sequential => ".Sequential",
        }
    }

    /// The order a constructor is, when it is one of `MemoryOrder`.
    ///
    /// # Cost
    ///
    /// Constant: reads the five constructors of `MemoryOrder` from the builtins and
    /// compares each with `ctor`.
    pub fn of(builtins: &Builtins, ctor: CtorId) -> Option<Order> {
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
        .find_map(|(known, order)| (known == Some(ctor)).then_some(order))
    }
}

/// What a read admits: a load, and the read of a compare and exchange that
/// found another value. Neither releases anything.
const READ: &[Order] = &[Order::Relaxed, Order::Acquire, Order::Sequential];
/// What a store admits: it acquires nothing.
const WRITE: &[Order] = &[Order::Relaxed, Order::Release, Order::Sequential];
/// What a fence admits: it orders something.
const FENCE: &[Order] = &[Order::Acquire, Order::Release, Order::Sequential];
/// What the store of a rising cell admits: it releases (`lang.md` 4.10).
const RISE: &[Order] = &[Order::Release, Order::Sequential];

/// The orders an instruction admits at one of its keys (`lang.md` 4.10), by
/// the place of the instruction in `Builtins::instructions` (`load`,
/// `store`, `compare_exchange`, `read_modify_write`, `fence`) and the place of the key
/// among its keys. `None` where any order is admitted: the `success` of a
/// compare and exchange, and the `order` of an update in place, whose other
/// key, `operation`, is no order.
///
/// # Cost
///
/// Constant: one match on the two places.
///
/// # Called by
///
/// [`Walk::call`], `lus_elab::call::orders_admitted`.
pub fn admitted(instruction: usize, key: usize) -> Option<&'static [Order]> {
    match (instruction, key) {
        (0, 0) | (2, 1) | (5, 0) => Some(READ),
        (1, 0) => Some(WRITE),
        (4, 0) => Some(FENCE),
        (6, 0) => Some(RISE),
        _ => None,
    }
}

/// The orders of [`admitted`] as an error lists them.
fn listed(orders: &'static [Order]) -> &'static str {
    if orders == READ {
        "`.Relaxed`, `.Acquire`, `.Sequential`"
    } else if orders == WRITE {
        "`.Relaxed`, `.Release`, `.Sequential`"
    } else {
        "`.Acquire`, `.Release`, `.Sequential`"
    }
}

/// An order an instruction does not admit, met in a function.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Refused {
    /// The instruction.
    instruction: GlobalId,
    /// Its key that takes the order.
    key: Name,
    /// The order it is given.
    order: Order,
    /// The orders it admits there.
    admitted: &'static [Order],
    /// Where the call of the instruction is written.
    at: Origin,
}

/// A closed value of a key, as two instances of one function are told
/// apart by.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum KeyForm {
    Ctor(CtorId, Vec<KeyForm>),
    TypeCon(TypeConId, Vec<KeyForm>),
    Tuple(Vec<KeyForm>),
    Nat(BigUint),
    Integer(IntegerType, u64),
    Str(StrId),
    /// The name of a definition, held as a value: an instance of a trait
    /// holds one in each field.
    Global(GlobalId),
}

/// One function at closed values of its keys.
type Instance = (GlobalId, Vec<KeyForm>);

/// What each function refuses at each value of its keys that the walks met,
/// kept across the groups of a run: a function is judged at one value once.
///
/// # Invariants
///
/// An entry of `instances` holds all that its function refuses at those keys:
/// an instance that met an open outer one is not stored, because it knows
/// only part of that. `open` is empty between two calls of [`check_global`]
/// and holds, during a walk, exactly the instances being walked, outermost
/// first.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Orders {
    instances: BTreeMap<Instance, Vec<Refused>>,
    /// The instances being walked, outermost first. One met again is of a
    /// cycle of forward declarations, whose instances are finite (LUS6004):
    /// its outermost walk finds all that the cycle refuses.
    open: Vec<Instance>,
    /// The definitions of a cycle refused with LUS6004: their instances
    /// have no last one, so no walk enters them.
    grown: BTreeSet<GlobalId>,
}

impl Orders {
    /// Says that the cycle `cycle` was refused with LUS6004, so that no walk
    /// enters an instance of it: one that grows at each call never ends.
    ///
    /// # Cost
    ///
    /// One insert into a set per member: logarithmic in its size.
    ///
    /// # Called by
    ///
    /// `lus_elab::passes::passes_of`.
    pub fn grown(&mut self, cycle: &[GlobalId]) {
        self.grown.extend(cycle.iter().copied());
    }
}

/// LUS4026 at each call in the body of a global that gives an instruction an
/// order it does not admit, itself or through a function called with its
/// keys closed there.
///
/// # Cost
///
/// Walks the body of the global once, reading each node's running parts with
/// [`running_parts_under`] and asking [`erased_part`] of each. At each call
/// of a function with keys it evaluates the key arguments with `eval_at`,
/// twice in a walk of an instance. A call with keys closed through the
/// caller's keys walks the callee again, once per distinct function and key
/// values: the answer is kept in [`Orders`] across calls of this function.
/// An instance that met an open outer instance is not kept, so it is walked
/// again where it is met outside. The cost is then the body of the global
/// plus the bodies of the instances it reaches, each once, and more for the
/// instances in a cycle of forward declarations.
///
/// # Mirrors
///
/// `lus_kernel::order::check_orders` checks this again: an atomic instruction
/// takes only the orders its list admits, through every instance (`lang.md`
/// 4.10).
///
/// # Called by
///
/// [`crate::check::erased::check_group`].
pub fn check_global<'r>(
    cx: &Cx<'r>,
    orders: &mut Orders,
    id: GlobalId,
) -> Result<Vec<CheckError>, CoreError> {
    let Some(body) = cx.signature().global(id).ok_or(CoreError::BadId)?.body() else {
        return Ok(Vec::new());
    };
    let mut walk = Walk {
        cx,
        orders,
        refused: None,
        lowest: usize::MAX,
        errors: Vec::new(),
    };
    walk.term(&Scope::default(), body, 0)?;
    Ok(walk.errors)
}

/// The variables in scope, each with the value it has in the function as
/// written, `plain`, and in the instance walked, `here`. The two differ only
/// at the keys of the function.
#[derive(Clone, Default)]
struct Scope<'r> {
    plain: Env<'r>,
    here: Env<'r>,
}

impl<'r> Scope<'r> {
    fn push(&self, region: &'r Region, plain: Value<'r>, here: Value<'r>) -> Scope<'r> {
        Scope {
            plain: self.plain.push(region, plain),
            here: self.here.push(region, here),
        }
    }

    /// One more variable that nothing defines.
    fn fresh(&self, region: &'r Region) -> Scope<'r> {
        let var = Value::var(self.here.level());
        self.push(region, var, var)
    }
}

struct Walk<'a, 'r> {
    cx: &'a Cx<'r>,
    orders: &'a mut Orders,
    /// In a walk of an instance, what it refuses. In the walk of a function
    /// as written, `None`: what it refuses is an error at once.
    refused: Option<Vec<Refused>>,
    /// The outermost open instance this walk met again, by its place in
    /// `Orders::open`.
    lowest: usize,
    errors: Vec<CheckError>,
}

impl<'r> Walk<'_, 'r> {
    /// Judges the calls that run in a term.
    fn term(&mut self, scope: &Scope<'r>, term: TermId, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let store = self.cx.store();
        let node = store.term(term).ok_or(CoreError::BadId)?;
        if let Term::App(fun, args) = node {
            self.call(scope, term, fun, store.terms(args), next)?;
            // A function the checker made around a body whose measure it
            // infers is entered at once with the binders of its definition,
            // keys among them (`lang.md` 2.14): it is walked with them.
            if let Some(Term::Fix(id)) = store.term(fun)
                && let data = store.fix_data(id).ok_or(CoreError::BadId)?
                && data.kind == FixKind::Function
            {
                let mut inner = scope.clone();
                for &arg in store.terms(args) {
                    self.term(scope, arg, next)?;
                    let plain = eval_at(self.cx, &scope.plain, arg, next)?;
                    let here = eval_at(self.cx, &scope.here, arg, next)?;
                    inner = inner.push(self.cx.region(), plain, here);
                }
                return self.term(&inner.fresh(self.cx.region()), data.body, next);
            }
        }
        let parts = running_parts_under(store, self.cx.signature(), node)?;
        for (at, (part, _, binders)) in parts.into_iter().enumerate() {
            if erased_part(self.cx, node, at)? {
                continue;
            }
            let inner = self.under(scope, node, at, binders, next)?;
            self.term(&inner, part, next)?;
        }
        Ok(())
    }

    /// The scope of the part at `at` of a node. A binding whose value is no
    /// new value names that value (`lang.md` 2.7), so an order bound to a
    /// name is read through it; every other binder is a variable.
    fn under(
        &self,
        scope: &Scope<'r>,
        node: Term,
        at: usize,
        binders: u32,
        rec: u32,
    ) -> Result<Scope<'r>, CoreError> {
        if let Term::Let(id) = node
            && at == 1
        {
            let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
            if !gives_a_new_value(self.cx, &scope.here, data.value, rec)? {
                let plain = eval_at(self.cx, &scope.plain, data.value, rec)?;
                let here = eval_at(self.cx, &scope.here, data.value, rec)?;
                return Ok(scope.push(self.cx.region(), plain, here));
            }
        }
        let mut inner = scope.clone();
        for _ in 0..binders {
            inner = inner.fresh(self.cx.region());
        }
        Ok(inner)
    }

    /// Judges one call: of an instruction, at each order it is given, or of
    /// a function with keys, at the values they are given.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::order::KeyCall` checks this again: a call of a global with
    /// keys, judged where it runs with its keys (`lang.md` 4.10).
    fn call(
        &mut self,
        scope: &Scope<'r>,
        term: TermId,
        fun: TermId,
        args: &[TermId],
        rec: u32,
    ) -> Result<(), CoreError> {
        // The callee is a global, or the definition a field of an instance
        // holds (`lang.md` 4.7).
        let callee = match self.cx.store().term(fun).ok_or(CoreError::BadId)? {
            Term::Global(id, ..) => Some(id),
            Term::Var(_) | Term::Proj(..) => {
                callee_global(self.cx, eval_at(self.cx, &scope.here, fun, rec)?, rec)?
            }
            _ => None,
        };
        let Some(id) = callee else {
            return Ok(());
        };
        if self.orders.grown.contains(&id) {
            return Ok(());
        }
        let keys = keys_of(self.cx, id)?;
        if keys.is_empty() {
            return Ok(());
        }
        let at = self.cx.store().origin(term).unwrap_or(Origin::CHECKER);
        let instructions = self.cx.signature().builtins().globals(Known::INSTRUCTIONS);
        if let Some(slot) = instructions.iter().position(|one| *one == Some(id)) {
            for (ordinal, &(place, key)) in keys.iter().enumerate() {
                let (Some(admitted), Some(&arg)) = (admitted(slot, ordinal), args.get(place))
                else {
                    continue;
                };
                let Some(value) = self.judged(scope, arg, rec)? else {
                    continue;
                };
                let Value::Ctor(ctor, _, ..) = force_at(self.cx, value, rec)? else {
                    continue;
                };
                let Some(order) = Order::of(self.cx.signature().builtins(), ctor) else {
                    continue;
                };
                if !admitted.contains(&order) {
                    let refused = Refused {
                        instruction: id,
                        key,
                        order,
                        admitted,
                        at,
                    };
                    self.refuse(refused, at, false);
                }
            }
            return Ok(());
        }
        // Every key closed in the instance, and one at least that rests on
        // the keys of the function walked: one closed as it is written was
        // judged where the function is walked as written.
        let mut forms = Vec::with_capacity(keys.len());
        let mut values = Vec::with_capacity(keys.len());
        let mut rests = self.refused.is_none();
        for &(place, _) in &keys {
            let Some(&arg) = args.get(place) else {
                return Ok(());
            };
            let here = eval_at(self.cx, &scope.here, arg, rec)?;
            let Some(form) = key_form(self.cx, &here, rec)? else {
                return Ok(());
            };
            if !rests {
                let plain = eval_at(self.cx, &scope.plain, arg, rec)?;
                rests = key_form(self.cx, &plain, rec)?.is_none();
            }
            forms.push(form);
            values.push(here);
        }
        if !rests {
            return Ok(());
        }
        for refused in self.instance((id, forms), &values, rec)? {
            self.refuse(refused, at, true);
        }
        Ok(())
    }

    /// The value of an order where it is judged in this walk: closed in the
    /// instance and, in the walk of an instance, resting on its keys as
    /// written.
    fn judged(
        &self,
        scope: &Scope<'r>,
        arg: TermId,
        rec: u32,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let here = eval_at(self.cx, &scope.here, arg, rec)?;
        if key_form(self.cx, &here, rec)?.is_none() {
            return Ok(None);
        }
        if self.refused.is_some() {
            let plain = eval_at(self.cx, &scope.plain, arg, rec)?;
            if key_form(self.cx, &plain, rec)?.is_some() {
                return Ok(None);
            }
        }
        Ok(Some(here))
    }

    /// What one instance refuses, walked once. `values` are its keys, in
    /// the order of its binders.
    fn instance(
        &mut self,
        instance: Instance,
        values: &[Value<'r>],
        rec: u32,
    ) -> Result<Vec<Refused>, CoreError> {
        if let Some(open) = self.orders.open.iter().position(|one| *one == instance) {
            self.lowest = self.lowest.min(open);
            return Ok(Vec::new());
        }
        if let Some(found) = self.orders.instances.get(&instance) {
            return Ok(found.clone());
        }
        let id = instance.0;
        let decl = *self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let Some(Term::Lam(telescope, body)) =
            decl.body().and_then(|body| self.cx.store().term(body))
        else {
            return Ok(Vec::new());
        };
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut scope = Scope::default();
        let mut given = values.iter();
        for binder in &binders {
            let var = Value::var(scope.here.level());
            let here = match binder.key {
                true => given.next().cloned().ok_or(CoreError::Malformed)?,
                false => var,
            };
            scope = scope.push(self.cx.region(), var, here);
        }
        let depth = self.orders.open.len();
        self.orders.open.push(instance.clone());
        let mut walk = Walk {
            cx: self.cx,
            orders: &mut *self.orders,
            refused: Some(Vec::new()),
            lowest: usize::MAX,
            errors: Vec::new(),
        };
        let walked = walk.term(&scope, body, rec);
        let (found, lowest) = (walk.refused.unwrap_or_default(), walk.lowest);
        self.orders.open.truncate(depth);
        walked?;
        // An instance that met an outer open one knows only part of what it
        // refuses: the outer walk holds the rest, and it is walked again
        // when it is met outside that walk.
        if lowest < depth {
            self.lowest = self.lowest.min(lowest);
        } else {
            self.orders.instances.insert(instance, found.clone());
        }
        Ok(found)
    }

    /// An order refused at `at`, the call where it is judged; `through`
    /// when that call is of a function whose instance refuses it.
    fn refuse(&mut self, refused: Refused, at: Origin, through: bool) {
        if let Some(found) = &mut self.refused {
            if !found.contains(&refused) {
                found.push(refused);
            }
            return;
        }
        let mut error = CheckError::new(at, CheckCode::OrderNotAdmitted)
            .with("instruction", Datum::Global(refused.instruction))
            .with("key", Datum::Name(refused.key))
            .with("order", Datum::Text(refused.order.written()))
            .with("admitted", Datum::Text(listed(refused.admitted)));
        if through && !refused.at.is_checker() {
            error = error.at(refused.at, "the call that takes the order");
        }
        if !self.errors.contains(&error) {
            self.errors.push(error);
        }
    }
}

/// The keys of a global, each with its place among the first binders its
/// type opens and its name (`lang.md` 2.15).
fn keys_of<'r>(cx: &Cx<'r>, id: GlobalId) -> Result<Vec<(usize, Name)>, CoreError> {
    let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
    let Some(Term::Pi(telescope, _, _)) = cx.store().term(decl.ty) else {
        return Ok(Vec::new());
    };
    let binders = cx.store().telescope(telescope).ok_or(CoreError::BadId)?;
    Ok(binders
        .iter()
        .enumerate()
        .filter(|(_, binder)| binder.key)
        .map(|(place, binder)| (place, binder.name))
        .collect())
}

/// The closed form of a value, or `None` when it rests on a variable or on
/// what the checker cannot compute.
fn key_form<'r>(cx: &Cx<'r>, value: &Value<'r>, rec: u32) -> Result<Option<KeyForm>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    // The name of a definition is held as it is written, and not as the
    // function it unfolds to.
    if let Value::Unfold(UnfoldHead::Global(id, ..), spine, _)
    | Value::Rigid(Head::Global(id, ..), spine) = value
        && spine.is_empty()
    {
        return Ok(Some(KeyForm::Global(*id)));
    }
    let all = |values: &[Value<'r>]| -> Result<Option<Vec<KeyForm>>, CoreError> {
        let mut forms = Vec::with_capacity(values.len());
        for one in values {
            match key_form(cx, one, next)? {
                Some(form) => forms.push(form),
                None => return Ok(None),
            }
        }
        Ok(Some(forms))
    };
    Ok(match force_at(cx, *value, next)? {
        Value::Ctor(id, args, ..) => all(&args)?.map(|forms| KeyForm::Ctor(id, forms)),
        Value::TypeCon(id, args, ..) => all(&args)?.map(|forms| KeyForm::TypeCon(id, forms)),
        Value::Tuple(_, fields) => all(&fields)?.map(KeyForm::Tuple),
        Value::Nat(n) => Some(KeyForm::Nat((*n).clone())),
        forced @ Value::Integer(..) => forced
            .as_integer()
            .map(|(ty, bits)| KeyForm::Integer(ty, bits)),
        Value::Str(id) => Some(KeyForm::Str(id)),
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_instruction_admits_the_orders_of_its_row() {
        // `load`, and the `failure` of `compare_exchange`, release nothing.
        assert_eq!(admitted(0, 0), Some(READ));
        assert_eq!(admitted(2, 1), Some(READ));
        // `store` acquires nothing, and a fence orders something.
        assert_eq!(admitted(1, 0), Some(WRITE));
        assert_eq!(admitted(4, 0), Some(FENCE));
        // The `success` of `compare_exchange` and the `order` of `read_modify_write` take
        // any order, and the `operation` of `read_modify_write` is no order.
        assert_eq!(admitted(2, 0), None);
        assert_eq!(admitted(3, 0), None);
        assert_eq!(admitted(3, 1), None);
        assert!(!READ.contains(&Order::Release) && !READ.contains(&Order::AcquireRelease));
        assert!(!WRITE.contains(&Order::Acquire) && !WRITE.contains(&Order::AcquireRelease));
        assert!(!FENCE.contains(&Order::Relaxed));
    }
}
