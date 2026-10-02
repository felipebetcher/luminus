//! Evaluation: a term under an environment becomes a value, and a value
//! becomes its weak head normal form. Evaluation is structural; a call of a
//! transparent global or `Fix` unfolds, a `match` on a constructor or a `Nat`
//! literal takes its branch, a machine extern of `machine.lus` on literals
//! reduces to the value its equation names (`lang.md` 2.15), and everything
//! else is stuck.
//!
//! `eval` never unfolds a global or a `Fix`: a call of one is kept as a head
//! and a spine, and `whnf` unfolds it when its head matters. So conversion
//! can compare two calls of one function by their arguments first.

use std::collections::{BTreeMap, HashMap};

use std::rc::Rc;

use lus_core::ids::{CtorId, DecidedId, FixId, GlobalId, Lvl, MatchId, Origin, PlaceId};
use lus_core::ids::{TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, FixKind, Form, Place, Term, Unfold, Written};
use num_bigint::BigUint;

use crate::level::Level;
use crate::value::{Closure, Elim, Env, FIRST_PLACEHOLDER, MemoryHead, PlaceValue, Spine};
use crate::value::{Made, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// How many steps one outermost `eval`, `whnf` or `conv` may take. A step is
/// a reduction (an unfolding of a global or a `Fix`, a beta step, a `match`
/// taken, a projection, a literal rule) or one comparison of `conv`.
pub const MAX_STEPS: u64 = 1_000_000;

/// How deep evaluation, conversion and typing may recurse into each other. It
/// is the core's own limit on the depth of a term.
pub const MAX_DEPTH: u32 = 10_000;

/// What `whnf` has computed, by term and environment identity, and the
/// counters of the limits. It lives for the check of one global and is the
/// only cache of the kernel: a cache of conversion could close a relation
/// that is not transitive.
#[derive(Debug, Default)]
pub struct Cache {
    /// The weak head normal form of a term under an environment, keyed by
    /// the term and the address of the environment. The environment is kept
    /// with the value, so the address cannot be reused while the entry lives.
    whnf: BTreeMap<(u32, usize), (Env, Value)>,
    /// How deep the kernel has recursed.
    depth: u32,
    /// How many steps the outermost `eval`, `whnf` or `conv` running has
    /// taken.
    steps: u64,
    /// How many `eval`, `whnf`, `conv` and substitutions are running, one
    /// inside the other. The steps are counted from zero when the first one
    /// starts.
    busy: u32,
    /// How many variables of closures have been handed out. It is never
    /// reset, so two closures never share one.
    placeholders: u32,
    /// True once the variables of closures ran out. Every step of the kernel
    /// then refuses with `Why::Limit`, since a closure could share a variable
    /// with another.
    exhausted: bool,
    /// The equalities of levels that the conversion running has found. They
    /// reach the level graph only when the conversion says yes.
    pub(crate) levels: Vec<(Level, Level)>,
    /// How many conversions are running, one inside the other.
    pub(crate) conv_nesting: u32,
    /// The place that asked for the conversion running, which the level
    /// constraints it finds name.
    pub(crate) place: Origin,
}

impl Cache {
    /// A cache that holds nothing.
    pub fn new() -> Self {
        Cache::default()
    }

    /// Forgets everything, when the check of a global ends.
    pub fn clear(&mut self) {
        self.whnf.clear();
        self.depth = 0;
        self.steps = 0;
        self.busy = 0;
        self.levels.clear();
        self.conv_nesting = 0;
        self.place = Origin::CHECKER;
    }

    /// How many terms and environments have their weak head normal form kept.
    pub fn len(&self) -> usize {
        self.whnf.len()
    }

    /// True when nothing is kept.
    pub fn is_empty(&self) -> bool {
        self.whnf.is_empty()
    }

    /// `count` variables that stand for binders inside a `Closure::Value`,
    /// the first of which is returned. They are the kernel's alone. When
    /// they run out, the next step of the kernel refuses with `Why::Limit`;
    /// `placeholders` refuses at once.
    pub fn placeholders(&mut self, count: u32) -> Lvl {
        let first = FIRST_PLACEHOLDER.checked_add(self.placeholders);
        let next = self.placeholders.checked_add(count);
        // The last variable handed out is `first + count - 1`, and it has to
        // be a level.
        let last = first.and_then(|first| first.checked_add(count.saturating_sub(1)));
        match (first, next, last) {
            (Some(first), Some(next), Some(_)) => {
                self.placeholders = next;
                Lvl(first)
            }
            _ => {
                self.exhausted = true;
                Lvl(u32::MAX)
            }
        }
    }
}

/// `count` variables that stand for binders inside a `Closure::Value`, the
/// first of which is returned, or `Why::Limit` when they ran out.
pub fn placeholders(kernel: &mut Kernel, count: u32, at: Origin) -> Result<Lvl, Refusal> {
    let first = kernel.cache.placeholders(count);
    if kernel.cache.exhausted {
        return Err(kernel.refuse(at, Why::Limit));
    }
    Ok(first)
}

/// One step deeper, or `Why::Limit` past `MAX_DEPTH`. Every recursive
/// function of the kernel goes through this and `leave`, so no input can
/// exhaust the stack below that depth.
pub(crate) fn enter(kernel: &mut Kernel, at: Origin) -> Result<(), Refusal> {
    if kernel.cache.depth >= MAX_DEPTH || kernel.cache.exhausted {
        return Err(kernel.refuse(at, Why::Limit));
    }
    kernel.cache.depth += 1;
    Ok(())
}

/// One step back up.
pub(crate) fn leave(kernel: &mut Kernel) {
    kernel.cache.depth = kernel.cache.depth.saturating_sub(1);
}

/// The start of an `eval`, a `whnf`, a `conv` or a substitution. The first
/// one to start counts its steps from zero, and the ones it runs count
/// against the same limit.
pub(crate) fn begin(kernel: &mut Kernel) {
    if kernel.cache.busy == 0 {
        kernel.cache.steps = 0;
    }
    kernel.cache.busy = kernel.cache.busy.saturating_add(1);
}

/// The end of what `begin` started.
pub(crate) fn end(kernel: &mut Kernel) {
    kernel.cache.busy = kernel.cache.busy.saturating_sub(1);
}

/// Counts one step against `MAX_STEPS`, or refuses with `Why::Limit` past
/// it. A program the kernel cannot finish is not one it said yes to.
pub(crate) fn step(kernel: &mut Kernel, at: Origin) -> Result<(), Refusal> {
    kernel.cache.steps = kernel.cache.steps.saturating_add(1);
    if kernel.cache.steps > MAX_STEPS {
        return Err(kernel.refuse(at, Why::Limit));
    }
    Ok(())
}

/// The place of a term, for a refusal.
fn place(kernel: &Kernel, term: TermId) -> Origin {
    kernel.store.origin(term).unwrap_or(Origin::CHECKER)
}

// ---- evaluation ---------------------------------------------------------------

/// Evaluates `term` under `env`. A `match` with no branch for its scrutinee
/// refuses with `Why::NoBranch`, and a term past the limits with
/// `Why::Limit`.
pub fn eval(kernel: &mut Kernel, env: &Env, term: TermId) -> Result<Value, Refusal> {
    let at = place(kernel, term);
    enter(kernel, at)?;
    begin(kernel);
    let value = eval_term(kernel, env, term, at);
    end(kernel);
    leave(kernel);
    value
}

fn eval_term(kernel: &mut Kernel, env: &Env, term: TermId, at: Origin) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(node) = store.term(term) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let value = match node {
        Term::Form(id) => {
            let Some(form) = store.form(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            eval_form(kernel, env, form, at)?
        }
        Term::Array(elem, len) => {
            let elem = eval(kernel, env, elem)?;
            let len = eval(kernel, env, len)?;
            Value::new(ValueKind::Array(elem, len))
        }
        Term::Ref(ty, cell) => {
            let ty = eval(kernel, env, ty)?;
            Value::new(ValueKind::Ref(ty, eval_place(kernel, env, cell, at)?))
        }
        Term::Mut(ty, cell) => {
            let ty = eval(kernel, env, ty)?;
            Value::new(ValueKind::Mut(ty, eval_place(kernel, env, cell, at)?))
        }
        Term::Lend(kind, cell) => {
            Value::new(ValueKind::Lent(kind, eval_place(kernel, env, cell, at)?))
        }
        Term::Place(cell) => Value::new(ValueKind::Place(eval_place(kernel, env, cell, at)?)),
        // A read of a cell whose twin is full is the value in it; with no
        // twin, or an empty one, the read waits (`lang.md` 2.10).
        Term::Read(cell) => {
            let cell = eval_place(kernel, env, cell, at)?;
            read_cell(kernel, env, cell)
        }
        Term::Write(cell, written) => {
            let cell = eval_place(kernel, env, cell, at)?;
            let written = eval(kernel, env, written)?;
            Value::new(ValueKind::Memory(
                MemoryHead::Write(cell, written),
                Vec::new(),
            ))
        }
        // The content of the cell a pointer or a lend points to is the twin
        // in scope, and waits when there is none.
        Term::Val(pointer) => {
            let inner = eval_place(kernel, env, pointer, at)?;
            let cell = env.resolve(&PlaceValue::Val(Rc::new(inner)));
            match env.twin(&cell) {
                Some(twin) => twin,
                None => {
                    let head = match env.waited_on(&cell) {
                        Some(lvl) => MemoryHead::ValAt(cell, Value::var(lvl)),
                        None => MemoryHead::Val(cell),
                    };
                    Value::new(ValueKind::Memory(head, Vec::new()))
                }
            }
        }
        // `[a, b]` is the prelude's `List` of them.
        Term::List(elem, items) => {
            let elem = eval(kernel, env, elem)?;
            let (Some(nil), Some(cons)) = (
                kernel.signature.builtins().nil,
                kernel.signature.builtins().cons,
            ) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let mut values = Vec::with_capacity(items.len() as usize);
            for &item in store.terms(items) {
                values.push(eval(kernel, env, item)?);
            }
            let mut list = make_ctor(kernel, nil, vec![elem.clone()], at)?;
            for item in values.into_iter().rev() {
                list = make_ctor(kernel, cons, vec![elem.clone(), item, list], at)?;
            }
            list
        }
        // `[e; n]` is the prelude's `replicate`.
        Term::Repeat(elem, item, count) => {
            let Some(replicate) = kernel.signature.builtins().replicate else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let elem = eval(kernel, env, elem)?;
            let item = eval(kernel, env, item)?;
            let count = eval(kernel, env, count)?;
            let head = Value::new(ValueKind::Global(replicate, Vec::new()));
            apply(kernel, &head, vec![elem, count, item], at)?
        }
        // A `const` is its value form: typing checked that the term computes
        // to it, and the term itself never runs (`lang.md` 2.15).
        Term::Const(_, form) => eval(kernel, env, form)?,
        Term::Var(ix) => match env.get(ix) {
            Some(value) => value.clone(),
            None => return Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Global(id) => Value::new(ValueKind::Global(id, Vec::new())),
        Term::TypeCon(id) => Value::new(ValueKind::TypeCon(id, Vec::new())),
        Term::Ctor(id) => make_ctor(kernel, id, Vec::new(), at)?,
        Term::Meta(_) => return Err(kernel.refuse(at, Why::Meta)),
        Term::Sort(level, class) => {
            Value::new(ValueKind::Sort(kernel.levels.of_core(level), class))
        }
        Term::Pi(telescope, body, class) => Value::new(ValueKind::Pi(
            Telescope::of_term(env.clone(), telescope),
            Closure::Term {
                env: env.clone(),
                term: body,
            },
            class,
        )),
        Term::Lam(telescope, body) => Value::new(ValueKind::Lam(
            Telescope::of_term(env.clone(), telescope),
            Closure::Term {
                env: env.clone(),
                term: body,
            },
        )),
        Term::App(fun, args) => {
            let fun = eval(kernel, env, fun)?;
            let mut values = Vec::with_capacity(args.len() as usize);
            for &arg in store.terms(args) {
                values.push(eval(kernel, env, arg)?);
            }
            apply(kernel, &fun, values, at)?
        }
        Term::Let(id) => {
            let Some(data) = store.let_data(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let value = eval(kernel, env, data.value)?;
            let inner = bind(kernel, env, value, data.twin_of, at)?;
            eval(kernel, &inner, data.body)?
        }
        Term::TupleTy(telescope, class) => Value::new(ValueKind::TupleTy(
            Telescope::of_term(env.clone(), telescope),
            class,
        )),
        Term::Tuple(_, fields) => {
            let mut values = Vec::with_capacity(fields.len() as usize);
            for &field in store.terms(fields) {
                values.push(eval(kernel, env, field)?);
            }
            Value::new(ValueKind::Tuple(values))
        }
        Term::Proj(base, field, _) => {
            let base = eval(kernel, env, base)?;
            project(kernel, &base, field, at)?
        }
        Term::Match(id) => {
            let Some(data) = store.match_data(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let scrutinee = eval(kernel, env, data.scrutinee)?;
            take_apart(kernel, &scrutinee, id, env, at)?
        }
        Term::Fix(id) => Value::new(ValueKind::Fix(id, env.clone(), Vec::new())),
        Term::Nat(id) => match store.nat(id) {
            Some(number) => Value::new(ValueKind::Nat(number.clone())),
            None => return Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::U64(number) => Value::new(ValueKind::U64(number)),
        // The kernel has no rule yet for a literal of an integer type that
        // is not `u64` (`lang.md` 2.11).
        Term::Integer(..) => return Err(kernel.refuse(at, Why::NotBuilt)),
        Term::Str(id) => Value::new(ValueKind::Str(id)),
        Term::Decided(id) => Value::new(ValueKind::Decided(id, Vec::new())),
    };
    Ok(value)
}

/// A built-in form of memory under `env` (`lang.md` 2.10, 2.11). A form
/// that makes or takes a token never reduces, and gives a new value each
/// time it stands, as a call that is no term does (rule 6 of 1.3).
fn eval_form(kernel: &mut Kernel, env: &Env, form: Form, at: Origin) -> Result<Value, Refusal> {
    let store = kernel.store;
    Ok(match form {
        Form::Part(numerator, denominator) => {
            let part = match (store.nat(numerator), store.nat(denominator)) {
                (Some(numerator), Some(denominator)) => {
                    crate::forms::part_value(numerator, denominator)
                }
                _ => None,
            };
            match part {
                Some(part) => part,
                None => return Err(kernel.refuse(at, Why::Malformed)),
            }
        }
        Form::Cell(_) | Form::End(..) | Form::Cut(_) | Form::Mend(..) => new_value(kernel, at)?,
        Form::Frame(cell) => Value::new(ValueKind::Frame(eval(kernel, env, cell)?)),
        Form::Field(record, field, _) => {
            Value::new(ValueKind::FieldAt(eval(kernel, env, record)?, field))
        }
        Form::Bytes(id) => Value::new(ValueKind::Bytes(id)),
        Form::Frozen(id) => Value::new(ValueKind::FrozenStr(id)),
    })
}

/// A constructor applied to `args`, with `zero` read as `Nat(0)` and `succ`
/// of a literal as the next literal (`lang.md` 2.11). Each of those is a step.
fn make_ctor(
    kernel: &mut Kernel,
    id: CtorId,
    args: Vec<Value>,
    at: Origin,
) -> Result<Value, Refusal> {
    let builtins = kernel.signature.builtins();
    if builtins.zero == Some(id) && args.is_empty() {
        step(kernel, at)?;
        return Ok(Value::new(ValueKind::Nat(BigUint::ZERO)));
    }
    if builtins.succ == Some(id)
        && let [pred] = args.as_slice()
        && let ValueKind::Nat(number) = pred.kind()
    {
        let next = number + 1u32;
        step(kernel, at)?;
        return Ok(Value::new(ValueKind::Nat(next)));
    }
    Ok(Value::new(ValueKind::Ctor(id, args)))
}

/// How many parameters the type of a constructor has, and how many fields
/// the constructor has.
pub fn ctor_shape(kernel: &Kernel, id: CtorId) -> Option<(usize, usize)> {
    let decl = kernel.signature.ctor(id)?;
    let owner = kernel.signature.type_con(decl.type_con)?;
    let params = kernel.store.telescope(owner.params)?.len();
    let fields = kernel.store.telescope(decl.fields)?.len();
    Some((params, fields))
}

/// How many parameters and indices a type former takes.
fn type_con_arity(kernel: &Kernel, id: TypeConId) -> Option<usize> {
    let decl = kernel.signature.type_con(id)?;
    let params = kernel.store.telescope(decl.params)?.len();
    let indices = kernel.store.telescope(decl.indices)?.len();
    Some(params + indices)
}

/// The stuck value `value` with `rest` waiting after its spine, as `apply`,
/// `project` and `take_apart` would leave it one by one; `None` when the
/// value is not stuck, is a loop with no state that a call of nothing
/// gives back as it is, or is an action about to be called, whose call is a
/// new value.
fn push_all(kernel: &Kernel, value: &Value, rest: &[Elim]) -> Option<Value> {
    if matches!(rest.first(), Some(Elim::App(_))) && is_bare_action(kernel, value) {
        return None;
    }
    let grow = |spine: &Spine| {
        let mut spine = spine.clone();
        spine.extend(rest.iter().cloned());
        spine
    };
    let kind = match value.kind() {
        ValueKind::Var(lvl, spine) => ValueKind::Var(*lvl, grow(spine)),
        ValueKind::Global(id, spine) => ValueKind::Global(*id, grow(spine)),
        ValueKind::Fix(id, env, spine) => {
            if spine.is_empty() && is_stateless_loop(kernel, *id) {
                return None;
            }
            ValueKind::Fix(*id, env.clone(), grow(spine))
        }
        ValueKind::Decided(id, spine) => ValueKind::Decided(*id, grow(spine)),
        ValueKind::Memory(head, spine) => ValueKind::Memory(head.clone(), grow(spine)),
        _ => return None,
    };
    Some(Value::new(kind))
}

/// How many eliminations wait on the head of a stuck value.
fn spine_len(value: &Value) -> usize {
    match value.kind() {
        ValueKind::Var(_, spine)
        | ValueKind::Global(_, spine)
        | ValueKind::Fix(_, _, spine)
        | ValueKind::Decided(_, spine)
        | ValueKind::Memory(_, spine) => spine.len(),
        _ => 0,
    }
}

/// A value with one more elimination waiting on its head, when its head is
/// stuck; `None` when the value is not stuck.
fn push_elim(value: &Value, elim: Elim) -> Option<Value> {
    let grow = |spine: &Spine| {
        let mut spine = spine.clone();
        spine.push(elim.clone());
        spine
    };
    let kind = match value.kind() {
        ValueKind::Var(lvl, spine) => ValueKind::Var(*lvl, grow(spine)),
        ValueKind::Global(id, spine) => ValueKind::Global(*id, grow(spine)),
        ValueKind::Fix(id, env, spine) => ValueKind::Fix(*id, env.clone(), grow(spine)),
        ValueKind::Decided(id, spine) => ValueKind::Decided(*id, grow(spine)),
        ValueKind::Memory(head, spine) => ValueKind::Memory(head.clone(), grow(spine)),
        _ => return None,
    };
    Some(Value::new(kind))
}

/// `fun` called with `args`. A function substitutes; a constructor or a type
/// former takes the arguments it still waits for; a stuck head keeps the
/// call in its spine.
pub fn apply(
    kernel: &mut Kernel,
    fun: &Value,
    args: Vec<Value>,
    at: Origin,
) -> Result<Value, Refusal> {
    match fun.kind() {
        ValueKind::Lam(telescope, closure) => {
            let count = binders(kernel, telescope, at)?.len();
            if count != args.len() {
                return Err(kernel.refuse(at, Why::Arity));
            }
            step(kernel, at)?;
            open_call(kernel, telescope, closure, &args, at)
        }
        ValueKind::Ctor(id, taken) => {
            let Some((params, fields)) = ctor_shape(kernel, *id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            if taken.len() + args.len() > params + fields {
                return Err(kernel.refuse(at, Why::Arity));
            }
            let mut all = taken.clone();
            all.extend(args);
            make_ctor(kernel, *id, all, at)
        }
        ValueKind::TypeCon(id, taken) => {
            let Some(arity) = type_con_arity(kernel, *id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            if taken.len() + args.len() > arity {
                return Err(kernel.refuse(at, Why::Arity));
            }
            let mut all = taken.clone();
            all.extend(args);
            Ok(Value::new(ValueKind::TypeCon(*id, all)))
        }
        // A loop with no state is its result where it is written (`lang.md`
        // 2.14), so its name called with nothing is that same result.
        ValueKind::Fix(id, _, spine)
            if args.is_empty() && spine.is_empty() && is_stateless_loop(kernel, *id) =>
        {
            Ok(fun.clone())
        }
        // A call of an action never reduces, and what it gives is a new
        // value that only its result type speaks of: two calls with the same
        // arguments are two calls (rule 6 of `lang.md` 1.3).
        _ if is_bare_action(kernel, fun) => new_value(kernel, at),
        _ => match push_elim(fun, Elim::App(args)) {
            Some(value) => Ok(value),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
    }
}

/// True when `value` is an action with nothing waiting on it: the next call
/// of it is no term (rule 6 of `lang.md` 1.3).
fn is_bare_action(kernel: &Kernel, value: &Value) -> bool {
    matches!(
        value.kind(),
        ValueKind::Global(id, spine) if spine.is_empty() && kernel.signature.is_action(*id)
    )
}

/// A value no other value is: a variable of the kernel's own, which no
/// context and no closure holds. It is what a call that is no term gives.
pub(crate) fn new_value(kernel: &mut Kernel, at: Origin) -> Result<Value, Refusal> {
    Ok(Value::var(placeholders(kernel, 1, at)?))
}

/// True when the `Fix` is a loop with no binder: the term stands for the
/// loop running, not for a function.
pub fn is_stateless_loop(kernel: &Kernel, id: FixId) -> bool {
    kernel.store.fix_data(id).is_some_and(|data| {
        data.kind == FixKind::Loop && kernel.store.telescope_len(data.telescope) == 0
    })
}

/// The field `field` of `value`: of a tuple, of a constructor applied to its
/// fields. On a stuck head the projection waits in its spine.
pub fn project(
    kernel: &mut Kernel,
    value: &Value,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    let picked = match value.kind() {
        ValueKind::Tuple(fields) => fields.get(field as usize).cloned(),
        ValueKind::Ctor(id, args) => match ctor_shape(kernel, *id) {
            Some((params, fields)) if args.len() == params + fields => {
                args.get(params + field as usize).cloned()
            }
            _ => None,
        },
        _ => {
            return match push_elim(value, Elim::Proj(field)) {
                Some(value) => Ok(value),
                None => Err(kernel.refuse(at, Why::Malformed)),
            };
        }
    };
    match picked {
        Some(value) => {
            step(kernel, at)?;
            Ok(value)
        }
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// The `match` `id`, under `env`, on `scrutinee`: the branch of its
/// constructor with the fields in the environment, the `zero` or `succ`
/// branch of a literal, the branch of a tuple, or the catch-all. On a stuck
/// head the `match` waits in its spine.
pub fn take_apart(
    kernel: &mut Kernel,
    scrutinee: &Value,
    id: MatchId,
    env: &Env,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(data) = store.match_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let branches = store.branches(data.branches);
    let taken = match scrutinee.kind() {
        ValueKind::Ctor(ctor, args) => {
            let Some((params, _)) = ctor_shape(kernel, *ctor) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let fields = args.get(params..).unwrap_or(&[]);
            branches
                .iter()
                .find(|branch| branch.ctor == Some(*ctor))
                .map(|branch| (branch.body, branch.hypotheses, fields.to_vec(), Some(*ctor)))
        }
        ValueKind::Nat(number) => {
            let builtins = kernel.signature.builtins();
            let (ctor, fields) = if *number == BigUint::ZERO {
                (builtins.zero, Vec::new())
            } else {
                let pred = number - 1u32;
                (builtins.succ, vec![Value::new(ValueKind::Nat(pred))])
            };
            branches
                .iter()
                .find(|branch| ctor.is_some() && branch.ctor == ctor)
                .map(|branch| (branch.body, branch.hypotheses, fields, None))
        }
        ValueKind::Tuple(fields) => branches
            .iter()
            .find(|branch| branch.ctor.is_none())
            .map(|branch| (branch.body, branch.hypotheses, fields.clone(), None)),
        _ => {
            return match push_elim(scrutinee, Elim::Match(id, env.clone())) {
                Some(value) => Ok(value),
                None => Err(kernel.refuse(at, Why::Malformed)),
            };
        }
    };
    match (taken, data.default) {
        (Some((body, hypotheses, fields, owner)), _) => {
            step(kernel, at)?;
            // The body stands under the fields and then the hypotheses of
            // its branch (`lang.md` 2.6).
            // The fields of a constructor are twins when their binders say so:
            // a pattern that binds a pointer binds its content with it.
            let env = match owner.and_then(|ctor| kernel.signature.ctor(ctor)) {
                Some(decl) => {
                    let list = match store.telescope(decl.fields) {
                        Some(list) => list.to_vec(),
                        None => return Err(kernel.refuse(at, Why::Malformed)),
                    };
                    extend_twins(kernel, env, &list, &fields, at)?
                }
                None => env.extend(&fields),
            };
            let proofs = crate::matching::proofs(kernel, &env, hypotheses, at)?;
            eval(kernel, &env.extend(&proofs), body)
        }
        (None, Some(default)) => {
            step(kernel, at)?;
            eval(kernel, env, default)
        }
        (None, None) => Err(kernel.refuse_at(data.scrutinee, Why::NoBranch)),
    }
}

/// Runs the eliminations of a spine on a value, first one first.
pub fn replay(
    kernel: &mut Kernel,
    value: Value,
    spine: &[Elim],
    at: Origin,
) -> Result<Value, Refusal> {
    let mut value = value;
    for (number, elim) in spine.iter().enumerate() {
        // On a stuck head every elimination waits in its spine, so the rest
        // is added at once and the spine is copied once.
        if let Some(stuck) = push_all(kernel, &value, spine.get(number..).unwrap_or(&[])) {
            return Ok(stuck);
        }
        value = match elim {
            Elim::App(args) => apply(kernel, &value, args.clone(), at)?,
            Elim::Proj(field) => project(kernel, &value, *field, at)?,
            Elim::Match(id, env) => take_apart(kernel, &value, *id, env, at)?,
        };
    }
    Ok(value)
}

// ---- cells and twins ------------------------------------------------------------

/// The place `id` under `env`: every part evaluated, and a `Val` of a
/// variable that holds a lend replaced by the cell the lend names (`lang.md`
/// 4.6).
pub fn eval_place(
    kernel: &mut Kernel,
    env: &Env,
    id: PlaceId,
    at: Origin,
) -> Result<PlaceValue, Refusal> {
    let Some(node) = kernel.store.place(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    enter(kernel, at)?;
    let done = eval_place_node(kernel, env, node, at);
    leave(kernel);
    done
}

/// The place `node` under `env`, as [`eval_place`] reads a place of the store.
pub fn eval_place_node(
    kernel: &mut Kernel,
    env: &Env,
    node: Place,
    at: Origin,
) -> Result<PlaceValue, Refusal> {
    Ok(match node {
        Place::Cell(ix) => match Lvl::of_index(Lvl(env.len()), ix) {
            Some(lvl) => PlaceValue::Cell(env.cell_of(lvl)),
            None => return Err(kernel.refuse(at, Why::Malformed)),
        },
        Place::Abstract(ix) => match env.get(ix) {
            // A call gives the place its callee names by a variable: the
            // variable then stands for the cell itself.
            Some(value) => match value.kind() {
                ValueKind::Place(cell) => cell.clone(),
                _ => PlaceValue::Abstract(value.clone()),
            },
            None => return Err(kernel.refuse(at, Why::Malformed)),
        },
        Place::Val(inner) => {
            let inner = eval_place(kernel, env, inner, at)?;
            env.resolve(&PlaceValue::Val(Rc::new(inner)))
        }
        Place::Proj(inner, field, _) => {
            PlaceValue::Proj(Rc::new(eval_place(kernel, env, inner, at)?), field)
        }
        Place::Index(inner, index) => {
            let inner = eval_place(kernel, env, inner, at)?;
            PlaceValue::Index(Rc::new(inner), eval(kernel, env, index)?)
        }
        Place::Term(term) => {
            let value = eval(kernel, env, term)?;
            let value = whnf(kernel, &value)?;
            match value.kind() {
                ValueKind::Place(cell) => cell.clone(),
                _ => PlaceValue::Term(value),
            }
        }
        Place::Static => PlaceValue::Static,
    })
}

/// The environment with `value` bound last, as a twin of `twin_of` when the
/// binder is one. The place is read under the environment before the binder,
/// as its type is.
pub fn bind(
    kernel: &mut Kernel,
    env: &Env,
    value: Value,
    twin_of: Option<Place>,
    at: Origin,
) -> Result<Env, Refusal> {
    match twin_of {
        Some(place) => {
            let place = eval_place_node(kernel, env, place, at)?;
            Ok(env.push_twin(value, place))
        }
        None => Ok(env.push(value)),
    }
}

/// The environment with `values` bound after it, one for each binder of
/// `list` in order, each a twin when its binder is one. What a call and an
/// opened closure put under their binders goes through here, so that the twin
/// map sees the twins of a signature (`lang.md` 2.10).
pub fn extend_twins(
    kernel: &mut Kernel,
    env: &Env,
    list: &[Binder],
    values: &[Value],
    at: Origin,
) -> Result<Env, Refusal> {
    if list.iter().all(|binder| binder.twin_of.is_none()) {
        return Ok(env.extend(values));
    }
    let mut inner = env.clone();
    for (at_binder, value) in values.iter().enumerate() {
        inner = match list.get(at_binder) {
            Some(binder) => bind_binder(kernel, &inner, value.clone(), binder, at)?,
            None => inner.push(value.clone()),
        };
    }
    Ok(inner)
}

/// The environment with `value` bound last for `binder`, as [`bind`] binds
/// it. A twin binder whose type is not a content, `Content(T)` or
/// `List(Content(T))`, holds the value of a full cell: the cell's content is
/// `.Init` of it (`lang.md` 2.14).
pub fn bind_binder(
    kernel: &mut Kernel,
    env: &Env,
    value: Value,
    binder: &Binder,
    at: Origin,
) -> Result<Env, Refusal> {
    let Some(place) = binder.twin_of else {
        return Ok(env.push(value));
    };
    let ty = eval(kernel, env, binder.ty)?;
    match held_content(kernel, &ty, &value)? {
        Some(content) => {
            let place = eval_place_node(kernel, env, place, at)?;
            Ok(env.push_twin_holding(value, place, content))
        }
        None => bind(kernel, env, value, Some(place), at),
    }
}

/// `.Init(value)` when a twin of type `ty` holds the value of a full cell
/// and not its content: `ty` is neither `Content(T)` nor
/// `List(Content(T))`. `None` for a twin of a content.
pub fn held_content(
    kernel: &mut Kernel,
    ty: &Value,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let ty = whnf(kernel, ty)?;
    if let ValueKind::TypeCon(id, _) = ty.kind()
        && (Some(*id) == builtins.content || Some(*id) == builtins.list)
    {
        return Ok(None);
    }
    let Some(init) = builtins.init else {
        return Ok(None);
    };
    Ok(Some(Value::new(ValueKind::Ctor(
        init,
        vec![ty, value.clone()],
    ))))
}

/// The environment the binders of `telescope` after the first
/// `earlier.len()` stand under: the telescope's own, and then those values.
/// An earlier value that is a bare variable stands for that local's cell as
/// well as its value, so a later binder's place of it names the local: a
/// field bound by a pattern, or a local given as a field (`lang.md` 2.10,
/// 4.6).
pub fn telescope_env(
    kernel: &mut Kernel,
    telescope: &Telescope,
    earlier: &[Value],
) -> Result<Env, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut env = telescope.env.clone();
    for (at_binder, value) in earlier.iter().enumerate() {
        let binder = list.get(at_binder);
        let twin_of = binder.and_then(|binder| binder.twin_of);
        env = match (twin_of, value.kind(), binder) {
            (None, ValueKind::Var(lvl, spine), _) if spine.is_empty() => {
                env.push_cell_of(value.clone(), *lvl)
            }
            (_, _, Some(binder)) => {
                bind_binder(kernel, &env, value.clone(), binder, Origin::CHECKER)?
            }
            _ => env.push(value.clone()),
        };
    }
    Ok(env)
}

/// What a closure stands for with `args` for the binders of `telescope`: as
/// [`open`], and each argument is a twin when its binder is one.
pub fn open_call(
    kernel: &mut Kernel,
    telescope: &Telescope,
    closure: &Closure,
    args: &[Value],
    at: Origin,
) -> Result<Value, Refusal> {
    match closure {
        Closure::Term { env, term } => {
            let list = binders(kernel, telescope, at)?;
            let inner = extend_twins(kernel, env, &list, args, at)?;
            eval(kernel, &inner, *term)
        }
        Closure::Value { .. } => open(kernel, closure, args, at),
    }
}

/// A read of the cell at `cell`: the value in its twin when the twin is full,
/// and otherwise a read that waits on the twin in scope, so that it is the
/// content of that time only (`lang.md` 2.10).
fn read_cell(kernel: &Kernel, env: &Env, cell: PlaceValue) -> Value {
    if let Some(twin) = env.twin(&cell)
        && let ValueKind::Ctor(id, args) = twin.kind()
        && Some(*id) == kernel.signature.builtins().init
        && let [_, held] = args.as_slice()
    {
        return held.clone();
    }
    let head = match env.waited_on(&cell) {
        Some(lvl) => MemoryHead::ReadAt(cell, Value::var(lvl)),
        None => MemoryHead::Read(cell),
    };
    Value::new(ValueKind::Memory(head, Vec::new()))
}

// ---- telescopes and closures --------------------------------------------------

/// The binders of a telescope, its second part included. A constructor's
/// copies of its type's parameters are erased and implicit (`lang.md` 2.3).
pub fn binders(kernel: &Kernel, telescope: &Telescope, at: Origin) -> Result<Vec<Binder>, Refusal> {
    if let Some(made) = &telescope.made {
        return Ok(made.binders.clone());
    }
    let store = kernel.store;
    let Some(first) = store.telescope(telescope.id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let mut all = first.to_vec();
    if telescope.implicit_first {
        for binder in &mut all {
            binder.written = Written::Ghost;
            binder.implicit = true;
        }
    }
    if let Some(rest) = telescope.rest {
        let Some(rest) = store.telescope(rest) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        all.extend_from_slice(rest);
    }
    Ok(all)
}

/// The type of `binder`, one of the binders of `telescope`, with the values
/// of the binders before it.
pub fn binder_type(
    kernel: &mut Kernel,
    telescope: &Telescope,
    binder: &Binder,
    earlier: &[Value],
) -> Result<Value, Refusal> {
    // The binders that typing computed hold their types: the one after
    // `earlier`, with those values for the binders before it.
    if let Some(made) = &telescope.made {
        let Some(ty) = made.types.get(earlier.len()) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let map: BTreeMap<Lvl, Value> = (0u32..)
            .zip(earlier)
            .map(|(number, value)| (Lvl(made.first.0.saturating_add(number)), value.clone()))
            .collect();
        return substitute(kernel, ty, &map);
    }
    let env = telescope_env(kernel, telescope, earlier)?;
    eval(kernel, &env, binder.ty)
}

/// What a closure stands for with `args` for its binders.
pub fn open(
    kernel: &mut Kernel,
    closure: &Closure,
    args: &[Value],
    at: Origin,
) -> Result<Value, Refusal> {
    match closure {
        Closure::Term { env, term } => eval(kernel, &env.extend(args), *term),
        Closure::Value {
            first,
            count,
            value,
        } => {
            if args.len() != *count as usize {
                return Err(kernel.refuse(at, Why::Arity));
            }
            let map: BTreeMap<Lvl, Value> = args
                .iter()
                .enumerate()
                .map(|(at, arg)| {
                    let offset = u32::try_from(at).unwrap_or(u32::MAX);
                    (Lvl(first.0.saturating_add(offset)), arg.clone())
                })
                .collect();
            substitute(kernel, value, &map)
        }
    }
}

/// `count` variables at the levels `depth`, `depth + 1`, and so on: what a
/// comparison or a check puts for binders it goes under.
pub fn fresh(depth: Lvl, count: usize) -> Vec<Value> {
    (0..count)
        .map(|at| {
            let offset = u32::try_from(at).unwrap_or(u32::MAX);
            Value::var(Lvl(depth.0.saturating_add(offset)))
        })
        .collect()
}

// ---- substitution -------------------------------------------------------------

/// What a substitution has done so far, by the address of what it was given,
/// so a value shared in many places is rewritten once.
struct Substitution<'m> {
    map: &'m BTreeMap<Lvl, Value>,
    values: HashMap<usize, Value>,
    envs: HashMap<usize, Env>,
}

/// `value` with every variable of `map` replaced by what the map gives it,
/// the eliminations waiting on it run on the replacement. The replacements are
/// taken as they are: no variable inside them is replaced.
///
/// It is how a `Closure::Value` is opened, how the type of a `Lam` is made one,
/// and how a context whose variables got definitions is read again.
pub fn substitute(
    kernel: &mut Kernel,
    value: &Value,
    map: &BTreeMap<Lvl, Value>,
) -> Result<Value, Refusal> {
    if map.is_empty() {
        return Ok(value.clone());
    }
    let mut work = Substitution {
        map,
        values: HashMap::new(),
        envs: HashMap::new(),
    };
    // Running the eliminations on a replacement reduces, so a substitution
    // counts its steps as an evaluation does.
    begin(kernel);
    let done = subst_value(kernel, &mut work, value);
    end(kernel);
    done
}

fn subst_value(
    kernel: &mut Kernel,
    work: &mut Substitution<'_>,
    value: &Value,
) -> Result<Value, Refusal> {
    if let Some(done) = work.values.get(&value.address()) {
        return Ok(done.clone());
    }
    enter(kernel, Origin::CHECKER)?;
    let made = subst_kind(kernel, work, value);
    leave(kernel);
    let made = made?;
    work.values.insert(value.address(), made.clone());
    Ok(made)
}

fn subst_kind(
    kernel: &mut Kernel,
    work: &mut Substitution<'_>,
    value: &Value,
) -> Result<Value, Refusal> {
    let kind = match value.kind() {
        ValueKind::Var(lvl, spine) => {
            let spine = subst_spine(kernel, work, spine)?;
            if let Some(replacement) = work.map.get(lvl) {
                let replacement = replacement.clone();
                return replay(kernel, replacement, &spine, Origin::CHECKER);
            }
            ValueKind::Var(*lvl, spine)
        }
        ValueKind::Global(id, spine) => ValueKind::Global(*id, subst_spine(kernel, work, spine)?),
        ValueKind::Sort(..)
        | ValueKind::Nat(_)
        | ValueKind::U64(_)
        | ValueKind::Str(_)
        | ValueKind::Part(..)
        | ValueKind::Bytes(_)
        | ValueKind::FrozenStr(_) => {
            return Ok(value.clone());
        }
        ValueKind::Frame(at) => ValueKind::Frame(subst_value(kernel, work, at)?),
        ValueKind::FieldAt(at, field) => ValueKind::FieldAt(subst_value(kernel, work, at)?, *field),
        ValueKind::Pi(telescope, closure, class) => ValueKind::Pi(
            subst_telescope(kernel, work, telescope)?,
            subst_closure(kernel, work, closure)?,
            *class,
        ),
        ValueKind::Lam(telescope, closure) => ValueKind::Lam(
            subst_telescope(kernel, work, telescope)?,
            subst_closure(kernel, work, closure)?,
        ),
        ValueKind::TupleTy(telescope, class) => {
            ValueKind::TupleTy(subst_telescope(kernel, work, telescope)?, *class)
        }
        ValueKind::Tuple(fields) => ValueKind::Tuple(subst_values(kernel, work, fields)?),
        ValueKind::TypeCon(id, args) => ValueKind::TypeCon(*id, subst_values(kernel, work, args)?),
        ValueKind::Ctor(id, args) => {
            let args = subst_values(kernel, work, args)?;
            return make_ctor(kernel, *id, args, Origin::CHECKER);
        }
        ValueKind::Fix(id, env, spine) => ValueKind::Fix(
            *id,
            subst_env(kernel, work, env)?,
            subst_spine(kernel, work, spine)?,
        ),
        ValueKind::Decided(id, spine) => ValueKind::Decided(*id, subst_spine(kernel, work, spine)?),
        ValueKind::Array(elem, len) => ValueKind::Array(
            subst_value(kernel, work, elem)?,
            subst_value(kernel, work, len)?,
        ),
        ValueKind::Ref(ty, cell) => ValueKind::Ref(
            subst_value(kernel, work, ty)?,
            subst_place(kernel, work, cell)?,
        ),
        ValueKind::Mut(ty, cell) => ValueKind::Mut(
            subst_value(kernel, work, ty)?,
            subst_place(kernel, work, cell)?,
        ),
        ValueKind::Lent(kind, cell) => ValueKind::Lent(*kind, subst_place(kernel, work, cell)?),
        ValueKind::Place(cell) => ValueKind::Place(subst_place(kernel, work, cell)?),
        ValueKind::Memory(head, spine) => {
            let head = match head {
                MemoryHead::Val(cell) => MemoryHead::Val(subst_place(kernel, work, cell)?),
                MemoryHead::Read(cell) => MemoryHead::Read(subst_place(kernel, work, cell)?),
                MemoryHead::ValAt(cell, twin) => MemoryHead::ValAt(
                    subst_place(kernel, work, cell)?,
                    subst_value(kernel, work, twin)?,
                ),
                MemoryHead::ReadAt(cell, twin) => MemoryHead::ReadAt(
                    subst_place(kernel, work, cell)?,
                    subst_value(kernel, work, twin)?,
                ),
                MemoryHead::Write(cell, written) => MemoryHead::Write(
                    subst_place(kernel, work, cell)?,
                    subst_value(kernel, work, written)?,
                ),
            };
            ValueKind::Memory(head, subst_spine(kernel, work, spine)?)
        }
    };
    Ok(Value::new(kind))
}

/// The place with every variable of the map replaced. A variable that stands
/// for a cell is replaced by the cell of the variable that replaces it, when
/// the replacement is one; a place that names an abstract cell by a variable
/// takes the replacement as it is, and a place value stands for its cell.
fn subst_place(
    kernel: &mut Kernel,
    work: &mut Substitution<'_>,
    place: &PlaceValue,
) -> Result<PlaceValue, Refusal> {
    Ok(match place {
        PlaceValue::Cell(lvl) => match work.map.get(lvl).map(|value| value.kind()) {
            Some(ValueKind::Var(now, spine)) if spine.is_empty() => PlaceValue::Cell(*now),
            _ => PlaceValue::Cell(*lvl),
        },
        PlaceValue::Abstract(value) => {
            let value = subst_value(kernel, work, value)?;
            match value.kind() {
                ValueKind::Place(cell) => cell.clone(),
                _ => PlaceValue::Abstract(value),
            }
        }
        PlaceValue::Term(value) => {
            let value = subst_value(kernel, work, value)?;
            match value.kind() {
                ValueKind::Place(cell) => cell.clone(),
                _ => PlaceValue::Term(value),
            }
        }
        PlaceValue::Val(inner) => PlaceValue::Val(Rc::new(subst_place(kernel, work, inner)?)),
        PlaceValue::Proj(inner, field) => {
            PlaceValue::Proj(Rc::new(subst_place(kernel, work, inner)?), *field)
        }
        PlaceValue::Index(inner, index) => PlaceValue::Index(
            Rc::new(subst_place(kernel, work, inner)?),
            subst_value(kernel, work, index)?,
        ),
        PlaceValue::Static => PlaceValue::Static,
    })
}

fn subst_values(
    kernel: &mut Kernel,
    work: &mut Substitution<'_>,
    values: &[Value],
) -> Result<Vec<Value>, Refusal> {
    let mut out = Vec::with_capacity(values.len());
    for value in values {
        out.push(subst_value(kernel, work, value)?);
    }
    Ok(out)
}

fn subst_spine(
    kernel: &mut Kernel,
    work: &mut Substitution<'_>,
    spine: &[Elim],
) -> Result<Spine, Refusal> {
    let mut out = Vec::with_capacity(spine.len());
    for elim in spine {
        out.push(match elim {
            Elim::App(args) => Elim::App(subst_values(kernel, work, args)?),
            Elim::Proj(field) => Elim::Proj(*field),
            Elim::Match(id, env) => Elim::Match(*id, subst_env(kernel, work, env)?),
        });
    }
    Ok(out)
}

fn subst_telescope(
    kernel: &mut Kernel,
    work: &mut Substitution<'_>,
    telescope: &Telescope,
) -> Result<Telescope, Refusal> {
    let made = match &telescope.made {
        Some(made) => Some(Rc::new(Made {
            binders: made.binders.clone(),
            first: made.first,
            types: subst_values(kernel, work, &made.types)?,
            some: made.some,
        })),
        None => None,
    };
    Ok(Telescope {
        env: subst_env(kernel, work, &telescope.env)?,
        id: telescope.id,
        rest: telescope.rest,
        implicit_first: telescope.implicit_first,
        made,
    })
}

fn subst_closure(
    kernel: &mut Kernel,
    work: &mut Substitution<'_>,
    closure: &Closure,
) -> Result<Closure, Refusal> {
    Ok(match closure {
        Closure::Term { env, term } => Closure::Term {
            env: subst_env(kernel, work, env)?,
            term: *term,
        },
        // The variables of the closure's own binders are its alone, so the
        // map never names them and nothing is captured.
        Closure::Value {
            first,
            count,
            value,
        } => Closure::Value {
            first: *first,
            count: *count,
            value: subst_value(kernel, work, value)?,
        },
    })
}

/// The environment with every value substituted. It is rebuilt from the
/// bottom in a loop, sharing the part below a cell already rebuilt, so a long
/// environment costs no stack.
fn subst_env(kernel: &mut Kernel, work: &mut Substitution<'_>, env: &Env) -> Result<Env, Refusal> {
    let mut cells: Vec<&Env> = Vec::new();
    let mut at = env;
    let mut rebuilt = loop {
        if let Some(done) = work.envs.get(&at.address()) {
            break done.clone();
        }
        match at.split() {
            None => break Env::new(),
            Some((_, rest)) => {
                cells.push(at);
                at = rest;
            }
        }
    };
    for cell in cells.into_iter().rev() {
        if let Some((value, _)) = cell.split() {
            let value = subst_value(kernel, work, value)?;
            // The place a variable is a twin of, and the cell its type
            // says it lends, are kept, with the replacements made in them.
            let (twin_of, lends) = cell.top_notes();
            let twin_of = match twin_of {
                Some(place) => Some(Rc::new(subst_place(kernel, work, &place)?)),
                None => None,
            };
            let lends = match lends {
                Some(place) => Some(Rc::new(subst_place(kernel, work, &place)?)),
                None => None,
            };
            rebuilt = rebuilt.push_noted(value, twin_of, lends);
            work.envs.insert(cell.address(), rebuilt.clone());
        }
    }
    Ok(rebuilt)
}

// ---- weak head normal form ----------------------------------------------------

/// The weak head normal form of `value`: its head unfolded and its waiting
/// eliminations run as far as the rules of evaluation go. More than
/// `MAX_STEPS` steps refuse with `Why::Limit`.
pub fn whnf(kernel: &mut Kernel, value: &Value) -> Result<Value, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    begin(kernel);
    let found = unfold_head(kernel, value.clone());
    end(kernel);
    leave(kernel);
    found
}

/// True when `whnf` could change the head of `value`: a call of a transparent
/// global with a body, a call of a builtin that a literal rule computes or of
/// a machine extern that has an equation, or a
/// transparent `Fix` that is called or is a loop with no binder. Conversion
/// never calls two such values different without unfolding them.
pub fn reducible(kernel: &Kernel, value: &Value) -> bool {
    match value.kind() {
        ValueKind::Global(id, spine) => {
            unfoldable(kernel, *id)
                || (literal_arity(kernel, *id).is_some()
                    && matches!(spine.first(), Some(Elim::App(_))))
                || (machine(kernel, *id).is_some() && matches!(spine.first(), Some(Elim::App(_))))
                || (part_function(kernel, *id).is_some()
                    && matches!(spine.first(), Some(Elim::App(_))))
        }
        ValueKind::Fix(id, _, spine) => {
            kernel
                .store
                .fix_data(*id)
                .is_some_and(|data| data.unfold == Unfold::Transparent)
                && (is_stateless_loop(kernel, *id) || matches!(spine.first(), Some(Elim::App(_))))
        }
        _ => false,
    }
}

/// True when a call of this global unfolds to its body: a transparent
/// definition that has one and is no action, whose call is no term (rule 6
/// of `lang.md` 1.3).
pub fn unfoldable(kernel: &Kernel, id: GlobalId) -> bool {
    !kernel.signature.is_action(id)
        && kernel.signature.global(id).is_some_and(|decl| {
            decl.kind == GlobalKind::Def
                && decl.unfold == Unfold::Transparent
                && decl.body.is_some()
        })
}

/// The weak head normal form of `term` under `env`, from the cache when this
/// term was seen under this very environment in the check of this global.
pub fn whnf_term(kernel: &mut Kernel, env: &Env, term: TermId) -> Result<Value, Refusal> {
    let key = (term.index(), env.address());
    if let Some((kept, value)) = kernel.cache.whnf.get(&key)
        && kept.same(env)
    {
        return Ok(value.clone());
    }
    let value = eval(kernel, env, term)?;
    let value = whnf(kernel, &value)?;
    kernel.cache.whnf.insert(key, (env.clone(), value.clone()));
    Ok(value)
}

fn unfold_head(kernel: &mut Kernel, value: Value) -> Result<Value, Refusal> {
    let mut value = value;
    loop {
        let next = match value.kind() {
            ValueKind::Global(id, spine) => {
                if let Some(computed) = machine_rule(kernel, *id, spine)? {
                    computed
                } else if let Some(computed) = literal_rule(kernel, *id, spine)? {
                    computed
                } else if let Some(computed) = part_rule(kernel, *id, spine)? {
                    computed
                } else {
                    match unfold_global(kernel, *id, spine)? {
                        Some(unfolded) => unfolded,
                        None => return Ok(value),
                    }
                }
            }
            ValueKind::Fix(id, env, spine) => match unfold_fix(kernel, *id, env, spine)? {
                Some(unfolded) => unfolded,
                None => return Ok(value),
            },
            _ => return Ok(value),
        };
        // A body that gives its own call back under one more elimination
        // unfolds without end, and each turn copies a longer spine: the
        // spine is held to the depth of a term.
        if spine_len(&next) > MAX_DEPTH as usize {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        }
        value = next;
    }
}

/// A call of a transparent global with a body, unfolded once; `None` when the
/// global has no body to unfold (an `extern`, an `axiom`, or what may not
/// end) or is an action, which never unfolds.
fn unfold_global(
    kernel: &mut Kernel,
    id: GlobalId,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    if kernel.signature.is_action(id) {
        return Ok(None);
    }
    let Some(decl) = kernel.signature.global(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (GlobalKind::Def, Unfold::Transparent, Some(body)) = (decl.kind, decl.unfold, decl.body)
    else {
        return Ok(None);
    };
    let at = place(kernel, body);
    step(kernel, at)?;
    let body = whnf_term(kernel, &Env::new(), body)?;
    replay(kernel, body, spine, at).map(Some)
}

/// A call of a transparent `Fix`, unfolded once with the `Fix` itself in the
/// environment; `None` when it is opaque or not called. A loop with no binder
/// is its result, so it unfolds with no call.
fn unfold_fix(
    kernel: &mut Kernel,
    id: FixId,
    env: &Env,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    let Some(data) = kernel.store.fix_data(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if data.unfold == Unfold::Opaque {
        return Ok(None);
    }
    let at = place(kernel, data.body);
    let itself = Value::new(ValueKind::Fix(id, env.clone(), Vec::new()));
    if is_stateless_loop(kernel, id) {
        step(kernel, at)?;
        let body = eval(kernel, &env.push(itself), data.body)?;
        return replay(kernel, body, spine, at).map(Some);
    }
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    if args.len() != kernel.store.telescope_len(data.telescope) as usize {
        return Err(kernel.refuse(at, Why::Arity));
    }
    step(kernel, at)?;
    let list = match kernel.store.telescope(data.telescope) {
        Some(list) => list.to_vec(),
        None => return Err(kernel.refuse(at, Why::Malformed)),
    };
    let inner = extend_twins(kernel, env, &list, args, at)?;
    let body = eval(kernel, &inner.push(itself), data.body)?;
    replay(kernel, body, rest, at).map(Some)
}

// ---- closed numbers -----------------------------------------------------------

/// The builtins a literal rule computes (`lang.md` 2.11).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Builtin {
    Add,
    Sub,
    Half,
    Nat,
}

/// Which literal rule computes a call of this global, if one does.
fn builtin(kernel: &Kernel, id: GlobalId) -> Option<Builtin> {
    let builtins = kernel.signature.builtins();
    let known = [
        (builtins.add, Builtin::Add),
        (builtins.sub, Builtin::Sub),
        (builtins.half, Builtin::Half),
        (builtins.nat_of_u64, Builtin::Nat),
    ];
    known
        .iter()
        .find(|(global, _)| *global == Some(id))
        .map(|&(_, which)| which)
}

/// How many arguments the builtin a literal rule computes takes, when this
/// global is one.
fn literal_arity(kernel: &Kernel, id: GlobalId) -> Option<usize> {
    builtin(kernel, id).map(|which| match which {
        Builtin::Add | Builtin::Sub => 2,
        Builtin::Half | Builtin::Nat => 1,
    })
}

/// A call of `add`, `sub`, `half` or `nat` whose arguments read as closed
/// numbers, computed in binary (`lang.md` 2.11, 2.12), with the rest of the
/// spine run on the result. `None` when the global is none of those builtins
/// or an argument is not closed: the call then unfolds through its body.
fn literal_rule(
    kernel: &mut Kernel,
    id: GlobalId,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    let Some(which) = builtin(kernel, id) else {
        return Ok(None);
    };
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let Some(computed) = compute(kernel, which, args)? else {
        return Ok(None);
    };
    let value = Value::new(ValueKind::Nat(computed));
    replay(kernel, value, rest, Origin::CHECKER).map(Some)
}

/// A builtin on its arguments, when each reads as a closed number (a `u64`
/// literal for `nat`). `sub` truncates at zero. The rule is one step.
fn compute(
    kernel: &mut Kernel,
    which: Builtin,
    args: &[Value],
) -> Result<Option<BigUint>, Refusal> {
    let computed = match (which, args) {
        (Builtin::Nat, [machine]) => closed_u64(kernel, machine)?.map(BigUint::from),
        (Builtin::Half, [number]) => closed_number(kernel, number)?.map(|n| n >> 1u32),
        (Builtin::Add | Builtin::Sub, [a, b]) => {
            let Some(a) = closed_number(kernel, a)? else {
                return Ok(None);
            };
            let Some(b) = closed_number(kernel, b)? else {
                return Ok(None);
            };
            Some(match which {
                Builtin::Add => a + b,
                _ if a >= b => a - b,
                _ => BigUint::ZERO,
            })
        }
        _ => None,
    };
    if computed.is_some() {
        step(kernel, Origin::CHECKER)?;
    }
    Ok(computed)
}

/// The number `value` stands for when it reads as a closed number: a `Nat`
/// literal, `zero`, `succ` of a closed number, a transparent global of no
/// parameter (named bare, or called with `()`, `lang.md` 2.3) whose weak head
/// normal form is a closed number, a call of `add`, `sub` or `half` on
/// closed numbers, or `nat` of what `closed_u64` reads. Anything else is
/// `None`.
///
/// The walk peels and computes. It never unfolds `add`, `sub` or `half`
/// through their bodies, which count in unary: that is what keeps a sum of a
/// big literal and a constant one step (`lang.md` 2.11).
pub(crate) fn closed_number(
    kernel: &mut Kernel,
    value: &Value,
) -> Result<Option<BigUint>, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = read_closed(kernel, value);
    leave(kernel);
    found
}

fn read_closed(kernel: &mut Kernel, value: &Value) -> Result<Option<BigUint>, Refusal> {
    let builtins = *kernel.signature.builtins();
    // The `succ`s peeled so far. They are counted in a loop, so a long chain
    // costs no stack.
    let mut peeled = BigUint::ZERO;
    let mut at = value.clone();
    loop {
        let next = match at.kind() {
            ValueKind::Nat(number) => return Ok(Some(number + peeled)),
            ValueKind::Ctor(id, args) if builtins.zero == Some(*id) && args.is_empty() => {
                return Ok(Some(peeled));
            }
            ValueKind::Ctor(id, args) if builtins.succ == Some(*id) => match args.as_slice() {
                [pred] => {
                    peeled += 1u32;
                    pred.clone()
                }
                _ => return Ok(None),
            },
            ValueKind::Global(id, spine) => {
                if let Some(which) = builtin(kernel, *id) {
                    let [Elim::App(args)] = spine.as_slice() else {
                        return Ok(None);
                    };
                    return Ok(compute(kernel, which, args)?.map(|n| n + peeled));
                }
                if !constant(kernel, *id, spine) {
                    return Ok(None);
                }
                let unfolded = whnf(kernel, &at)?;
                // A global left by `whnf` is stuck: an axiom, an opaque
                // definition, or a builtin on what is not closed. So the walk
                // never reads the same constant twice.
                if matches!(unfolded.kind(), ValueKind::Global(..)) {
                    return Ok(None);
                }
                unfolded
            }
            _ => return Ok(None),
        };
        at = next;
    }
}

/// The machine number `value` stands for when its weak head normal form is a
/// `u64` literal (`lang.md` 2.11: `nat` of a literal is that literal).
///
/// Unlike the arguments of `add`, `sub` and `half`, this one is unfolded as
/// far as it goes: `nat` is an axiom, so a call of it that no rule computes
/// has no body to fall back on, and `nat(pick(5, 5, refl))` has to be `5`.
/// No `Nat` is counted in unary here, since a `u64` is a machine number.
fn closed_u64(kernel: &mut Kernel, value: &Value) -> Result<Option<u64>, Refusal> {
    let value = whnf(kernel, value)?;
    Ok(match value.kind() {
        ValueKind::U64(machine) => Some(*machine),
        _ => None,
    })
}

/// True when this global with this spine is a transparent global of no
/// parameter: named bare, or a function of no parameter called with `()`
/// (`lang.md` 2.3).
fn constant(kernel: &Kernel, id: GlobalId, spine: &[Elim]) -> bool {
    let bare = match spine {
        [] => true,
        [Elim::App(args)] => args.is_empty(),
        _ => false,
    };
    bare && unfoldable(kernel, id)
}

// ---- closed parts ---------------------------------------------------------------

/// The functions of `memory.lus` over parts that compute on literals
/// (`lang.md` 2.10, 3.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PartFunction {
    /// `part_sum(p, q)`: the sum.
    Sum,
    /// `part_half(p)`: the half.
    Half,
    /// `part_of(outer, inner)`: the product.
    Of,
}

/// Which function over parts this global is, when the library named it.
fn part_function(kernel: &Kernel, id: GlobalId) -> Option<PartFunction> {
    let builtins = kernel.signature.builtins();
    let known = [
        (builtins.part_sum, PartFunction::Sum),
        (builtins.part_half, PartFunction::Half),
        (builtins.part_of, PartFunction::Of),
    ];
    known
        .iter()
        .find(|(global, _)| *global == Some(id))
        .map(|&(_, which)| which)
}

/// A call of `part_sum`, `part_half` or `part_of` whose arguments compute
/// to literals, as the literal it is, with the rest of the spine run on the
/// result. `None` when the global is none of them or an argument is no
/// literal: the call is then stuck, since each is declared with no body.
fn part_rule(kernel: &mut Kernel, id: GlobalId, spine: &[Elim]) -> Result<Option<Value>, Refusal> {
    let Some(which) = part_function(kernel, id) else {
        return Ok(None);
    };
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let mut literals = Vec::with_capacity(args.len());
    for arg in args {
        let arg = whnf(kernel, arg)?;
        match arg.kind() {
            ValueKind::Part(top, bottom) => literals.push((top.clone(), bottom.clone())),
            _ => return Ok(None),
        }
    }
    let two = BigUint::from(2u32);
    let computed = match (which, literals.as_slice()) {
        (PartFunction::Sum, [(a, b), (c, d)]) => {
            crate::forms::part_value(&(a * d + c * b), &(b * d))
        }
        (PartFunction::Half, [(a, b)]) => crate::forms::part_value(a, &(b * two)),
        (PartFunction::Of, [(a, b), (c, d)]) => crate::forms::part_value(&(a * c), &(b * d)),
        _ => None,
    };
    let Some(value) = computed else {
        return Ok(None);
    };
    step(kernel, Origin::CHECKER)?;
    replay(kernel, value, rest, Origin::CHECKER).map(Some)
}

// ---- the equations of the machine externs ------------------------------------

/// The externs of `machine.lus` that reduce on literals to the value their
/// equation names (`lang.md` 2.11, 2.15). Every other extern has no equation
/// and never reduces.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Machine {
    /// `add_u64(a, b, no_overflow)`: the sum and `.Refl`.
    Add,
    /// `sub_u64(a, b, no_underflow)`: the difference and `.Refl`.
    Sub,
    /// `half_u64(x)`: the half and `.Refl`.
    Half,
    /// `succ_u64(x, no_overflow)`: the next number and `.Refl`.
    Succ,
    /// `lt_u64(a, b)`: `.Yes` or `.No`.
    Lt,
    /// `eq_u64(a, b)`: `.Yes` or `.No`.
    Eq,
    /// `add_u64_checked(a, b)`: `.Ok` of the sum and `.Refl`, or `.Error`.
    AddChecked,
}

impl Machine {
    /// How many arguments a call gives, and how many of the first ones are
    /// machine integers. The rest are proofs, which the equation never reads.
    fn arity(self) -> (usize, usize) {
        match self {
            Machine::Add | Machine::Sub => (3, 2),
            Machine::Half => (1, 1),
            Machine::Succ => (2, 1),
            Machine::Lt | Machine::Eq | Machine::AddChecked => (2, 2),
        }
    }
}

/// Which machine extern this global is, when the library named it.
pub fn machine(kernel: &Kernel, id: GlobalId) -> Option<Machine> {
    let builtins = kernel.signature.builtins();
    let known = [
        (builtins.add_u64, Machine::Add),
        (builtins.sub_u64, Machine::Sub),
        (builtins.half_u64, Machine::Half),
        (builtins.succ_u64, Machine::Succ),
        (builtins.lt_u64, Machine::Lt),
        (builtins.eq_u64, Machine::Eq),
        (builtins.add_u64_checked, Machine::AddChecked),
    ];
    known
        .iter()
        .find(|(global, _)| *global == Some(id))
        .map(|&(_, which)| which)
}

/// A call of a machine extern whose integers read as literals, reduced to the
/// value its equation names, with the rest of the spine run on it. `None`
/// when the global is no such extern, or the call has no equation that
/// applies: an integer that is not a literal, or a precondition that the
/// literals break.
fn machine_rule(
    kernel: &mut Kernel,
    id: GlobalId,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    let Some(which) = machine(kernel, id) else {
        return Ok(None);
    };
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let Some(value) = equation(kernel, which, id, args)? else {
        return Ok(None);
    };
    step(kernel, Origin::CHECKER)?;
    replay(kernel, value, rest, Origin::CHECKER).map(Some)
}

/// The value the equation of the machine extern `id`, which is `which`,
/// names on `args` (`lang.md` 2.15), or `None` when an integer does not read
/// as a literal or the literals break the precondition, which only an
/// impossible branch can give.
///
/// The value is built from the extern's own result type at the arguments,
/// so it is of that type by construction: `.Refl` has the parameters its
/// type asks for, and it is built only when its sides convert. `.Yes` is the
/// constructor of the decision whose field is the proposition itself, and
/// `.Ok` the one of the result whose field is a pair; the other constructor
/// of each is the other answer. A proof that no term holds is the decided
/// hole of `Builtins.equations` for that answer applied to the literals,
/// which typing accepts on literals that satisfy it only. Whether a call
/// reduces is read off signatures, never off a body.
pub fn equation(
    kernel: &mut Kernel,
    which: Machine,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let (arity, numbers) = which.arity();
    if args.len() != arity {
        return Ok(None);
    }
    let mut literals = Vec::with_capacity(numbers);
    for arg in args.iter().take(numbers) {
        match closed_u64(kernel, arg)? {
            Some(number) => literals.push(number),
            None => return Ok(None),
        }
    }
    let Some(result) = result_type(kernel, id, args)? else {
        return Ok(None);
    };
    let equations = kernel.signature.builtins().equations;
    let held = |hole: Option<DecidedId>| hole.map(|hole| applied_hole(hole, &literals));
    match (which, literals.as_slice()) {
        (Machine::Add, [a, b]) => match a.checked_add(*b) {
            Some(sum) => refl_pair(kernel, &result, sum),
            None => Ok(None),
        },
        (Machine::Sub, [a, b]) => match a.checked_sub(*b) {
            Some(diff) => refl_pair(kernel, &result, diff),
            None => Ok(None),
        },
        (Machine::Half, [x]) => refl_pair(kernel, &result, x >> 1),
        (Machine::Succ, [x]) => match x.checked_add(1) {
            Some(next) => refl_pair(kernel, &result, next),
            None => Ok(None),
        },
        (Machine::Lt, [a, b]) if a < b => decide(kernel, &result, true, held(equations.lt_yes)),
        (Machine::Lt, [_, _]) => decide(kernel, &result, false, held(equations.lt_no)),
        (Machine::Eq, [a, b]) if a == b => decide_same(kernel, &result),
        (Machine::Eq, [_, _]) => decide(kernel, &result, false, held(equations.eq_no)),
        (Machine::AddChecked, [a, b]) => {
            checked(kernel, &result, a.checked_add(*b), held(equations.no_room))
        }
        _ => Ok(None),
    }
}

/// The decided hole `hole` applied to machine integer literals: the proof an
/// equation gives at them.
fn applied_hole(hole: DecidedId, literals: &[u64]) -> Value {
    let args = literals
        .iter()
        .map(|number| Value::new(ValueKind::U64(*number)))
        .collect();
    Value::new(ValueKind::Decided(hole, vec![Elim::App(args)]))
}

/// The proofs the equations of the machine externs give on literals, one
/// decided hole of `Builtins.equations` each (`lang.md` 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hole {
    /// `lt_u64(a, b)` is `.Yes` of it when `a < b`.
    LtYes,
    /// `lt_u64(a, b)` is `.No` of it when `a >= b`.
    LtNo,
    /// `eq_u64(a, b)` is `.No` of it when `a != b`.
    EqNo,
    /// `add_u64_checked(a, b)` is `.Error` of it when the sum does not fit.
    NoRoom,
}

/// Which proof of an equation the decided hole `id` is, when it is one.
pub fn equation_hole(kernel: &Kernel, id: DecidedId) -> Option<Hole> {
    let equations = kernel.signature.builtins().equations;
    let known = [
        (equations.lt_yes, Hole::LtYes),
        (equations.lt_no, Hole::LtNo),
        (equations.eq_no, Hole::EqNo),
        (equations.no_room, Hole::NoRoom),
    ];
    known
        .iter()
        .find(|(hole, _)| *hole == Some(id))
        .map(|&(_, which)| which)
}

/// The type of the proof `hole` applied to the literals `a` and `b`: the
/// field of the answer the equation gives at them, read off the extern's own
/// result type (`lang.md` 2.15). The kernel decides the equation first:
/// `None` when the literals do not satisfy it, so that the proof would state
/// what is false, or when the extern is not declared as `machine.lus`
/// declares it.
pub fn hole_type(
    kernel: &mut Kernel,
    hole: Hole,
    a: u64,
    b: u64,
) -> Result<Option<Value>, Refusal> {
    let builtins = kernel.signature.builtins();
    let (extern_id, holds) = match hole {
        Hole::LtYes => (builtins.lt_u64, a < b),
        Hole::LtNo => (builtins.lt_u64, a >= b),
        Hole::EqNo => (builtins.eq_u64, a != b),
        Hole::NoRoom => (builtins.add_u64_checked, a.checked_add(b).is_none()),
    };
    let Some(id) = extern_id.filter(|_| holds) else {
        return Ok(None);
    };
    let args = [Value::new(ValueKind::U64(a)), Value::new(ValueKind::U64(b))];
    let Some(result) = result_type(kernel, id, &args)? else {
        return Ok(None);
    };
    Ok(match hole {
        Hole::LtYes => decision(kernel, &result)?.map(|(_, (_, yes), _)| yes),
        Hole::LtNo | Hole::EqNo => decision(kernel, &result)?.map(|(_, _, (_, no))| no),
        Hole::NoRoom => sum_or_not(kernel, &result)?.map(|(_, _, (_, error))| error),
    })
}

/// The result type of the extern `id` at `args`, in weak head normal form, or
/// `None` when its type is not a function of that many binders.
fn result_type(
    kernel: &mut Kernel,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some(decl) = kernel.signature.global(id) else {
        return Ok(None);
    };
    let ty = eval(kernel, &Env::new(), decl.ty)?;
    let ty = whnf(kernel, &ty)?;
    let ValueKind::Pi(telescope, closure, _) = ty.kind() else {
        return Ok(None);
    };
    if binders(kernel, telescope, Origin::CHECKER)?.len() != args.len() {
        return Ok(None);
    }
    let result = open(kernel, closure, args, Origin::CHECKER)?;
    whnf(kernel, &result).map(Some)
}

/// The pair of `number` and `.Refl`, when `ty` is a tuple type of two fields
/// whose second, at `number`, is an equality whose sides convert.
fn refl_pair(kernel: &mut Kernel, ty: &Value, number: u64) -> Result<Option<Value>, Refusal> {
    let ValueKind::TupleTy(telescope, _) = ty.kind() else {
        return Ok(None);
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let [_, second] = list.as_slice() else {
        return Ok(None);
    };
    let first = Value::new(ValueKind::U64(number));
    let equality = binder_type(kernel, telescope, second, std::slice::from_ref(&first))?;
    let equality = whnf(kernel, &equality)?;
    Ok(refl_of(kernel, &equality)?.map(|refl| Value::new(ValueKind::Tuple(vec![first, refl]))))
}

/// `.Refl` of the equality `ty`, when `ty` is the prelude's `Eq` and its one
/// constructor, at the parameters of `ty`, has the indices of `ty`: the sides
/// convert.
fn refl_of(kernel: &mut Kernel, ty: &Value) -> Result<Option<Value>, Refusal> {
    let ValueKind::TypeCon(eq, args) = ty.kind() else {
        return Ok(None);
    };
    if kernel.signature.builtins().eq != Some(*eq) {
        return Ok(None);
    }
    let Some(decl) = kernel.signature.type_con(*eq) else {
        return Ok(None);
    };
    let &[refl] = decl.ctors.as_slice() else {
        return Ok(None);
    };
    let params = kernel.store.telescope_len(decl.params) as usize;
    let Some(ctor) = kernel.signature.ctor(refl).copied() else {
        return Ok(None);
    };
    if kernel.store.telescope_len(ctor.fields) != 0 {
        return Ok(None);
    }
    let (Some(taken), Some(indices)) = (args.get(..params), args.get(params..)) else {
        return Ok(None);
    };
    let wanted = kernel.store.terms(ctor.result_indices);
    if wanted.len() != indices.len() {
        return Ok(None);
    }
    let env = Env::new().extend(taken);
    for (&index, given) in wanted.iter().zip(indices) {
        let index = eval(kernel, &env, index)?;
        if !crate::conv::conv(kernel, Lvl(0), &index, given)? {
            return Ok(None);
        }
    }
    Ok(Some(Value::new(ValueKind::Ctor(refl, taken.to_vec()))))
}

/// One constructor of one field, with the type of that field at the
/// parameters, in weak head normal form.
type Answer = (CtorId, Value);

/// A type former of two constructors of one field each and no index, applied
/// in `ty`: its parameters as given, and each constructor with its field's
/// type at them.
fn two_answers(
    kernel: &mut Kernel,
    ty: &Value,
) -> Result<Option<(Vec<Value>, Answer, Answer)>, Refusal> {
    let ValueKind::TypeCon(former, args) = ty.kind() else {
        return Ok(None);
    };
    let Some(decl) = kernel.signature.type_con(*former) else {
        return Ok(None);
    };
    let params = kernel.store.telescope_len(decl.params) as usize;
    let indices = kernel.store.telescope_len(decl.indices);
    let (&[one, other], 0) = (decl.ctors.as_slice(), indices) else {
        return Ok(None);
    };
    let Some(taken) = args.get(..params) else {
        return Ok(None);
    };
    let env = Env::new().extend(taken);
    let mut answers = Vec::with_capacity(2);
    for ctor in [one, other] {
        let field = kernel
            .signature
            .ctor(ctor)
            .and_then(|decl| kernel.store.telescope(decl.fields))
            .and_then(|list| match list {
                [field] => Some(*field),
                _ => None,
            });
        let Some(field) = field else {
            return Ok(None);
        };
        let field_ty = eval(kernel, &env, field.ty)?;
        answers.push((ctor, whnf(kernel, &field_ty)?));
    }
    let mut answers = answers.into_iter();
    match (answers.next(), answers.next()) {
        (Some(first), Some(second)) => Ok(Some((taken.to_vec(), first, second))),
        _ => Ok(None),
    }
}

/// The decision `ty`: its parameters, then `.Yes`, the constructor whose
/// field is the proposition, the one parameter of `ty`, and `.No`, the other.
fn decision(
    kernel: &mut Kernel,
    ty: &Value,
) -> Result<Option<(Vec<Value>, Answer, Answer)>, Refusal> {
    let Some((params, first, second)) = two_answers(kernel, ty)? else {
        return Ok(None);
    };
    let [proposition] = params.as_slice() else {
        return Ok(None);
    };
    let first_says = crate::conv::conv(kernel, Lvl(0), &first.1, proposition)?;
    let second_says = crate::conv::conv(kernel, Lvl(0), &second.1, proposition)?;
    Ok(match (first_says, second_says) {
        (true, false) => Some((params, first, second)),
        (false, true) => Some((params, second, first)),
        _ => None,
    })
}

/// `.Yes(proof)` when `holds`, `.No(proof)` otherwise, of the decision `ty`,
/// or `None` when there is no proof to put in it.
fn decide(
    kernel: &mut Kernel,
    ty: &Value,
    holds: bool,
    proof: Option<Value>,
) -> Result<Option<Value>, Refusal> {
    let (Some((params, yes, no)), Some(proof)) = (decision(kernel, ty)?, proof) else {
        return Ok(None);
    };
    let ctor = if holds { yes.0 } else { no.0 };
    let mut all = params;
    all.push(proof);
    Ok(Some(Value::new(ValueKind::Ctor(ctor, all))))
}

/// `.Yes(.Refl)` of the decision `ty` whose proposition is an equality of two
/// equal literals: `.Refl` is built only when its sides convert.
fn decide_same(kernel: &mut Kernel, ty: &Value) -> Result<Option<Value>, Refusal> {
    let Some((params, yes, _)) = decision(kernel, ty)? else {
        return Ok(None);
    };
    let Some(proposition) = params.first() else {
        return Ok(None);
    };
    let proposition = whnf(kernel, proposition)?;
    let Some(refl) = refl_of(kernel, &proposition)? else {
        return Ok(None);
    };
    let mut all = params;
    all.push(refl);
    Ok(Some(Value::new(ValueKind::Ctor(yes.0, all))))
}

/// The result `ty` of a checked sum: its parameters, then `.Ok`, the
/// constructor whose field is a pair, and `.Error`, the other.
fn sum_or_not(
    kernel: &mut Kernel,
    ty: &Value,
) -> Result<Option<(Vec<Value>, Answer, Answer)>, Refusal> {
    let Some((params, first, second)) = two_answers(kernel, ty)? else {
        return Ok(None);
    };
    let pair = |value: &Value| matches!(value.kind(), ValueKind::TupleTy(..));
    Ok(match (pair(&first.1), pair(&second.1)) {
        (true, false) => Some((params, first, second)),
        (false, true) => Some((params, second, first)),
        _ => None,
    })
}

/// `.Ok((sum, .Refl))` when the sum fits, `.Error(proof)` otherwise, of the
/// result `ty`, or `None` when there is no proof to put in the `.Error`.
fn checked(
    kernel: &mut Kernel,
    ty: &Value,
    sum: Option<u64>,
    proof: Option<Value>,
) -> Result<Option<Value>, Refusal> {
    let Some((params, ok, error)) = sum_or_not(kernel, ty)? else {
        return Ok(None);
    };
    let (ctor, field) = match (sum, proof) {
        (Some(sum), _) => match refl_pair(kernel, &ok.1, sum)? {
            Some(value) => (ok.0, value),
            None => return Ok(None),
        },
        (None, Some(proof)) => (error.0, proof),
        (None, None) => return Ok(None),
    };
    let mut all = params;
    all.push(field);
    Ok(Some(Value::new(ValueKind::Ctor(ctor, all))))
}

// ---- for the strict evaluator -----------------------------------------------------

/// Runs `run` with a count of steps of its own, from zero, and puts the count
/// that was running back after it. The strict evaluator counts its steps
/// against its own limit and calls the rules of this module for single
/// steps, which would otherwise add up to one count across its whole run.
pub(crate) fn apart<'a, T>(
    kernel: &mut Kernel<'a>,
    run: impl FnOnce(&mut Kernel<'a>) -> Result<T, Refusal>,
) -> Result<T, Refusal> {
    let (steps, busy) = (kernel.cache.steps, kernel.cache.busy);
    kernel.cache.busy = 0;
    begin(kernel);
    let done = run(kernel);
    kernel.cache.steps = steps;
    kernel.cache.busy = busy;
    done
}

/// A call of `add`, `sub`, `half` or `nat` on arguments that read as closed
/// numbers, computed in binary, or `None` when the global is none of those or
/// an argument does not read so (`lang.md` 2.11).
pub(crate) fn literal_call(
    kernel: &mut Kernel,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some(which) = builtin(kernel, id) else {
        return Ok(None);
    };
    Ok(compute(kernel, which, args)?.map(|number| Value::new(ValueKind::Nat(number))))
}

/// True when a literal rule computes calls of this global: `add`, `sub`,
/// `half` or `nat`.
pub(crate) fn is_literal_builtin(kernel: &Kernel, id: GlobalId) -> bool {
    builtin(kernel, id).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_core::ids::Ix;

    use crate::testing::Program;

    #[test]
    fn a_literal_evaluates_to_itself_and_a_lost_term_is_malformed() {
        let mut program = Program::new();
        let term = program.store.add(Term::U64(3), Origin(2));
        let lost = program.store.add(Term::Var(Ix(0)), Origin(4));
        let mut kernel = program.kernel();
        let value = eval(&mut kernel, &Env::new(), term).ok();
        assert!(matches!(
            value.as_ref().map(Value::kind),
            Some(ValueKind::U64(3))
        ));
        let refused = eval(&mut kernel, &Env::new(), lost).err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Malformed));
        // The refusal stands where the term was written.
        assert_eq!(refused.map(|refusal| refusal.origin), Some(Origin(4)));
    }

    #[test]
    fn placeholders_never_repeat() {
        let mut cache = Cache::new();
        let first = cache.placeholders(3);
        let next = cache.placeholders(1);
        assert_eq!(first, Lvl(FIRST_PLACEHOLDER));
        assert_eq!(next, Lvl(FIRST_PLACEHOLDER + 3));
        cache.clear();
        assert_eq!(cache.placeholders(1), Lvl(FIRST_PLACEHOLDER + 4));
    }

    #[test]
    fn placeholders_that_run_out_refuse_instead_of_repeating() {
        let program = Program::new();
        let mut kernel = program.kernel();
        // Two variables are left: `u32::MAX - 1` and `u32::MAX`.
        kernel.cache.placeholders = (1 << 31) - 2;
        let last = placeholders(&mut kernel, 2, Origin(1));
        assert_eq!(last, Ok(Lvl(u32::MAX - 1)));
        let refused = placeholders(&mut kernel, 1, Origin(1)).err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
        // From there on every step refuses, whoever asked for the variables.
        let refused = whnf(&mut kernel, &Value::new(ValueKind::U64(1))).err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
    }

    #[test]
    fn a_call_that_unfolds_to_itself_under_a_longer_spine_refuses() {
        use lus_core::check::CheckInfo;
        use lus_core::signature::GlobalKind;
        use lus_core::term::{Unfold, Written};
        use lus_core::testing::Builder;
        // `g = function (u: Nat) -> Nat { g(u).0 }`: each unfolding gives the
        // call back with one more projection waiting on it.
        let mut b = Builder::new();
        let sort = b.sort();
        let u = b.written(Written::None, "u", sort);
        let ty = b.pi(&[u], sort);
        let g = b.declare_global("g", ty, None, Unfold::Transparent, GlobalKind::Def);
        let head = b.global(g);
        let arg = b.var(0);
        let call = b.app(head, &[arg]);
        let body = b.proj(call, 0, "first");
        let body = b.lam(&[u], body);
        assert!(b.signature.set_global_body(g, body).is_ok());
        let info = CheckInfo::default();
        let mut kernel = Kernel::new(&b.store, &b.signature, &info);
        let called = Value::new(ValueKind::Global(
            g,
            vec![Elim::App(vec![Value::new(ValueKind::U64(1))])],
        ));
        let refused = whnf(&mut kernel, &called).err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
    }

    #[test]
    fn the_depth_limit_refuses_instead_of_overflowing() {
        let program = Program::new();
        let mut kernel = program.kernel();
        kernel.cache.depth = MAX_DEPTH;
        let refused = whnf(&mut kernel, &Value::new(ValueKind::U64(1))).err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
    }
}
