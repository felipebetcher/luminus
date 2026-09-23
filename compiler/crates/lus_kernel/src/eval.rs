//! Evaluation: a term under an environment becomes a value, and a value
//! becomes its weak head normal form. Evaluation is structural; a call of a
//! transparent global or `Fix` unfolds, a `match` on a constructor or a `Nat`
//! literal takes its branch, and everything else is stuck.
//!
//! `eval` never unfolds a global or a `Fix`: a call of one is kept as a head
//! and a spine, and `whnf` unfolds it when its head matters. So conversion
//! can compare two calls of one function by their arguments first.

use std::collections::{BTreeMap, HashMap};

use lus_core::ids::{CtorId, FixId, GlobalId, Lvl, MatchId, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, FixKind, Term, Unfold};
use num_bigint::BigUint;

use crate::level::Level;
use crate::value::{Closure, Elim, Env, FIRST_PLACEHOLDER, Joined, Spine, Telescope};
use crate::value::{Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// How many globals and `Fix`es one `whnf` may unfold, the ones it unfolds
/// for the arguments of a literal rule included.
pub const MAX_UNFOLDINGS: u64 = 1_000_000;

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
    /// How many unfoldings the outermost `whnf` running has made.
    unfoldings: u64,
    /// How many `whnf` are running, one inside the other.
    whnf_nesting: u32,
    /// How many variables of closures have been handed out. It is never
    /// reset, so two closures never share one.
    placeholders: u32,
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
        self.unfoldings = 0;
        self.whnf_nesting = 0;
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
    /// the first of which is returned. They are the kernel's alone.
    pub fn placeholders(&mut self, count: u32) -> Lvl {
        let first = FIRST_PLACEHOLDER.saturating_add(self.placeholders);
        self.placeholders = self.placeholders.saturating_add(count);
        Lvl(first)
    }
}

/// One step deeper, or `Why::Limit` past `MAX_DEPTH`. Every recursive
/// function of the kernel goes through this and `leave`, so no input can
/// exhaust the stack below that depth.
pub(crate) fn enter(kernel: &mut Kernel, at: Origin) -> Result<(), Refusal> {
    if kernel.cache.depth >= MAX_DEPTH {
        return Err(kernel.refuse(at, Why::Limit));
    }
    kernel.cache.depth += 1;
    Ok(())
}

/// One step back up.
pub(crate) fn leave(kernel: &mut Kernel) {
    kernel.cache.depth = kernel.cache.depth.saturating_sub(1);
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
    let value = eval_term(kernel, env, term, at);
    leave(kernel);
    value
}

fn eval_term(kernel: &mut Kernel, env: &Env, term: TermId, at: Origin) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(node) = store.term(term) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let value = match node {
        Term::Var(ix) => match env.get(ix) {
            Some(value) => value.clone(),
            None => return Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Global(id) => Value::new(ValueKind::Global(id, Vec::new())),
        Term::TypeCon(id) => Value::new(ValueKind::TypeCon(id, Vec::new())),
        Term::Ctor(id) => make_ctor(kernel, id, Vec::new()),
        Term::Meta(_) => return Err(kernel.refuse(at, Why::Meta)),
        Term::Sort(level) => Value::new(ValueKind::Sort(kernel.levels.of_core(level))),
        Term::Pi(telescope, body) => Value::new(ValueKind::Pi(
            Telescope::of_term(env.clone(), telescope),
            Closure::Term {
                env: env.clone(),
                term: body,
            },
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
            eval(kernel, &env.push(value), data.body)?
        }
        Term::TupleTy(telescope, name) => Value::new(ValueKind::TupleTy(
            Telescope::of_term(env.clone(), telescope),
            name,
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
        Term::Str(id) => Value::new(ValueKind::Str(id)),
        Term::Decided(id) => Value::new(ValueKind::Decided(id, Vec::new())),
        Term::Join(id) => {
            let Some(data) = store.join_data(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let record = eval(kernel, env, data.record)?;
            let ptr = eval(kernel, env, data.ptr)?;
            let state = eval(kernel, env, data.state)?;
            let mut perms = Vec::with_capacity(data.perms.len() as usize);
            for &perm in store.terms(data.perms) {
                perms.push(eval(kernel, env, perm)?);
            }
            let cells = store.numbers(data.cells).to_vec();
            Value::new(ValueKind::Join(std::rc::Rc::new(Joined {
                record,
                ptr,
                state,
                perms,
                cells,
            })))
        }
    };
    Ok(value)
}

/// A constructor applied to `args`, with `zero` read as `Nat(0)` and `succ`
/// of a literal as the next literal (`lang.md` 2.11).
fn make_ctor(kernel: &Kernel, id: CtorId, args: Vec<Value>) -> Value {
    let builtins = kernel.signature.builtins();
    if builtins.zero == Some(id) && args.is_empty() {
        return Value::new(ValueKind::Nat(BigUint::ZERO));
    }
    if builtins.succ == Some(id)
        && let [pred] = args.as_slice()
        && let ValueKind::Nat(number) = pred.kind()
    {
        return Value::new(ValueKind::Nat(number + 1u32));
    }
    Value::new(ValueKind::Ctor(id, args))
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
            open(kernel, closure, &args, at)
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
            Ok(make_ctor(kernel, *id, all))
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
        _ => match push_elim(fun, Elim::App(args)) {
            Some(value) => Ok(value),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
    }
}

/// True when the `Fix` is a loop with no binder: the term stands for the
/// loop running, not for a function.
pub fn is_stateless_loop(kernel: &Kernel, id: FixId) -> bool {
    kernel.store.fix_data(id).is_some_and(|data| {
        data.kind == FixKind::Loop && kernel.store.telescope_len(data.telescope) == 0
    })
}

/// The field `field` of `value`: of a tuple, of a constructor applied to its
/// fields, or the permission over that field of a `Join`. On a stuck head the
/// projection waits in its spine.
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
        ValueKind::Join(joined) => joined
            .cells
            .iter()
            .position(|&cell| cell == field)
            .and_then(|at| joined.perms.get(at).cloned()),
        _ => push_elim(value, Elim::Proj(field)),
    };
    match picked {
        Some(value) => Ok(value),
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
                .map(|branch| (branch.body, fields.to_vec()))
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
                .map(|branch| (branch.body, fields))
        }
        ValueKind::Tuple(fields) => branches
            .iter()
            .find(|branch| branch.ctor.is_none())
            .map(|branch| (branch.body, fields.clone())),
        _ => {
            return match push_elim(scrutinee, Elim::Match(id, env.clone())) {
                Some(value) => Ok(value),
                None => Err(kernel.refuse(at, Why::Malformed)),
            };
        }
    };
    match (taken, data.default) {
        (Some((body, fields)), _) => eval(kernel, &env.extend(&fields), body),
        (None, Some(default)) => eval(kernel, env, default),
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
    for elim in spine {
        value = match elim {
            Elim::App(args) => apply(kernel, &value, args.clone(), at)?,
            Elim::Proj(field) => project(kernel, &value, *field, at)?,
            Elim::Match(id, env) => take_apart(kernel, &value, *id, env, at)?,
        };
    }
    Ok(value)
}

// ---- telescopes and closures --------------------------------------------------

/// The binders of a telescope, its second part included.
pub fn binders(kernel: &Kernel, telescope: &Telescope, at: Origin) -> Result<Vec<Binder>, Refusal> {
    let store = kernel.store;
    let Some(first) = store.telescope(telescope.id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let mut all = first.to_vec();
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
    eval(kernel, &telescope.env.extend(earlier), binder.ty)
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
    subst_value(kernel, &mut work, value)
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
        ValueKind::Sort(_) | ValueKind::Nat(_) | ValueKind::U64(_) | ValueKind::Str(_) => {
            return Ok(value.clone());
        }
        ValueKind::Pi(telescope, closure) => ValueKind::Pi(
            subst_telescope(kernel, work, telescope)?,
            subst_closure(kernel, work, closure)?,
        ),
        ValueKind::Lam(telescope, closure) => ValueKind::Lam(
            subst_telescope(kernel, work, telescope)?,
            subst_closure(kernel, work, closure)?,
        ),
        ValueKind::TupleTy(telescope, name) => {
            ValueKind::TupleTy(subst_telescope(kernel, work, telescope)?, *name)
        }
        ValueKind::Tuple(fields) => ValueKind::Tuple(subst_values(kernel, work, fields)?),
        ValueKind::TypeCon(id, args) => ValueKind::TypeCon(*id, subst_values(kernel, work, args)?),
        ValueKind::Ctor(id, args) => {
            let args = subst_values(kernel, work, args)?;
            return Ok(make_ctor(kernel, *id, args));
        }
        ValueKind::Fix(id, env, spine) => ValueKind::Fix(
            *id,
            subst_env(kernel, work, env)?,
            subst_spine(kernel, work, spine)?,
        ),
        ValueKind::Decided(id, spine) => ValueKind::Decided(*id, subst_spine(kernel, work, spine)?),
        ValueKind::Join(joined) => ValueKind::Join(std::rc::Rc::new(Joined {
            record: subst_value(kernel, work, &joined.record)?,
            ptr: subst_value(kernel, work, &joined.ptr)?,
            state: subst_value(kernel, work, &joined.state)?,
            perms: subst_values(kernel, work, &joined.perms)?,
            cells: joined.cells.clone(),
        })),
    };
    Ok(Value::new(kind))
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
    Ok(Telescope {
        env: subst_env(kernel, work, &telescope.env)?,
        id: telescope.id,
        rest: telescope.rest,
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
            rebuilt = rebuilt.push(value);
            work.envs.insert(cell.address(), rebuilt.clone());
        }
    }
    Ok(rebuilt)
}

// ---- weak head normal form ----------------------------------------------------

/// The weak head normal form of `value`: its head unfolded and its waiting
/// eliminations run as far as the rules of evaluation go. More than
/// `MAX_UNFOLDINGS` unfoldings refuse with `Why::Limit`.
pub fn whnf(kernel: &mut Kernel, value: &Value) -> Result<Value, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    if kernel.cache.whnf_nesting == 0 {
        kernel.cache.unfoldings = 0;
    }
    kernel.cache.whnf_nesting += 1;
    let found = unfold_head(kernel, value.clone());
    kernel.cache.whnf_nesting = kernel.cache.whnf_nesting.saturating_sub(1);
    leave(kernel);
    found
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

/// Counts one unfolding against the limit.
fn count_unfolding(kernel: &mut Kernel) -> Result<(), Refusal> {
    kernel.cache.unfoldings += 1;
    if kernel.cache.unfoldings > MAX_UNFOLDINGS {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    Ok(())
}

fn unfold_head(kernel: &mut Kernel, value: Value) -> Result<Value, Refusal> {
    let mut value = value;
    loop {
        let next = match value.kind() {
            ValueKind::Global(id, spine) => {
                if let Some(computed) = literal_rule(kernel, *id, spine)? {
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
        value = next;
    }
}

/// A call of a transparent global with a body, unfolded once; `None` when the
/// global has no body to unfold (an `extern`, an `axiom`, or what may not
/// end).
fn unfold_global(
    kernel: &mut Kernel,
    id: GlobalId,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    let Some(decl) = kernel.signature.global(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (GlobalKind::Def, Unfold::Transparent, Some(body)) = (decl.kind, decl.unfold, decl.body)
    else {
        return Ok(None);
    };
    count_unfolding(kernel)?;
    let at = place(kernel, body);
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
        count_unfolding(kernel)?;
        let body = eval(kernel, &env.push(itself), data.body)?;
        return replay(kernel, body, spine, at).map(Some);
    }
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    if args.len() != kernel.store.telescope_len(data.telescope) as usize {
        return Err(kernel.refuse(at, Why::Arity));
    }
    count_unfolding(kernel)?;
    let body = eval(kernel, &env.extend(args).push(itself), data.body)?;
    replay(kernel, body, rest, at).map(Some)
}

/// `add`, `sub` and `half` of `Nat` literals, and `nat` of a `u64` literal,
/// computed in binary (`lang.md` 2.11, 2.12); `None` when the global is none
/// of those builtins or an argument is not a literal. `sub` truncates at zero.
fn literal_rule(
    kernel: &mut Kernel,
    id: GlobalId,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let which = [
        (builtins.add, 2),
        (builtins.sub, 2),
        (builtins.half, 1),
        (builtins.nat_of_u64, 1),
    ];
    let Some(&(_, arity)) = which.iter().find(|(global, _)| *global == Some(id)) else {
        return Ok(None);
    };
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    if args.len() != arity {
        return Ok(None);
    }
    let mut forced = Vec::with_capacity(arity);
    for arg in args {
        forced.push(whnf(kernel, arg)?);
    }
    let number = |value: &Value| match value.kind() {
        ValueKind::Nat(number) => Some(number.clone()),
        _ => None,
    };
    let computed = if Some(id) == builtins.nat_of_u64 {
        match forced.first().map(Value::kind) {
            Some(ValueKind::U64(machine)) => Some(BigUint::from(*machine)),
            _ => None,
        }
    } else if Some(id) == builtins.half {
        forced.first().and_then(number).map(|n| n >> 1u32)
    } else {
        match (
            forced.first().and_then(number),
            forced.get(1).and_then(number),
        ) {
            (Some(a), Some(b)) if Some(id) == builtins.add => Some(a + b),
            (Some(a), Some(b)) => Some(if a >= b { a - b } else { BigUint::ZERO }),
            _ => None,
        }
    };
    let Some(computed) = computed else {
        return Ok(None);
    };
    let value = Value::new(ValueKind::Nat(computed));
    replay(kernel, value, rest, Origin::CHECKER).map(Some)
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
    fn the_depth_limit_refuses_instead_of_overflowing() {
        let program = Program::new();
        let mut kernel = program.kernel();
        kernel.cache.depth = MAX_DEPTH;
        let refused = whnf(&mut kernel, &Value::new(ValueKind::U64(1))).err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
    }
}
