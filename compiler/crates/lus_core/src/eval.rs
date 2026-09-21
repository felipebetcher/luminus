//! Evaluation (m2.md A6 and A7): a term and an environment give a value.
//!
//! Every function here counts how deep it has gone and answers
//! `CoreError::TooDeep` past `MAX_DEPTH`, so a program that loops gives an
//! error and never a crash. The public entry points start the count at zero;
//! the `_at` ones take the count from a caller that is already counting, which
//! is what conversion and quoting do.
//!
//! `Cx` owns the store, the signature and the metavariables. Quoting writes
//! new terms, so it takes `&mut Cx`, and everything here takes `&Cx`: the
//! borrow checker then says, with no interior mutability and no way to panic,
//! that evaluation reads and quoting alone writes.

use std::cell::Cell;

use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{CtorId, FixId, GlobalId, Lvl, MatchId, MetaId, Name, TermId};
use crate::meta::MetaStore;
use crate::nat::{self, BigUint};
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::{BranchData, MatchData, Term, Unfold};
use crate::value::{Closure, Elim, Env, Head, Lazy, Spine, UnfoldHead, Value};

/// A variable that a `match` gave a definition (m2.md A7).
struct Def {
    level: Lvl,
    value: Value,
}

/// What evaluation reads: the terms, the top level, the metavariables, and the
/// local definitions a `match` is in the middle of.
#[derive(Default)]
pub struct Cx {
    store: TermStore,
    signature: Signature,
    metas: MetaStore,
    defs: Vec<Def>,
    /// How many glued values were unfolded. It is a count and not a borrow, so
    /// a `Cell` keeps `eval` on a shared reference.
    forces: Cell<u64>,
}

impl Cx {
    /// A context over what a run has built so far.
    pub fn new(store: TermStore, signature: Signature, metas: MetaStore) -> Cx {
        Cx {
            store,
            signature,
            metas,
            defs: Vec::new(),
            forces: Cell::new(0),
        }
    }

    /// The terms.
    pub fn store(&self) -> &TermStore {
        &self.store
    }

    /// The terms, to add to them. Quoting is what does this.
    pub fn store_mut(&mut self) -> &mut TermStore {
        &mut self.store
    }

    /// What is known about the top level.
    pub fn signature(&self) -> &Signature {
        &self.signature
    }

    /// What is known about the top level, to declare more. Evaluation never
    /// changes it.
    pub fn signature_mut(&mut self) -> &mut Signature {
        &mut self.signature
    }

    /// The metavariables.
    pub fn metas(&self) -> &MetaStore {
        &self.metas
    }

    /// The metavariables, to make and to solve them.
    pub fn metas_mut(&mut self) -> &mut MetaStore {
        &mut self.metas
    }

    /// Gives a variable a definition while a branch is elaborated (m2.md A7).
    /// A value made before this is still right afterwards, because its head is
    /// forced again whenever it matters.
    pub fn push_def(&mut self, level: Lvl, value: Value) {
        self.defs.push(Def { level, value });
    }

    /// Takes the innermost local definition back off.
    pub fn pop_def(&mut self) -> bool {
        self.defs.pop().is_some()
    }

    /// How many local definitions are in force.
    pub fn def_count(&self) -> u32 {
        u32::try_from(self.defs.len()).unwrap_or(u32::MAX)
    }

    /// Drops local definitions until only `count` are left. Leaving a branch
    /// does this.
    pub fn truncate_defs(&mut self, count: u32) {
        self.defs.truncate(count as usize);
    }

    /// What this variable is defined as, the innermost definition first.
    pub fn def(&self, level: Lvl) -> Option<&Value> {
        self.defs
            .iter()
            .rev()
            .find(|def| def.level == level)
            .map(|def| &def.value)
    }

    /// How many glued values `force` has unfolded: the number of `Unfold`
    /// values whose lazy part it ran for the first time. A value that was
    /// already unfolded is not counted again. Conversion is tested with it,
    /// and `--timings` will report it.
    pub fn forces(&self) -> u64 {
        self.forces.get()
    }

    /// Counts one unfolding.
    fn count_force(&self) {
        self.forces.set(self.forces.get().saturating_add(1));
    }

    /// The store, the signature and the metavariables back.
    pub fn into_parts(self) -> (TermStore, Signature, MetaStore) {
        (self.store, self.signature, self.metas)
    }
}

// ---- evaluation ------------------------------------------------------------

/// The value of a term in an environment.
pub fn eval(cx: &Cx, env: &Env, term: TermId) -> Result<Value, CoreError> {
    eval_at(cx, env, term, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn eval_at(cx: &Cx, env: &Env, term: TermId, depth: u32) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let node = cx.store.term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::Var(ix) => env.lookup(ix).cloned().ok_or(CoreError::BadId),
        Term::Global(id) => global_value(cx, id),
        Term::TypeCon(id) => Ok(Value::TypeCon(id, Vec::new())),
        Term::Ctor(id) => ctor_value(cx, id, Vec::new(), next),
        // A solved meta is seen through by `force`, not here: the folded form
        // is what printing and the first attempt of conversion want.
        Term::Meta(id) => Ok(Value::Flex(id, Spine::new())),
        Term::Sort(level) => Ok(Value::Sort(level)),
        Term::Pi(telescope, body) => Ok(Value::Pi(Closure {
            env: env.clone(),
            telescope,
            body,
        })),
        Term::Lam(telescope, body) => Ok(Value::Lam(Closure {
            env: env.clone(),
            telescope,
            body,
        })),
        Term::App(fun, args) => {
            let head = eval_at(cx, env, fun, next)?;
            let values = eval_list(cx, env, cx.store.terms(args).to_vec(), next)?;
            apply_at(cx, head, values, next)
        }
        // A `Let` extends the environment and leaves no trace.
        Term::Let(id) => {
            let data = cx.store.let_data(id).ok_or(CoreError::BadId)?;
            let value = eval_at(cx, env, data.value, next)?;
            eval_at(cx, &env.push(value), data.body, next)
        }
        Term::TupleTy(telescope, name) => Ok(Value::TupleTy(
            Closure {
                env: env.clone(),
                telescope,
                // Nothing reads this as a body; it points back at the term the
                // value came from.
                body: term,
            },
            name,
        )),
        Term::Tuple(ty, fields) => {
            let values = eval_list(cx, env, cx.store.terms(fields).to_vec(), next)?;
            let ty_env = env.clone();
            let ty = Lazy::new(move |cx, depth| eval_at(cx, &ty_env, ty, depth));
            Ok(Value::Tuple(ty, values))
        }
        Term::Proj(base, field, name) => {
            let value = eval_at(cx, env, base, next)?;
            project_at(cx, value, field, name, next)
        }
        Term::Match(id) => {
            let data = cx.store.match_data(id).ok_or(CoreError::BadId)?;
            let scrutinee = eval_at(cx, env, data.scrutinee, next)?;
            match_value(cx, scrutinee, id, env.clone(), next)
        }
        Term::Fix(id) => fix_value(cx, id, env, next),
        Term::Nat(id) => cx
            .store
            .nat(id)
            .cloned()
            .map(Value::Nat)
            .ok_or(CoreError::BadId),
        Term::U64(value) => Ok(Value::U64(value)),
        Term::Str(id) => Ok(Value::Str(id)),
    }
}

/// Every term of a list, in order.
fn eval_list(cx: &Cx, env: &Env, terms: Vec<TermId>, depth: u32) -> Result<Vec<Value>, CoreError> {
    let mut values = Vec::with_capacity(terms.len());
    for term in terms {
        values.push(eval_at(cx, env, term, depth)?);
    }
    Ok(values)
}

/// A global: glued when it has a body and may be unfolded, stuck otherwise.
fn global_value(cx: &Cx, id: GlobalId) -> Result<Value, CoreError> {
    let decl = cx.signature.global(id).ok_or(CoreError::BadId)?;
    match (decl.body, decl.unfold) {
        (Some(body), Unfold::Transparent) => {
            let work = Lazy::new(move |cx: &Cx, depth| eval_at(cx, &Env::empty(), body, depth));
            Ok(Value::Unfold(UnfoldHead::Global(id), Spine::new(), work))
        }
        _ => Ok(Value::Rigid(Head::Global(id), Spine::new())),
    }
}

/// A local function. A transparent one is glued to its body under itself; an
/// `unbounded` one is rigid and never unfolds (`lang.md` 2.14).
fn fix_value(cx: &Cx, id: FixId, env: &Env, depth: u32) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let data = cx.store.fix_data(id).ok_or(CoreError::BadId)?;
    if data.unfold == Unfold::Opaque {
        return Ok(Value::Rigid(Head::Fix(id, env.clone()), Spine::new()));
    }
    let made_in = env.clone();
    let work = Lazy::new(move |cx: &Cx, depth: u32| {
        // The body stands under the function itself, so the environment gets
        // the same value again. It is built lazily, so this ends here.
        let itself = fix_value(cx, id, &made_in, depth.saturating_add(1))?;
        let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
        Ok(Value::Lam(Closure {
            env: made_in.push(itself),
            telescope: data.telescope,
            body: data.body,
        }))
    });
    Ok(Value::Unfold(
        UnfoldHead::Fix(id, env.clone()),
        Spine::new(),
        work,
    ))
}

/// A constructor applied to what it holds. `zero` and `succ` of the builtins
/// make a closed number instead (`lang.md` 2.11); when they are not set, no
/// rule of theirs fires.
///
/// `succ` forces what it holds, so that `succ(pow2_64)` is one step. When that
/// is no number the value inside the constructor stays the one that was
/// written, not the forced one, so nothing is unfolded in what a reader sees.
fn ctor_value(cx: &Cx, id: CtorId, args: Vec<Value>, depth: u32) -> Result<Value, CoreError> {
    let builtins = cx.signature.builtins();
    if builtins.zero == Some(id) && args.is_empty() {
        return Ok(Value::Nat(BigUint::ZERO));
    }
    if builtins.succ == Some(id)
        && let [only] = args.as_slice()
        && let Value::Nat(value) = force_at(cx, only.clone(), depth)?
    {
        return Ok(Value::Nat(nat::add(&value, &BigUint::from(1u32))));
    }
    Ok(Value::Ctor(id, args))
}

// ---- eliminations ----------------------------------------------------------

/// A function applied to every argument.
pub fn apply(cx: &Cx, fun: Value, args: Vec<Value>) -> Result<Value, CoreError> {
    apply_at(cx, fun, args, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn apply_at(cx: &Cx, fun: Value, args: Vec<Value>, depth: u32) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    match fun {
        Value::Lam(closure) => {
            let binders = cx
                .store
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .len();
            // Terms the elaborator made never do this: the surface language
            // has no partial application (`lang.md` 2.3).
            if binders != args.len() {
                return Err(CoreError::Arity);
            }
            let env = closure.env.extend(args);
            eval_at(cx, &env, closure.body, next)
        }
        Value::Rigid(head, mut spine) => {
            if args.is_empty() {
                return Ok(Value::Rigid(head, spine));
            }
            if spine.is_empty()
                && let Head::Global(id) = &head
                && let Some(value) = builtin_call(cx, *id, &args, next)?
            {
                return Ok(value);
            }
            spine.push(Elim::App(args));
            Ok(Value::Rigid(head, spine))
        }
        Value::Flex(meta, mut spine) => {
            if args.is_empty() {
                return Ok(Value::Flex(meta, spine));
            }
            spine.push(Elim::App(args));
            Ok(Value::Flex(meta, spine))
        }
        Value::Unfold(head, mut spine, work) => {
            if args.is_empty() {
                return Ok(Value::Unfold(head, spine, work));
            }
            if spine.is_empty()
                && let UnfoldHead::Global(id) = &head
                && let Some(value) = builtin_call(cx, *id, &args, next)?
            {
                return Ok(value);
            }
            let waiting = args.clone();
            let glued = Lazy::new(move |cx: &Cx, depth: u32| {
                let value = work.get(cx, depth)?;
                apply_at(cx, value, waiting.clone(), depth)
            });
            spine.push(Elim::App(args));
            Ok(Value::Unfold(head, spine, glued))
        }
        Value::Ctor(id, mut held) => {
            held.extend(args);
            ctor_value(cx, id, held, next)
        }
        Value::TypeCon(id, mut held) => {
            held.extend(args);
            Ok(Value::TypeCon(id, held))
        }
        other => {
            if args.is_empty() {
                Ok(other)
            } else {
                Err(CoreError::Arity)
            }
        }
    }
}

/// The rules of `lang.md` 2.11 for the globals the checker knows: on closed
/// numbers they compute in binary.
///
/// The arguments are forced first, because `sub(pow2_64, 1)` has a glued
/// global as its first argument and counting it down in unary would be `2^64`
/// steps. When a forced argument is no number, no rule fires and the caller
/// unfolds the call as it would any other, with the arguments as they were
/// written. When a builtin is not set, none of its rules fire.
fn builtin_call(
    cx: &Cx,
    id: GlobalId,
    args: &[Value],
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let builtins = cx.signature.builtins();
    let two = |cx: &Cx| -> Result<Option<(BigUint, BigUint)>, CoreError> {
        let [left, right] = args else {
            return Ok(None);
        };
        let (left, right) = (
            force_at(cx, left.clone(), depth)?,
            force_at(cx, right.clone(), depth)?,
        );
        match (left, right) {
            (Value::Nat(left), Value::Nat(right)) => Ok(Some((left, right))),
            _ => Ok(None),
        }
    };
    let one = |cx: &Cx| -> Result<Option<Value>, CoreError> {
        let [only] = args else {
            return Ok(None);
        };
        Ok(Some(force_at(cx, only.clone(), depth)?))
    };
    if builtins.add == Some(id) {
        return Ok(two(cx)?.map(|(left, right)| Value::Nat(nat::add(&left, &right))));
    }
    if builtins.sub == Some(id) {
        return Ok(two(cx)?.map(|(left, right)| Value::Nat(nat::sub(&left, &right))));
    }
    if builtins.half == Some(id) {
        return Ok(match one(cx)? {
            Some(Value::Nat(value)) => Some(Value::Nat(nat::half(&value))),
            _ => None,
        });
    }
    if builtins.nat_of_u64 == Some(id) {
        return Ok(match one(cx)? {
            Some(Value::U64(value)) => Some(Value::Nat(BigUint::from(value))),
            _ => None,
        });
    }
    Ok(None)
}

/// One field of a tuple or of a one-constructor value, by its number. The name
/// rides along so that a stuck projection can be written back out.
pub fn project(cx: &Cx, value: Value, field: u32, name: Name) -> Result<Value, CoreError> {
    project_at(cx, value, field, name, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn project_at(
    cx: &Cx,
    value: Value,
    field: u32,
    name: Name,
    depth: u32,
) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    match value {
        Value::Tuple(_, fields) => at(fields, field as usize),
        Value::Ctor(id, args) => {
            // The parameters of the type come before the fields.
            let params = ctor_params(cx, id)?;
            at(args, params.saturating_add(field as usize))
        }
        Value::Rigid(head, mut spine) => {
            spine.push(Elim::Proj(field, name));
            Ok(Value::Rigid(head, spine))
        }
        Value::Flex(meta, mut spine) => {
            spine.push(Elim::Proj(field, name));
            Ok(Value::Flex(meta, spine))
        }
        Value::Unfold(head, mut spine, work) => {
            let glued = Lazy::new(move |cx: &Cx, depth: u32| {
                let value = work.get(cx, depth)?;
                project_at(cx, value, field, name, depth)
            });
            spine.push(Elim::Proj(field, name));
            Ok(Value::Unfold(head, spine, glued))
        }
        // A projection of anything else is a term that cannot be: `Proj` is
        // for a tuple and for a type with one constructor (2.10).
        _ => Err(CoreError::Malformed),
    }
}

/// How many parameters the type of this constructor takes.
fn ctor_params(cx: &Cx, id: CtorId) -> Result<usize, CoreError> {
    let decl = cx.signature.ctor(id).ok_or(CoreError::BadId)?;
    let params = cx
        .signature
        .type_con(decl.type_con)
        .map_or(0, |owner| cx.store.telescope_len(owner.params));
    Ok(params as usize)
}

/// The value at a place of a list, which a well typed term always holds. A
/// field number past the end is a term that cannot be.
fn at(values: Vec<Value>, place: usize) -> Result<Value, CoreError> {
    values.into_iter().nth(place).ok_or(CoreError::Malformed)
}

/// What a `match` does when its scrutinee arrives. A scrutinee that is stuck
/// puts the `match` on its spine and leaves every branch unevaluated.
pub fn match_value(
    cx: &Cx,
    scrutinee: Value,
    id: MatchId,
    env: Env,
    depth: u32,
) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let data = cx.store.match_data(id).ok_or(CoreError::BadId)?;
    match scrutinee {
        Value::Ctor(ctor, args) => {
            let params = ctor_params(cx, ctor)?;
            // A constructor that does not hold its parameters yet is a term
            // that cannot be taken apart.
            if args.len() < params {
                return Err(CoreError::Malformed);
            }
            let mut args = args;
            let fields = args.split_off(params);
            take_branch(cx, &data, Some(ctor), fields, &env, next)
        }
        // A closed number is `zero` or `succ` of the number before it.
        Value::Nat(value) => {
            let builtins = cx.signature.builtins();
            match nat::pred(&value) {
                None => {
                    // With no `zero` and `succ` nothing says which branch a
                    // number takes. A closed number only comes from a literal,
                    // which the elaborator writes when the builtin is set.
                    let zero = builtins.zero.ok_or(CoreError::Malformed)?;
                    take_branch(cx, &data, Some(zero), Vec::new(), &env, next)
                }
                Some(before) => {
                    let succ = builtins.succ.ok_or(CoreError::Malformed)?;
                    take_branch(cx, &data, Some(succ), vec![Value::Nat(before)], &env, next)
                }
            }
        }
        // A tuple has one branch, which binds every field.
        Value::Tuple(_, fields) => take_branch(cx, &data, None, fields, &env, next),
        Value::Rigid(head, mut spine) => {
            spine.push(Elim::Match(id, env));
            Ok(Value::Rigid(head, spine))
        }
        Value::Flex(meta, mut spine) => {
            spine.push(Elim::Match(id, env));
            Ok(Value::Flex(meta, spine))
        }
        Value::Unfold(head, mut spine, work) => {
            let waiting = env.clone();
            let glued = Lazy::new(move |cx: &Cx, depth: u32| {
                let value = work.get(cx, depth)?;
                match_value(cx, value, id, waiting.clone(), depth)
            });
            spine.push(Elim::Match(id, env));
            Ok(Value::Unfold(head, spine, glued))
        }
        // A `match` on a function or on a sort is a term that cannot be.
        _ => Err(CoreError::Malformed),
    }
}

/// The branch of this constructor, or the catch-all when it has none. The body
/// stands under the fields of the constructor, not under the parameters of its
/// type.
fn take_branch(
    cx: &Cx,
    data: &MatchData,
    ctor: Option<CtorId>,
    fields: Vec<Value>,
    env: &Env,
    depth: u32,
) -> Result<Value, CoreError> {
    let branches: Vec<BranchData> = cx.store.branches(data.branches).to_vec();
    match branches.iter().find(|branch| branch.ctor == ctor) {
        Some(branch) => eval_at(cx, &env.extend(fields), branch.body, depth),
        // A catch-all stands under no binder: its name is the scrutinee.
        None => match data.default {
            Some(body) => eval_at(cx, env, body, depth),
            // A constructor with no branch and no catch-all: index
            // unification said it cannot fit, and here it is.
            None => Err(CoreError::Malformed),
        },
    }
}

// ---- forcing ---------------------------------------------------------------

/// The value in weak head normal form: glued values are unfolded, a solved
/// meta is seen through, and a variable with a local definition is replaced by
/// it (m2.md A6 and A7).
pub fn force(cx: &Cx, value: Value) -> Result<Value, CoreError> {
    force_at(cx, value, 0)
}

/// The same, counting from a depth a caller already reached. A chain of
/// unfoldings that never ends stops at `MAX_DEPTH`.
pub fn force_at(cx: &Cx, value: Value, depth: u32) -> Result<Value, CoreError> {
    let mut current = value;
    let mut step = depth;
    loop {
        if step >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        step = step.saturating_add(1);
        match current {
            Value::Unfold(_, _, work) => {
                // A value that was unfolded once keeps its answer, so only the
                // first time is work and only that is counted.
                if work.peek().is_none() {
                    cx.count_force();
                }
                current = work.get(cx, step)?;
            }
            Value::Flex(meta, spine) => match solution(cx, meta) {
                Some(value) => current = apply_spine(cx, value, spine, step)?,
                None => return Ok(Value::Flex(meta, spine)),
            },
            Value::Rigid(Head::Var(level), spine) => match cx.def(level).cloned() {
                Some(value) => current = apply_spine(cx, value, spine, step)?,
                None => return Ok(Value::Rigid(Head::Var(level), spine)),
            },
            other => return Ok(other),
        }
    }
}

/// The solution of a meta, when it has one.
fn solution(cx: &Cx, meta: MetaId) -> Option<Value> {
    cx.metas.lookup(meta).cloned()
}

/// Runs every elimination of a spine on a value, the first one first.
pub fn apply_spine(cx: &Cx, value: Value, spine: Spine, depth: u32) -> Result<Value, CoreError> {
    let mut current = value;
    for elim in spine {
        current = match elim {
            Elim::App(args) => apply_at(cx, current, args, depth)?,
            Elim::Proj(field, name) => project_at(cx, current, field, name, depth)?,
            Elim::Match(id, env) => match_value(cx, current, id, env, depth)?,
        };
    }
    Ok(current)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Ix;

    #[test]
    fn a_context_hands_its_parts_back() {
        let cx = Cx::default();
        assert_eq!(cx.store().term_count(), 0);
        assert_eq!(cx.signature().global_count(), 0);
        assert_eq!(cx.metas().count(), 0);
        let (store, signature, metas) = cx.into_parts();
        assert_eq!(store.term_count(), 0);
        assert_eq!(signature.global_count(), 0);
        assert_eq!(metas.count(), 0);
    }

    #[test]
    fn a_local_definition_lasts_until_it_is_popped() {
        let mut cx = Cx::default();
        assert!(cx.def(Lvl(0)).is_none());
        cx.push_def(Lvl(0), Value::U64(1));
        assert_eq!(cx.def_count(), 1);
        assert!(matches!(cx.def(Lvl(0)), Some(Value::U64(1))));
        assert!(cx.pop_def());
        assert!(cx.def(Lvl(0)).is_none());
        assert!(!cx.pop_def());
    }

    #[test]
    fn the_innermost_definition_of_a_variable_wins() {
        let mut cx = Cx::default();
        cx.push_def(Lvl(2), Value::U64(1));
        cx.push_def(Lvl(2), Value::U64(2));
        assert!(matches!(cx.def(Lvl(2)), Some(Value::U64(2))));
        cx.truncate_defs(1);
        assert!(matches!(cx.def(Lvl(2)), Some(Value::U64(1))));
        cx.truncate_defs(0);
        assert!(cx.def(Lvl(2)).is_none());
    }

    #[test]
    fn a_term_that_is_not_in_the_store_is_an_error_and_not_a_panic() {
        let cx = Cx::default();
        assert_eq!(
            eval(&cx, &Env::empty(), TermId::new(0)).err(),
            Some(CoreError::BadId)
        );
    }

    #[test]
    fn a_variable_that_the_environment_does_not_hold_is_an_error() {
        let mut store = TermStore::new();
        let term = store.add(Term::Var(Ix(0)), crate::ids::Origin::CHECKER);
        let cx = Cx::new(store, Signature::new(), MetaStore::new());
        assert_eq!(eval(&cx, &Env::empty(), term).err(), Some(CoreError::BadId));
    }

    #[test]
    fn nothing_runs_past_the_depth_limit() {
        let cx = Cx::default();
        let env = Env::empty();
        assert_eq!(
            eval_at(&cx, &env, TermId::new(0), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            apply_at(&cx, Value::U64(1), Vec::new(), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            project_at(&cx, Value::U64(1), 0, Name(0), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            force_at(&cx, Value::U64(1), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
    }

    #[test]
    fn the_force_counter_counts_each_glued_value_once() {
        use crate::signature::{GlobalDecl, GlobalKind};

        let mut store = TermStore::new();
        let body = store.add(Term::U64(7), crate::ids::Origin::CHECKER);
        let mut signature = Signature::new();
        let id = signature.add_global(GlobalDecl {
            name: Name(0),
            ty: body,
            body: Some(body),
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        let term = store.add(Term::Global(id), crate::ids::Origin::CHECKER);
        let cx = Cx::new(store, signature, MetaStore::new());

        assert_eq!(cx.forces(), 0);
        let value = eval(&cx, &Env::empty(), term).unwrap_or(Value::U64(0));
        // Evaluating a global glues it; nothing is unfolded yet.
        assert_eq!(cx.forces(), 0);
        assert!(matches!(force(&cx, value.clone()), Ok(Value::U64(7))));
        assert_eq!(cx.forces(), 1);
        // The same value keeps its answer, so forcing it again is no work.
        assert!(matches!(force(&cx, value), Ok(Value::U64(7))));
        assert_eq!(cx.forces(), 1);
    }

    #[test]
    fn a_value_that_is_not_a_function_takes_no_argument() {
        let cx = Cx::default();
        assert_eq!(
            apply(&cx, Value::U64(1), vec![Value::U64(2)]).err(),
            Some(CoreError::Arity)
        );
        // With no argument it stays what it was.
        assert!(matches!(
            apply(&cx, Value::U64(1), Vec::new()),
            Ok(Value::U64(1))
        ));
    }
}
