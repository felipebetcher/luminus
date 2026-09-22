//! Whether a type has no size (`lang.md` 3.3): whether a value of it occupies
//! nothing at runtime.
//!
//! The five rules are read in the order 3.3 writes them, on the forced type. A
//! type declared with `axiom` has no size and one declared with `extern` has
//! one; a tuple type has no size when every runtime field has none; a `type`
//! has no size when every runtime field of every constructor has none and no
//! two constructors have result types that unify; a function type has a size;
//! anything else is unknown, which counts as having a size.
//!
//! The judgment is asked of an applied type, as `NoSize(Chain(head, items))`
//! is, so the fields of a `type` are read under the parameters the application
//! gives. `Le(zero, n)` then has no size, since `zero` cannot be the `succ(k)`
//! of `le_step`, while `Le(m, n)` for an unknown `m` has one.
//!
//! **What counts as having no size while the answer is being found**: the type
//! itself, and every type former of `assume`. A cycle of forward declarations
//! is passed in `assume` and the answer stands when every one of them passes
//! (`lang.md` 3.3).
//!
//! A hypothesis `NoSize(T)` in scope also counts (`lang.md` 3.3). The caller
//! gathers those and gives the types they speak of as `known`: a type equal
//! to one of them has no size, whatever the five rules would say of it.

use crate::conv::{Conv, ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at, force_at, open_telescope};
use crate::ids::{CtorId, GlobalId, Lvl, Mark, Name, Origin, TelescopeId, TypeConId};
use crate::index_unify::{Indices, unify_indices_at};
use crate::level::LevelGraph;
use crate::signature::GlobalKind;
use crate::term::Binder;
use crate::value::{Closure, Env, Head, Value};

/// Whether a type occupies nothing at runtime.
#[derive(Clone, Debug)]
pub enum NoSize {
    /// It occupies nothing.
    Yes,
    /// It occupies something, and this is why.
    No(SizeReason),
}

impl NoSize {
    /// True for `Yes` only.
    pub fn is_yes(&self) -> bool {
        matches!(self, NoSize::Yes)
    }

    /// Why the type has a size, or `None` when it has none.
    pub fn reason(&self) -> Option<&SizeReason> {
        match self {
            NoSize::Yes => None,
            NoSize::No(reason) => Some(reason),
        }
    }
}

/// One way a type has a size. It is what LUS3003 and LUS6001 show, so it
/// carries the field or the two constructors that the rows of `lang.md`
/// section 10 name.
#[derive(Clone, Debug)]
pub enum SizeReason {
    /// A type declared with `extern`: the backend gives it a layout.
    Extern(GlobalId),
    /// A function type.
    FunctionType,
    /// A runtime field whose type has a size.
    Field(Box<SizedField>),
    /// Two constructors whose result types unify or may unify, so a tag tells
    /// them apart.
    TwoCtors(Box<UnifyingCtors>),
    /// Nothing the rules of `lang.md` 3.3 read: a variable, a stuck term, a
    /// metavariable. A type that is not known to have no size has one.
    Unknown,
}

/// The runtime field that has a size, and why its own type has one.
#[derive(Clone, Debug)]
pub struct SizedField {
    /// The constructor it belongs to, or `None` for a field of a tuple type.
    pub ctor: Option<CtorId>,
    /// Its place among the fields, from zero.
    pub field: u32,
    /// Its name.
    pub name: Name,
    /// Why the type of the field has a size.
    pub why: SizeReason,
}

/// The two constructors that a value of the type would need a tag to tell
/// apart.
#[derive(Clone, Debug)]
pub struct UnifyingCtors {
    /// The one declared first.
    pub first: CtorId,
    /// The one declared after it.
    pub second: CtorId,
    /// The equation that was left open, when the answer was "may unify"
    /// (`lang.md` 3.3). `None` when the two results unify outright.
    pub equation: Option<(Value, Value)>,
}

/// What counts as having no size while an answer is being found: the type
/// formers a caller assumes, and the types a hypothesis in scope speaks of.
#[derive(Clone, Copy)]
struct Taken<'a> {
    /// The type formers of a cycle, and the one being looked at.
    assume: &'a [TypeConId],
    /// What a hypothesis `NoSize(X)` names.
    known: &'a [Value],
}

impl<'a> Taken<'a> {
    /// The same, with one more type former assumed.
    fn with(self, assume: &'a [TypeConId]) -> Taken<'a> {
        Taken {
            assume,
            known: self.known,
        }
    }
}

/// Whether `ty` has no size, where `depth` says how many variables are in
/// scope around it, `assume` holds the type formers that count as having none
/// and `known` the types a hypothesis in scope says have none.
///
/// `levels` takes the edges that comparing two sorts records, as index
/// unification asks for them (`lang.md` 2.6).
pub fn no_size(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    ty: &Value,
    assume: &[TypeConId],
    known: &[Value],
) -> Result<NoSize, CoreError> {
    no_size_at(cx, levels, depth, ty, assume, known, 0)
}

/// The same, counting from a depth a caller already reached. A type nested
/// deeper than `MAX_DEPTH` is an error and never a crash.
pub fn no_size_at(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    ty: &Value,
    assume: &[TypeConId],
    known: &[Value],
    rec: u32,
) -> Result<NoSize, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let taken = Taken { assume, known };
    judge(cx, levels, depth, ty, taken, rec)
}

/// The judgment itself, with what is taken as having no size in one place.
fn judge(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    ty: &Value,
    taken: Taken<'_>,
    rec: u32,
) -> Result<NoSize, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let rec = rec.saturating_add(1);
    // The last rule of `lang.md` 3.3: a hypothesis in scope settles the type
    // it speaks of, and the five rules below are not read at all.
    if is_known(cx, levels, depth, ty, taken.known, rec)? {
        return Ok(NoSize::Yes);
    }
    match force_at(cx, ty.clone(), rec)? {
        // Rule 1: a declared type, applied or not.
        Value::Rigid(Head::Global(id), _) => declared(cx, id),
        // Rule 2: a tuple type.
        Value::TupleTy(closure, _) => tuple(cx, levels, depth, &closure, taken, rec),
        // Rule 3: a `type`.
        Value::TypeCon(id, args) => inductive(cx, levels, depth, id, &args, taken, rec),
        // Rule 4.
        Value::Pi(_) => Ok(NoSize::No(SizeReason::FunctionType)),
        // Rule 5: a `Type` is erased and is never there to occupy anything
        // (`lang.md` 1.3 rule 3). Everything else is a value and no type, or a
        // type the rules cannot read: a variable, a stuck term, a
        // metavariable. A hypothesis `NoSize(T)` is what answers those, and
        // the caller holds the hypotheses.
        Value::Sort(_) => Ok(NoSize::Yes),
        _ => Ok(NoSize::No(SizeReason::Unknown)),
    }
}

/// Whether a hypothesis in scope already says this type has no size
/// (`lang.md` 3.3, the last rule). The two are compared as they stand, with
/// nothing solved: the question is whether the hypothesis is about this very
/// type.
fn is_known(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    ty: &Value,
    known: &[Value],
    rec: u32,
) -> Result<bool, CoreError> {
    for other in known {
        let at = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let answer = convert_at(cx, levels, at, ty, other, &mut NoSolving, rec)?;
        if matches!(answer, Conv::Equal) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Rule 1: `axiom` has no size, `extern` has one. A definition that is stuck
/// never unfolds, so nothing of it can be read.
fn declared(cx: &Cx, id: GlobalId) -> Result<NoSize, CoreError> {
    let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
    Ok(match decl.kind {
        GlobalKind::Axiom => NoSize::Yes,
        GlobalKind::Extern => NoSize::No(SizeReason::Extern(id)),
        GlobalKind::Def => NoSize::No(SizeReason::Unknown),
    })
}

/// Rule 2: a tuple type has no size when every runtime field has none. A
/// field stands under the fields before it, which are fresh variables.
fn tuple(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    closure: &Closure,
    taken: Taken<'_>,
    rec: u32,
) -> Result<NoSize, CoreError> {
    // The fresh variables stand above everything in scope: above the context
    // the caller named, and above the environment the tuple type was written
    // in, whichever reaches further.
    let base = Lvl(depth.0.max(closure.env.len()));
    let arity = cx.store().telescope_len(closure.telescope);
    let fresh: Vec<Value> = (0..arity)
        .map(|step| Value::var(Lvl(base.0.saturating_add(step))))
        .collect();
    let open = open_telescope(cx, closure, &fresh, rec)?;
    for (place, binder) in open.iter().enumerate() {
        if binder.mark == Mark::Erased {
            continue;
        }
        let under = Lvl(base.0.saturating_add(count(place)));
        if let NoSize::No(why) = judge(cx, levels, under, &binder.ty, taken, rec)? {
            return Ok(NoSize::No(sized_field(
                None,
                count(place),
                binder.name,
                why,
            )));
        }
    }
    Ok(NoSize::Yes)
}

/// Rule 3: a `type` applied to its parameters and its indices.
fn inductive(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    id: TypeConId,
    args: &[Value],
    taken: Taken<'_>,
    rec: u32,
) -> Result<NoSize, CoreError> {
    // A type of the cycle being looked at counts as having no size while it is
    // looked at, and so does the type itself (`lang.md` 3.3).
    if taken.assume.contains(&id) {
        return Ok(NoSize::Yes);
    }
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let (params, indices, ctors) = (decl.params, decl.indices, decl.ctors.clone());
    let arity = cx
        .store()
        .telescope_len(params)
        .saturating_add(cx.store().telescope_len(indices));
    // A former that does not hold every parameter and every index is not a
    // type yet, so nothing can be said of it.
    if count(args.len()) != arity {
        return Ok(NoSize::No(SizeReason::Unknown));
    }
    let given: Vec<Value> = args
        .iter()
        .take(cx.store().telescope_len(params) as usize)
        .cloned()
        .collect();
    let mut inner = taken.assume.to_vec();
    inner.push(id);
    let inner = taken.with(&inner);
    for &ctor in &ctors {
        if let Some(reason) = field_with_a_size(cx, levels, depth, ctor, &given, inner, rec)? {
            return Ok(NoSize::No(reason));
        }
    }
    for (place, &first) in ctors.iter().enumerate() {
        for &second in ctors.iter().skip(place.saturating_add(1)) {
            let pair = (first, second);
            if let Some(reason) = results_unify(cx, levels, depth, &given, pair, rec)? {
                return Ok(NoSize::No(reason));
            }
        }
    }
    Ok(NoSize::Yes)
}

/// The first runtime field of one constructor whose type has a size. The
/// fields stand under the parameters the application gave and under the fields
/// before them.
fn field_with_a_size(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    ctor: CtorId,
    given: &[Value],
    taken: Taken<'_>,
    rec: u32,
) -> Result<Option<SizeReason>, CoreError> {
    let fields = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?.fields;
    let under_params = Env::empty().extend(given.iter().cloned());
    let (open, _) = open_binders(cx, fields, &under_params, depth, rec)?;
    for (place, (binder, ty)) in open.iter().enumerate() {
        if binder.mark == Mark::Erased {
            continue;
        }
        let under = Lvl(depth.0.saturating_add(count(place)));
        if let NoSize::No(why) = judge(cx, levels, under, ty, taken, rec)? {
            return Ok(Some(sized_field(
                Some(ctor),
                count(place),
                binder.name,
                why,
            )));
        }
    }
    Ok(None)
}

/// Whether the result types of two constructors unify or may unify, asked as
/// in `lang.md` 2.6 with the fields of both constructors as variables. `None`
/// means they cannot, which is what rule 3 wants.
fn results_unify(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    given: &[Value],
    pair: (CtorId, CtorId),
    rec: u32,
) -> Result<Option<SizeReason>, CoreError> {
    let (first, second) = pair;
    let under_params = Env::empty().extend(given.iter().cloned());
    let left = cx.signature().ctor(first).ok_or(CoreError::BadId)?;
    let (left_fields, left_results) = (left.fields, left.result_indices);
    let right = cx.signature().ctor(second).ok_or(CoreError::BadId)?;
    let (right_fields, right_results) = (right.fields, right.result_indices);
    // The fields of the two constructors are different variables, so the
    // second lot stands above the first.
    let left_arity = cx.store().telescope_len(left_fields);
    let right_arity = cx.store().telescope_len(right_fields);
    let (_, left_env) = open_binders(cx, left_fields, &under_params, depth, rec)?;
    let right_base = Lvl(depth.0.saturating_add(left_arity));
    let (_, right_env) = open_binders(cx, right_fields, &under_params, right_base, rec)?;
    let left_terms = cx.store().terms(left_results).to_vec();
    let right_terms = cx.store().terms(right_results).to_vec();
    let mut equations = Vec::with_capacity(left_terms.len());
    // Two constructors of one type give the same indices. Were one to give
    // fewer, the equations left out would only make the answer likelier to be
    // "they unify", which is the side that keeps a tag.
    for (one, other) in left_terms.iter().zip(right_terms.iter()) {
        let one = eval_at(cx, &left_env, *one, rec)?;
        let other = eval_at(cx, &right_env, *other, rec)?;
        equations.push((one, other));
    }
    let above = Lvl(depth
        .0
        .saturating_add(left_arity)
        .saturating_add(right_arity));
    let before = cx.def_count();
    // The question is the checker's own and not a use's, so the level edges it
    // records belong to no place in the source: the answer for a type is the
    // same whoever asks.
    let answer = unify_indices_at(cx, levels, above, Origin::CHECKER, &equations, rec)?;
    // A fit leaves the definitions it made in force, and nothing is elaborated
    // under them here.
    cx.truncate_defs(before);
    let equation = match answer {
        Indices::No { .. } => return Ok(None),
        Indices::Yes(_) => None,
        // An equation left open counts as "may unify", and the reason shows it
        // (`lang.md` 3.3).
        Indices::Open { left, right } => Some((left, right)),
    };
    Ok(Some(SizeReason::TwoCtors(Box::new(UnifyingCtors {
        first,
        second,
        equation,
    }))))
}

/// Every binder of a telescope with its type evaluated, and the environment
/// that gives each one a fresh variable, the first at `base`.
///
/// A constructor's fields are a telescope with no body, so `open_telescope`,
/// which wants a closure, does not fit.
fn open_binders(
    cx: &Cx,
    telescope: TelescopeId,
    env: &Env,
    base: Lvl,
    rec: u32,
) -> Result<(Vec<(Binder, Value)>, Env), CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = env.clone();
    let mut open = Vec::with_capacity(binders.len());
    for (place, binder) in binders.into_iter().enumerate() {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        open.push((binder, ty));
        env = env.push(Value::var(Lvl(base.0.saturating_add(count(place)))));
    }
    Ok((open, env))
}

/// The reason for a field that has a size.
fn sized_field(ctor: Option<CtorId>, field: u32, name: Name, why: SizeReason) -> SizeReason {
    SizeReason::Field(Box::new(SizedField {
        ctor,
        field,
        name,
        why,
    }))
}

/// A length as a `u32`. A program never declares more than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
