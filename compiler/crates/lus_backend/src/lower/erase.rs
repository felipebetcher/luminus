//! Erasure, asked as a judgment and never run as a pass: whether a binder, a
//! binding, a field, a loop state or a definition exists at runtime, and what
//! kind of `match` a `match` is. The answer rests on the marks (`lang.md` 1.2)
//! and on the size of the type at the instance (`lang.md` 3.3), and on nothing
//! else (`lang.md` 5).
//!
//! **The scope.** Every judgment reads a type under the binders it stands
//! in, so it takes a [`Scope`]: the typing context of the core with, for each
//! binder, what it is at runtime. A `Type` binder of an instance is defined in
//! it as the closed type the instance gives, so a type evaluated in the scope
//! is the type at that instance. Every other binder is a variable.
//!
//! **Three answers, not two.** A binder at mark `0` is nothing at runtime, and
//! no runtime position may name it. A binder at `1` or `*` whose type has no
//! size is named at runtime (`world` in `puts(world, text)`) but holds no
//! leaf. Only the third kind exists: a runtime mark and a type with a size.

use lus_core::check::CheckInfo;
use lus_core::check::nosize::no_size;
use lus_core::check::typing::{Entered, Locals, enter_branch_at, leave_branch, type_of_at};
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{CtorId, FixId, GlobalId, LetId, Lvl, Mark, Origin, TelescopeId, TermId};
use lus_core::index_unify::{Indices, unify_indices_at};
use lus_core::level::LevelGraph;
use lus_core::signature::{GlobalKind, Signature};
use lus_core::term::{Binder, BranchData, MatchData, Term};
use lus_core::value::{Closure, Env, Value};

use super::types::TypeKeys;
use super::{ClosureKey, Instance, InstanceArg, LowerError};

/// What a binder is at runtime.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Presence {
    /// Nothing: its mark is `0`, or its type is `Type` (`lang.md` 1.3 rule 3).
    /// No runtime position names it.
    Erased,
    /// Named at runtime, and nothing to hold: a runtime mark on a type with no
    /// size (`lang.md` 3.3). It lowers to no leaf.
    Empty,
    /// It exists: a runtime mark on a type with a size. It has the leaves of
    /// its type.
    Leaves,
}

impl Presence {
    /// True when the binder exists at runtime, which is `Leaves` only.
    pub fn exists(self) -> bool {
        self == Presence::Leaves
    }
}

/// How a `match` in a runtime position is lowered (`lang.md` 1.3 rule 5 and
/// section 5).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MatchKind {
    /// A jump on the tag: the scrutinee's type has two constructors or more
    /// and a size.
    Switch,
    /// No instruction: the type has one constructor, or is a tuple type, or
    /// the match has one branch on a value of no size. The branch is lowered
    /// with the fields that exist.
    OneBranch,
    /// No constructor fits: the block ends in `Unreachable`.
    Refuted,
    /// A value of no size whose type has several constructors, of which
    /// exactly this one unifies with the scrutinee's type at this instance.
    /// Its branch, or the catch-all, is lowered and nothing is read.
    OneOf(CtorId),
}

/// One binder of a [`Scope`], beside what the typing context holds of it.
#[derive(Clone, Debug)]
struct Slot {
    presence: Presence,
    /// The closure a parameter of function type was given by the instance.
    closure: Option<ClosureKey>,
}

/// The binders a term of an instance stands under: their types and values as
/// the core's typing context holds them, and what each is at runtime.
///
/// A `Type` binder of the instance and every transparent binding are defined,
/// so evaluation sees through them; every other binder is a variable. The
/// binders of the definition come first, at levels `0..n`.
#[derive(Clone, Default, Debug)]
pub struct Scope {
    locals: Locals,
    slots: Vec<Slot>,
}

impl Scope {
    /// A scope with no binder, which is where a closed term stands.
    pub fn new() -> Scope {
        Scope::default()
    }

    /// The typing context of the core, for `type_of` and its kin.
    pub fn locals(&self) -> &Locals {
        &self.locals
    }

    /// What the binders stand for, which is what a term of this scope is
    /// evaluated in.
    pub fn env(&self) -> &Env {
        self.locals.env()
    }

    /// How many binders are in scope, as the level the next one takes.
    pub fn depth(&self) -> Lvl {
        self.locals.depth()
    }

    /// How many binders are in scope, which is what [`Scope::truncate`] takes
    /// back.
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// True when no binder is in scope.
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// What the binder at a level is at runtime, or `None` when no binder is
    /// there.
    pub fn presence(&self, level: Lvl) -> Option<Presence> {
        self.slots.get(level.0 as usize).map(|slot| slot.presence)
    }

    /// True when the binder at a level exists at runtime.
    pub fn exists(&self, level: Lvl) -> bool {
        self.presence(level).is_some_and(Presence::exists)
    }

    /// The closure the instance gave the parameter at a level, when it is a
    /// parameter of function type.
    pub fn closure(&self, level: Lvl) -> Option<&ClosureKey> {
        self.slots.get(level.0 as usize)?.closure.as_ref()
    }

    /// Brings a variable into scope and gives its level: a parameter, a
    /// state of a loop, the self name of a local function.
    pub fn bind(&mut self, ty: Value, mark: Mark, presence: Presence) -> Lvl {
        self.slots.push(Slot {
            presence,
            closure: None,
        });
        self.locals.push_bound(ty, mark)
    }

    /// Brings a parameter of function type into scope with the closure the
    /// instance gave it (`lang.md` 5), and gives its level.
    pub fn bind_closure(
        &mut self,
        ty: Value,
        mark: Mark,
        presence: Presence,
        key: ClosureKey,
    ) -> Lvl {
        self.slots.push(Slot {
            presence,
            closure: Some(key),
        });
        self.locals.push_bound(ty, mark)
    }

    /// Brings a transparent binding into scope and gives its level: a `Let`,
    /// or a `Type` binder of an instance defined as its closed type.
    pub fn define(&mut self, ty: Value, value: Value, presence: Presence) -> Lvl {
        self.slots.push(Slot {
            presence,
            closure: None,
        });
        self.locals.push_defined(ty, value)
    }

    /// Leaves a scope: every binder past `len` goes away.
    pub fn truncate(&mut self, len: usize) {
        self.locals.truncate(len);
        self.slots.truncate(len);
    }

    /// Goes into one branch of a `match`: its fields come into scope, each
    /// with what it is at runtime, and what the branch teaches about the
    /// indices is in force until [`Scope::leave_branch`] (`lang.md` 2.6).
    pub fn enter_branch(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        data: &MatchData,
        branch: &BranchData,
    ) -> Result<Entered, LowerError> {
        let origin = origin_of(cx, branch.body);
        let entered = enter_branch_at(cx, levels, &mut self.locals, *data, *branch, 0)
            .map_err(|error| core_error(origin, error))?;
        for &(level, mark) in &entered.fields {
            let ty = self.locals.ty(level).cloned();
            let presence = match ty {
                Some(ty) => presence_at(cx, levels, level, mark, &ty),
                None => Err(CoreError::BadId),
            };
            match presence {
                Ok(presence) => self.slots.push(Slot {
                    presence,
                    closure: None,
                }),
                Err(error) => {
                    self.leave_branch(cx, entered);
                    return Err(core_error(origin, error));
                }
            }
        }
        Ok(entered)
    }

    /// Leaves a branch: its fields and what it taught go away.
    pub fn leave_branch(&mut self, cx: &mut Cx, entered: Entered) {
        let len = entered.locals;
        leave_branch(cx, &mut self.locals, entered);
        self.slots.truncate(len);
    }

    /// The scope of the body of an instance: each binder of the definition's
    /// signature in order, a `Type` binder defined as the closed type the
    /// instance gives it, a parameter of function type with its closure, and
    /// the rest as variables. Gives the result type under those binders.
    pub fn of_instance(
        cx: &mut Cx,
        levels: &mut LevelGraph,
        keys: &TypeKeys,
        instance: &Instance,
    ) -> Result<(Scope, Value), LowerError> {
        let decl = *cx.signature().global(instance.global).ok_or(internal(
            Origin::CHECKER,
            "a global the signature does not hold",
        ))?;
        let origin = origin_of(cx, decl.ty);
        let fail = |error| core_error(origin, error);
        let ty = force(cx, eval(cx, &Env::empty(), decl.ty).map_err(fail)?).map_err(fail)?;
        let mut scope = Scope::new();
        let Value::Pi(closure) = ty else {
            if instance.args.is_empty() {
                return Ok((scope, ty));
            }
            return Err(internal(
                origin,
                "an instance with arguments of a global that takes none",
            ));
        };
        let binders = telescope(cx, closure.telescope, origin)?;
        if binders.len() != instance.args.len() {
            return Err(internal(
                origin,
                "an instance with the wrong number of arguments",
            ));
        }
        let mut env = closure.env.clone();
        for (binder, arg) in binders.iter().zip(instance.args.iter()) {
            let binder_ty = eval(cx, &env, binder.ty).map_err(fail)?;
            let level = scope.depth();
            match arg {
                InstanceArg::Type(key) => {
                    let value = keys
                        .value(*key)
                        .cloned()
                        .ok_or(internal(origin, "a type key of another table"))?;
                    scope.define(binder_ty, value, Presence::Erased);
                }
                InstanceArg::Closure(key) => {
                    let presence =
                        presence_at(cx, levels, level, binder.mark, &binder_ty).map_err(fail)?;
                    scope.bind_closure(binder_ty, binder.mark, presence, key.clone());
                }
                InstanceArg::Plain => {
                    let presence =
                        presence_at(cx, levels, level, binder.mark, &binder_ty).map_err(fail)?;
                    scope.bind(binder_ty, binder.mark, presence);
                }
            }
            env = scope.env().clone();
        }
        let result = eval(cx, &env, closure.body).map_err(fail)?;
        Ok((scope, result))
    }
}

// ---- the judgments -----------------------------------------------------------

/// Whether a global exists at runtime: an `extern` always, an `axiom` never,
/// and a definition when the checker did not find it erased (`lang.md` 1.2
/// and 5). A global the signature does not hold does not.
pub fn global_exists(info: &CheckInfo, signature: &Signature, id: GlobalId) -> bool {
    let Some(decl) = signature.global(id) else {
        return false;
    };
    match decl.kind {
        GlobalKind::Extern => true,
        GlobalKind::Axiom => false,
        GlobalKind::Def => !info
            .erased
            .get(id.index() as usize)
            .copied()
            .unwrap_or(false),
    }
}

/// What a binder of this mark and this type is at runtime, at `depth`: the
/// rule every other judgment of this file is read from. The size is asked of
/// `lang.md` 3.3 with no hypothesis, since at a closed instance the rules
/// decide it.
pub fn presence(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    mark: Mark,
    ty: &Value,
) -> Result<Presence, LowerError> {
    presence_at(cx, levels, depth, mark, ty).map_err(|error| core_error(Origin::CHECKER, error))
}

/// Whether a binder of a telescope exists at runtime: its mark is `1` or `*`,
/// its type is not `Type`, and its type, evaluated in the scope, has a size.
pub fn binder_exists(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    scope: &Scope,
    binder: &Binder,
) -> Result<bool, LowerError> {
    Ok(binder_presence(cx, levels, scope, binder)?.exists())
}

/// What a binder of a telescope is at runtime, its type read in the scope.
pub fn binder_presence(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    scope: &Scope,
    binder: &Binder,
) -> Result<Presence, LowerError> {
    let origin = origin_of(cx, binder.ty);
    let fail = |error| core_error(origin, error);
    let ty = eval(cx, scope.env(), binder.ty).map_err(fail)?;
    presence_at(cx, levels, scope.depth(), binder.mark, &ty).map_err(fail)
}

/// Whether a field of a constructor or of a tuple type exists at runtime, by
/// the rule of a binder: `ty` is its type with the parameters and the fields
/// before it in force, and `depth` is its own level.
pub fn field_exists(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    mark: Mark,
    ty: &Value,
) -> Result<bool, LowerError> {
    Ok(presence(cx, levels, depth, mark, ty)?.exists())
}

/// What each field of a constructor is at runtime when its type's parameters
/// are `params`. The fields are fresh variables from `depth` on, so each one's
/// type sees the fields before it.
pub fn ctor_fields(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    ctor: CtorId,
    params: &[Value],
) -> Result<Vec<Presence>, LowerError> {
    let fields = cx
        .signature()
        .ctor(ctor)
        .ok_or(internal(
            Origin::CHECKER,
            "a constructor the signature does not hold",
        ))?
        .fields;
    let env = Env::empty().extend(params.iter().cloned());
    fields_under(cx, levels, fields, env, depth)
}

/// What each field of a tuple type is at runtime. The fields are fresh
/// variables above both the scope and the environment of the type.
pub fn tuple_fields(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    closure: &Closure,
) -> Result<Vec<Presence>, LowerError> {
    let base = Lvl(depth.0.max(closure.env.len()));
    fields_under(cx, levels, closure.telescope, closure.env.clone(), base)
}

/// Whether a `Let` exists at runtime: its mark, as usage inferred it, is not
/// `0`, and its type has a size. When it does not, its value is not lowered.
pub fn let_exists(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    depth: Lvl,
    id: LetId,
    ty: &Value,
) -> Result<bool, LowerError> {
    Ok(let_presence(cx, levels, info, depth, id, ty)?.exists())
}

/// What a `Let` is at runtime, from its inferred mark and its type.
pub fn let_presence(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    depth: Lvl,
    id: LetId,
    ty: &Value,
) -> Result<Presence, LowerError> {
    let origin = cx
        .store()
        .let_data(id)
        .map_or(Origin::CHECKER, |data| origin_of(cx, data.value));
    let mark = info
        .let_marks
        .get(id.index() as usize)
        .copied()
        .ok_or(internal(origin, "a binding usage gave no mark"))?;
    presence_at(cx, levels, depth, mark, ty).map_err(|error| core_error(origin, error))
}

/// Whether the state at place `at` of a loop exists at runtime, from the mark
/// usage inferred for it (`lang.md` 2.14) and its type. The fuel of a
/// `decreases` is `0` and never exists.
pub fn state_exists(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    fix: FixId,
    at: usize,
    depth: Lvl,
    ty: &Value,
) -> Result<bool, LowerError> {
    Ok(state_presence(cx, levels, info, fix, at, depth, ty)?.exists())
}

/// What the state at place `at` of a loop is at runtime.
pub fn state_presence(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    fix: FixId,
    at: usize,
    depth: Lvl,
    ty: &Value,
) -> Result<Presence, LowerError> {
    let origin = cx
        .store()
        .fix_data(fix)
        .map_or(Origin::CHECKER, |data| origin_of(cx, data.body));
    let mark = info
        .loop_marks
        .get(fix.index() as usize)
        .and_then(|marks| marks.get(at))
        .copied()
        .ok_or(internal(origin, "a loop state usage gave no mark"))?;
    presence_at(cx, levels, depth, mark, ty).map_err(|error| core_error(origin, error))
}

/// How a `match` in a runtime position is lowered, its scrutinee's type read
/// in the scope (`lang.md` 1.3 rule 5 and section 5).
///
/// A match with no branch is `Refuted`. A tuple, or a type of one
/// constructor, is `OneBranch`. A type of several constructors with a size is
/// `Switch`. With no size, index unification says which constructor fits
/// the scrutinee's type: exactly one must, and that is `OneOf`. Any other
/// answer is an error of the compiler, since the checker let the match stand
/// only on that condition, except for a match of one arm, which is lowered as
/// `OneBranch` whatever the answer.
pub fn match_kind(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    scope: &mut Scope,
    data: &MatchData,
) -> Result<MatchKind, LowerError> {
    let origin = origin_of(cx, data.scrutinee);
    let fail = |error| core_error(origin, error);
    if data.branches.is_empty() && data.default.is_none() {
        return Ok(MatchKind::Refuted);
    }
    let ty = type_of_at(cx, levels, &mut scope.locals, data.scrutinee, 0).map_err(fail)?;
    let forced = force(cx, ty).map_err(fail)?;
    let (id, args) = match &forced {
        Value::TupleTy(..) => return Ok(MatchKind::OneBranch),
        Value::TypeCon(id, args) => (*id, args.clone()),
        _ => return Err(internal(origin, "a match on a value that is not a type")),
    };
    let decl = cx
        .signature()
        .type_con(id)
        .ok_or(internal(origin, "a type the signature does not hold"))?;
    let (params_id, ctors) = (decl.params, decl.ctors.clone());
    match ctors.len() {
        0 => return Ok(MatchKind::Refuted),
        1 => return Ok(MatchKind::OneBranch),
        _ => {}
    }
    let depth = scope.depth();
    let answer = no_size(cx, levels, depth, &forced, &[], &[]).map_err(fail)?;
    if !answer.is_yes() {
        return Ok(MatchKind::Switch);
    }
    let arity = cx.store().telescope_len(params_id) as usize;
    let params = args
        .get(..arity)
        .ok_or(internal(origin, "a type short of its parameters"))?;
    let indices = args.get(arity..).unwrap_or(&[]);
    let mut fitting = Vec::new();
    for ctor in ctors {
        if fits(cx, levels, depth, ctor, params, indices).map_err(fail)? {
            fitting.push(ctor);
        }
    }
    let arms = u32::from(data.default.is_some()).saturating_add(data.branches.len());
    let ctor = match fitting.as_slice() {
        [ctor] => *ctor,
        // One arm is lowered as it stands whatever unification says: it is
        // the branch of rule 5 and binds nothing that exists.
        _ if arms == 1 => return Ok(MatchKind::OneBranch),
        [] => {
            return Err(internal(
                origin,
                "no constructor fits a match that has branches",
            ));
        }
        _ => {
            return Err(internal(
                origin,
                "two constructors fit a match on a value of no size",
            ));
        }
    };
    let branches = cx.store().branches(data.branches);
    let has_arm = branches.iter().any(|branch| branch.ctor == Some(ctor)) || data.default.is_some();
    if !has_arm {
        return Err(internal(origin, "the constructor that fits has no branch"));
    }
    Ok(MatchKind::OneOf(ctor))
}

/// Checks the two promises the elaborator makes about a term the lowering
/// lowers (`lang.md` 5): it is no unknown, and a variable names a binder that
/// runtime code may name. It looks at the one node; the lowering calls it on
/// each node it lowers.
pub fn runtime_position_check(cx: &Cx, scope: &Scope, term: TermId) -> Result<(), LowerError> {
    let origin = origin_of(cx, term);
    let node = cx
        .store()
        .term(term)
        .ok_or(internal(origin, "a term the store does not hold"))?;
    match node {
        Term::Meta(_) => Err(internal(origin, "an unknown in a runtime position")),
        Term::Var(ix) => {
            let level = Lvl::of_index(scope.depth(), ix)
                .ok_or(internal(origin, "a variable past its scope"))?;
            match scope.presence(level) {
                Some(Presence::Leaves | Presence::Empty) => Ok(()),
                Some(Presence::Erased) => {
                    Err(internal(origin, "an erased variable in a runtime position"))
                }
                None => Err(internal(origin, "a variable past its scope")),
            }
        }
        Term::Nat(_)
        | Term::Sort(_)
        | Term::Pi(..)
        | Term::TypeCon(_)
        | Term::TupleTy(..)
        | Term::Decided(_)
        | Term::Join(_) => Err(internal(
            origin,
            "a term with no runtime form in a runtime position",
        )),
        _ => Ok(()),
    }
}

/// The captures of a function value: the variables of the scope that its body
/// names in a position that is not written as erased, and that exist at
/// runtime (`lang.md` 5: `0` captures vanish, and so does one of no size).
/// `env` is the environment the function was made in, which is a prefix of
/// the scope's, and the body stands under `inner` binders of its own.
///
/// What counts as written erased: types, the motive of a `match`, the
/// parameters of a constructor, a binding usage marked `0`, and the argument
/// of a call at a binder marked `0` when the callee is a global or a
/// constructor whose signature is written as a function type. Every other
/// argument is read. The levels come in order.
pub fn captures(
    cx: &Cx,
    info: &CheckInfo,
    scope: &Scope,
    env: &Env,
    body: TermId,
    inner: u32,
) -> Result<Vec<Lvl>, LowerError> {
    let origin = origin_of(cx, body);
    if env.len() > scope.depth().0 {
        return Err(internal(origin, "a function value made outside its scope"));
    }
    let mut free = Vec::new();
    let walk = Walk { cx, info };
    walk.term(body, inner, &mut free, 0)
        .map_err(|error| core_error(origin, error))?;
    let mut levels: Vec<Lvl> = free
        .into_iter()
        .filter_map(|outer| env.len().checked_sub(outer)?.checked_sub(1).map(Lvl))
        .filter(|level| scope.exists(*level))
        .collect();
    levels.sort_unstable();
    levels.dedup();
    Ok(levels)
}

// ---- helpers -----------------------------------------------------------------

/// The rule itself, with the core's own error.
fn presence_at(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    mark: Mark,
    ty: &Value,
) -> Result<Presence, CoreError> {
    if mark == Mark::Erased {
        return Ok(Presence::Erased);
    }
    let forced = force(cx, ty.clone())?;
    if matches!(forced, Value::Sort(_)) {
        return Ok(Presence::Erased);
    }
    if no_size(cx, levels, depth, &forced, &[], &[])?.is_yes() {
        return Ok(Presence::Empty);
    }
    Ok(Presence::Leaves)
}

/// What each binder of a telescope is at runtime, the binders being fresh
/// variables from `base` on over `env`.
fn fields_under(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    telescope_id: TelescopeId,
    env: Env,
    base: Lvl,
) -> Result<Vec<Presence>, LowerError> {
    let origin = Origin::CHECKER;
    let fail = |error| core_error(origin, error);
    let binders = telescope(cx, telescope_id, origin)?;
    let mut env = env;
    let mut out = Vec::with_capacity(binders.len());
    for (place, binder) in binders.iter().enumerate() {
        let level = Lvl(base.0.saturating_add(count(place)));
        let ty = eval(cx, &env, binder.ty).map_err(fail)?;
        out.push(presence_at(cx, levels, level, binder.mark, &ty).map_err(fail)?);
        env = env.push(Value::var(level));
    }
    Ok(out)
}

/// Whether a constructor fits a type of these parameters and indices, asked
/// as a branch asks it (`lang.md` 2.6): its result indices against the
/// type's, with its fields as fresh variables. An equation left open is an
/// error of the compiler, since the checker settled every such question.
fn fits(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    ctor: CtorId,
    params: &[Value],
    indices: &[Value],
) -> Result<bool, CoreError> {
    let decl = *cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    let binders = cx
        .store()
        .telescope(decl.fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = Env::empty().extend(params.iter().cloned());
    for place in 0..binders.len() {
        env = env.push(Value::var(Lvl(depth.0.saturating_add(count(place)))));
    }
    let written = cx.store().terms(decl.result_indices).to_vec();
    if written.len() != indices.len() {
        return Err(CoreError::Malformed);
    }
    let mut equations = Vec::with_capacity(written.len());
    for (term, index) in written.iter().zip(indices.iter()) {
        equations.push((eval(cx, &env, *term)?, index.clone()));
    }
    let above = Lvl(depth.0.saturating_add(count(binders.len())));
    let before = cx.def_count();
    let answer = unify_indices_at(cx, levels, above, Origin::CHECKER, &equations, 0);
    // A fit leaves its definitions in force, and nothing is read under them.
    cx.truncate_defs(before);
    match answer? {
        Indices::Yes(_) => Ok(true),
        Indices::No { .. } => Ok(false),
        Indices::Open { .. } => Err(CoreError::Malformed),
    }
}

/// The binders of a telescope, or an error of the compiler.
fn telescope(cx: &Cx, id: TelescopeId, origin: Origin) -> Result<Vec<Binder>, LowerError> {
    cx.store()
        .telescope(id)
        .map(<[Binder]>::to_vec)
        .ok_or(internal(origin, "a telescope the store does not hold"))
}

/// The free variables of a term in the positions that are not written as
/// erased, as indices into the environment around the function.
struct Walk<'a> {
    cx: &'a Cx,
    info: &'a CheckInfo,
}

impl Walk<'_> {
    /// Gathers into `free` the index, past the `bound` binders of the body, of
    /// each variable the term names at runtime.
    fn term(
        &self,
        term: TermId,
        bound: u32,
        free: &mut Vec<u32>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let store = self.cx.store();
        match store.term(term).ok_or(CoreError::BadId)? {
            Term::Var(ix) => {
                if let Some(outer) = ix.0.checked_sub(bound) {
                    free.push(outer);
                }
                Ok(())
            }
            Term::Global(_)
            | Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Meta(_)
            | Term::Sort(_)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Str(_)
            | Term::Decided(_)
            | Term::Join(_)
            | Term::Pi(..)
            | Term::TupleTy(..) => Ok(()),
            Term::Lam(telescope, body) => {
                let inner = bound.saturating_add(store.telescope_len(telescope));
                self.term(body, inner, free, next)
            }
            Term::App(fun, args) => {
                // A type former applied is a type, and nothing in it runs.
                if let Some(Term::TypeCon(_)) = store.term(fun) {
                    return Ok(());
                }
                self.term(fun, bound, free, next)?;
                let marks = self.callee_marks(fun)?;
                for (place, arg) in store.terms(args).iter().enumerate() {
                    if marks.as_ref().and_then(|marks| marks.get(place)) == Some(&Mark::Erased) {
                        continue;
                    }
                    self.term(*arg, bound, free, next)?;
                }
                Ok(())
            }
            Term::Let(id) => {
                let data = store.let_data(id).ok_or(CoreError::BadId)?;
                let mark = self.info.let_marks.get(id.index() as usize).copied();
                if mark != Some(Mark::Erased) {
                    self.term(data.value, bound, free, next)?;
                }
                self.term(data.body, bound.saturating_add(1), free, next)
            }
            Term::Tuple(ty, fields) => {
                let marks = match store.term(ty) {
                    Some(Term::TupleTy(telescope, _)) => Some(marks_of(self.cx, telescope)?),
                    _ => None,
                };
                for (place, field) in store.terms(fields).iter().enumerate() {
                    if marks.as_ref().and_then(|marks| marks.get(place)) == Some(&Mark::Erased) {
                        continue;
                    }
                    self.term(*field, bound, free, next)?;
                }
                Ok(())
            }
            Term::Proj(base, _, _) => self.term(base, bound, free, next),
            Term::Match(id) => {
                let data = store.match_data(id).ok_or(CoreError::BadId)?;
                self.term(data.scrutinee, bound, free, next)?;
                for branch in store.branches(data.branches) {
                    let fields = match branch.ctor {
                        Some(ctor) => {
                            let decl = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                            store.telescope_len(decl.fields)
                        }
                        None => count(store.names(branch.names).len()),
                    };
                    self.term(branch.body, bound.saturating_add(fields), free, next)?;
                }
                match data.default {
                    Some(body) => self.term(body, bound, free, next),
                    None => Ok(()),
                }
            }
            Term::Fix(id) => {
                let data = store.fix_data(id).ok_or(CoreError::BadId)?;
                let inner = bound
                    .saturating_add(store.telescope_len(data.telescope))
                    .saturating_add(1);
                self.term(data.body, inner, free, next)
            }
        }
    }

    /// The marks of a callee's binders when its signature is written as a
    /// function type: a global's declared type, or a constructor's parameters
    /// (all `0`) followed by its fields. `None` when they are not written.
    fn callee_marks(&self, fun: TermId) -> Result<Option<Vec<Mark>>, CoreError> {
        let store = self.cx.store();
        let signature = self.cx.signature();
        match store.term(fun).ok_or(CoreError::BadId)? {
            Term::Global(id) => {
                let ty = signature.global(id).ok_or(CoreError::BadId)?.ty;
                match store.term(ty) {
                    Some(Term::Pi(telescope, _)) => Ok(Some(marks_of(self.cx, telescope)?)),
                    _ => Ok(None),
                }
            }
            Term::Ctor(id) => {
                let ctor = signature.ctor(id).ok_or(CoreError::BadId)?;
                let decl = signature.type_con(ctor.type_con).ok_or(CoreError::BadId)?;
                let params = store.telescope_len(decl.params) as usize;
                let mut marks = vec![Mark::Erased; params];
                marks.extend(marks_of(self.cx, ctor.fields)?);
                Ok(Some(marks))
            }
            _ => Ok(None),
        }
    }
}

/// The marks of the binders of a telescope, in order.
fn marks_of(cx: &Cx, telescope: TelescopeId) -> Result<Vec<Mark>, CoreError> {
    Ok(cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .iter()
        .map(|binder| binder.mark)
        .collect())
}

/// Where a term stands, or the checker's place when the store has no record.
pub(crate) fn origin_of(cx: &Cx, term: TermId) -> Origin {
    cx.store().origin(term).unwrap_or(Origin::CHECKER)
}

/// An error of the compiler at `origin`.
pub(crate) fn internal(origin: Origin, what: &'static str) -> LowerError {
    LowerError::Internal { origin, what }
}

/// An error the core gave, as an error of the compiler at `origin`: a checked
/// program never makes the core fail.
pub fn core_error(origin: Origin, error: CoreError) -> LowerError {
    let what = match error {
        CoreError::TooDeep => "the term is nested too deep",
        CoreError::Arity => "a function got the wrong number of arguments",
        CoreError::BadId => "an id that this store does not hold",
        CoreError::BodyAlreadySet => "the body of this global was already set",
        CoreError::AlreadySolved => "this metavariable was solved already",
        CoreError::Malformed => "a core term that cannot be",
    };
    internal(origin, what)
}

/// A length as a `u32`. A run never makes more of anything than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
