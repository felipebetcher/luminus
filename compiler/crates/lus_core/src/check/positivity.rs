//! Strict positivity of `type` definitions (`lang.md` 2.4).
//!
//! A type may mention itself in a field only in a strictly positive position:
//! as the type of the field, or as the result of a function type, never as a
//! parameter of one. The check runs on values, so a type former is unfolded
//! before it is read and `Not(Self)` is caught. The types of a cycle of forward
//! declarations are one group and are checked together.
//!
//! A definition that recurses on a list gives one stuck `match` after another,
//! every one of them the same node of the term: `shape(items, spare)` opens to
//! a `match` on `items` whose branch calls itself on the tail. The walk reads
//! each such node once, which is what it takes for the walk to end.
//!
//! The pass also fills `positive_params`: for each type former, which of its
//! parameters it uses only positively. That table is what lets `List(Self)`
//! pass, so the caller gives the groups in definition order and every type
//! former is checked before anything that mentions it.

use std::cell::RefCell;

use crate::check::{CheckCode, CheckError, CheckInfo, Datum};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, OpenBinder, close_body, eval_at, force_at, open_telescope};
use crate::ids::{GlobalId, Lvl, MatchId, Name, TelescopeId, TypeConId};
use crate::term::Binder;
use crate::value::{Closure, Elim, Env, Head, Spine, Value};

/// Checks every constructor of every type former of one group and fills
/// `positive_params` for each of them. The errors come back in the order the
/// fields are declared; a `CoreError` is a fault of the compiler.
///
/// The group is one `type` definition, or the types of one cycle of forward
/// declarations. The caller gives the groups in definition order: rule 5 reads
/// the `positive_params` of a type former that another group already checked,
/// and one that no group has checked yet is `CoreError::BadId`.
pub fn check(
    cx: &Cx,
    group: &[TypeConId],
    info: &mut CheckInfo,
) -> Result<Vec<CheckError>, CoreError> {
    fill_positive_params(cx, group, info)?;
    let mut errors = Vec::new();
    for &id in group {
        let inside = RefCell::new(Vec::new());
        let run = Run {
            cx,
            info,
            look: Looking::Types(group),
            inside: &inside,
        };
        for field in fields_of(cx, id)? {
            if let Some(reason) = run.positive(field.ty, field.at)? {
                errors.push(error_at(cx, &field.binder, reason)?);
            }
        }
    }
    Ok(errors)
}

// ---- the rules that refuse a field -----------------------------------------

/// Rule 3: the occurrence is the type of a binder of a function type.
const LEFT_OF_ARROW: &str = "to the left of an arrow";

/// Rules 2 and 5: the occurrence is an index of a type former.
const IN_AN_INDEX: &str = "in an index of `D`";

/// Rule 5: the occurrence is in a parameter that the former does not use
/// positively.
const IN_A_PARAMETER: &str = "in parameter `p` of `D`, which `D` does not use positively";

/// Rule 6: the occurrence is in an argument of a declared former whose binder
/// is not a `Type`.
const NOT_A_TYPE: &str = "in an argument of `f`, which is not a `Type`";

/// Rule 2: the occurrence is in a parameter of a type of the group. Nothing is
/// known of a type that is still being defined, so no occurrence may stand in
/// its arguments.
const IN_A_PARAMETER_OF_SELF: &str = "in a parameter of `D`, which is being defined";

/// Rule 7: the occurrence stands under something the checker cannot look
/// through, a stuck `match` or a variable applied included.
const STUCK: &str = "under a term that is stuck, so the checker cannot see where it stands";

// ---- what the walk looks for ------------------------------------------------

/// What the walk looks for: the type formers of the group, or the variable of
/// one parameter when `positive_params` is being computed.
#[derive(Clone, Copy)]
enum Looking<'a> {
    /// The type formers being defined.
    Types(&'a [TypeConId]),
    /// The variable of one parameter of one type former.
    Param(Lvl),
}

impl Looking<'_> {
    /// True when this type former is one of the ones being defined.
    fn has_type(self, id: TypeConId) -> bool {
        matches!(self, Looking::Types(group) if group.contains(&id))
    }

    /// True when this variable is the parameter the walk looks for.
    fn is_param(self, level: Lvl) -> bool {
        matches!(self, Looking::Param(target) if target == level)
    }
}

/// What the walk found where it looked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Hit {
    /// A type former of the group.
    Type(TypeConId),
    /// The variable of the parameter.
    Param,
}

/// The type former or the declared function that a rule names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Blamed {
    /// A type former: `D` of the rules.
    Type(TypeConId),
    /// A declared function or type former: `f` of rule 6.
    Function(GlobalId),
}

/// Why a field is not strictly positive: what occurred, the rule that refused
/// it, and what that rule names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Reason {
    hit: Hit,
    rule: &'static str,
    blamed: Option<Blamed>,
    parameter: Option<Name>,
}

impl Reason {
    /// The occurrence and the rule it broke.
    fn new(hit: Hit, rule: &'static str) -> Reason {
        Reason {
            hit,
            rule,
            blamed: None,
            parameter: None,
        }
    }

    /// The type former the rule names.
    fn by_type(mut self, id: TypeConId) -> Reason {
        self.blamed = Some(Blamed::Type(id));
        self
    }

    /// The declared function the rule names.
    fn by_function(mut self, id: GlobalId) -> Reason {
        self.blamed = Some(Blamed::Function(id));
        self
    }

    /// The parameter the rule names.
    fn at_parameter(mut self, name: Name) -> Reason {
        self.parameter = Some(name);
        self
    }
}

/// Where the walk stands: how many variables are in scope, so that a binder it
/// opens gets a variable of its own, and how deep it has recursed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct At {
    level: Lvl,
    depth: u32,
}

impl At {
    /// Where a field of a type former stands: under the parameters and the
    /// fields before it.
    fn field(level: u32) -> At {
        At {
            level: Lvl(level),
            depth: 0,
        }
    }

    /// One step deeper, or `TooDeep` when the walk has gone far enough.
    fn deeper(self) -> Result<At, CoreError> {
        if self.depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        Ok(At {
            level: self.level,
            depth: self.depth.saturating_add(1),
        })
    }

    /// Under `count` binders that were opened with fresh variables.
    fn under(self, count: u32) -> At {
        At {
            level: Lvl(self.level.0.saturating_add(count)),
            depth: self.depth,
        }
    }
}

/// What the walk reads: the terms and the top level, the table of what every
/// type former uses positively, and what it looks for.
#[derive(Clone, Copy)]
struct Run<'a> {
    cx: &'a Cx,
    info: &'a CheckInfo,
    look: Looking<'a>,
    /// The stuck `match`es the walk stands inside, so that a definition which
    /// opens to the same one again is read once and not for ever.
    inside: &'a RefCell<Vec<MatchId>>,
}

impl Run<'_> {
    /// Whether a type is strictly positive in what the run looks for, and the
    /// rule that refused it when it is not (rules 1 to 7, below).
    fn positive(&self, value: Value, at: At) -> Result<Option<Reason>, CoreError> {
        let at = at.deeper()?;
        let value = force_at(self.cx, value, at.depth)?;
        // Rule 1: nothing the run looks for stands in this type.
        let Some(hit) = self.occurs(value.clone(), at)? else {
            return Ok(None);
        };
        match &value {
            // Rule 2.
            Value::TypeCon(id, args) if self.look.has_type(*id) => self.in_self(*id, args, at),
            // Rule 5.
            Value::TypeCon(id, args) => self.in_former(*id, args, at),
            // Rule 3.
            Value::Pi(closure) => self.in_function(closure, at),
            // Rule 4.
            Value::TupleTy(closure, _) => self.in_tuple(closure, at),
            // Rule 2 for a parameter: the variable itself, with nothing
            // applied to it, is where the parameter may stand.
            Value::Rigid(Head::Var(level), spine)
                if self.look.is_param(*level) && spine.is_empty() =>
            {
                Ok(None)
            }
            // Rule 6.
            Value::Rigid(Head::Global(id), spine) => self.in_declared(*id, spine, hit, at),
            // Rule 7.
            _ => Ok(Some(Reason::new(hit, STUCK))),
        }
    }

    /// Rule 2: a type former of the group. It may stand applied to its own
    /// arguments, and no member of the group may occur in them.
    fn in_self(&self, id: TypeConId, args: &[Value], at: At) -> Result<Option<Reason>, CoreError> {
        let params = params_of(self.cx, id)?;
        for (place, arg) in args.iter().enumerate() {
            let Some(hit) = self.occurs(arg.clone(), at)? else {
                continue;
            };
            let reason = match params.get(place) {
                Some(binder) => Reason::new(hit, IN_A_PARAMETER_OF_SELF).at_parameter(binder.name),
                None => Reason::new(hit, IN_AN_INDEX),
            };
            return Ok(Some(reason.by_type(id)));
        }
        Ok(None)
    }

    /// Rule 5: another type former. An argument of a parameter it uses
    /// positively is itself checked; every other argument must hold no
    /// occurrence.
    fn in_former(
        &self,
        id: TypeConId,
        args: &[Value],
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let params = params_of(self.cx, id)?;
        let flags = flags_of(self.info, id, params.len())?;
        for (place, arg) in args.iter().enumerate() {
            match (params.get(place), flags.get(place)) {
                (Some(_), Some(true)) => {
                    if let Some(reason) = self.positive(arg.clone(), at)? {
                        return Ok(Some(reason));
                    }
                }
                (Some(binder), _) => {
                    if let Some(hit) = self.occurs(arg.clone(), at)? {
                        let reason = Reason::new(hit, IN_A_PARAMETER)
                            .by_type(id)
                            .at_parameter(binder.name);
                        return Ok(Some(reason));
                    }
                }
                // Past the parameters stand the indices.
                (None, _) => {
                    if let Some(hit) = self.occurs(arg.clone(), at)? {
                        return Ok(Some(Reason::new(hit, IN_AN_INDEX).by_type(id)));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Rule 3: a function type. Nothing may occur in the type of a binder, and
    /// the result is positive.
    fn in_function(&self, closure: &Closure, at: At) -> Result<Option<Reason>, CoreError> {
        let (binders, fresh) = self.open(closure, at)?;
        let inner = at.under(count(binders.len()));
        for binder in &binders {
            if let Some(hit) = self.occurs(binder.ty.clone(), inner)? {
                return Ok(Some(Reason::new(hit, LEFT_OF_ARROW)));
            }
        }
        let result = close_body(self.cx, closure, &fresh, at.depth)?;
        self.positive(result, inner)
    }

    /// Rule 4: a tuple type. Every field is positive.
    fn in_tuple(&self, closure: &Closure, at: At) -> Result<Option<Reason>, CoreError> {
        let (binders, _) = self.open(closure, at)?;
        let inner = at.under(count(binders.len()));
        for binder in &binders {
            if let Some(reason) = self.positive(binder.ty.clone(), inner)? {
                return Ok(Some(reason));
            }
        }
        Ok(None)
    }

    /// Rule 6: a global with no body, applied. It is taken to be positive in
    /// the arguments whose binder is a `Type`, which is what `Ptr(Self)` and
    /// `CellPerm(Self, ..)` need, and nothing may occur in the others.
    fn in_declared(
        &self,
        id: GlobalId,
        spine: &Spine,
        hit: Hit,
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let refused = Ok(Some(Reason::new(hit, STUCK)));
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let (ty, has_body) = (decl.ty, decl.body.is_some());
        let [Elim::App(args)] = spine.as_slice() else {
            return refused;
        };
        // A global that is stuck although it has a body is an opaque one: what
        // it stands for never opens, so nothing of it can be seen.
        if has_body {
            return refused;
        }
        let ty = eval_at(self.cx, &Env::empty(), ty, at.depth)?;
        let Value::Pi(closure) = force_at(self.cx, ty, at.depth)? else {
            return refused;
        };
        if self.cx.store().telescope_len(closure.telescope) as usize != args.len() {
            return refused;
        }
        let binders = open_telescope(self.cx, &closure, args, at.depth)?;
        for (binder, arg) in binders.iter().zip(args.iter()) {
            let is_type = matches!(
                force_at(self.cx, binder.ty.clone(), at.depth)?,
                Value::Sort(_)
            );
            if is_type {
                if let Some(reason) = self.positive(arg.clone(), at)? {
                    return Ok(Some(reason));
                }
            } else if let Some(hit) = self.occurs(arg.clone(), at)? {
                return Ok(Some(Reason::new(hit, NOT_A_TYPE).by_function(id)));
            }
        }
        Ok(None)
    }

    /// The first thing the run looks for that occurs in a value. The check
    /// unfolds: it runs on the forced value and forces under every head it
    /// meets, so `Const(Self)` holds no occurrence when `Const` drops its
    /// argument.
    ///
    /// It does not look inside the body of a local function that waits for its
    /// arguments: the body needs the environment of the call that never came,
    /// and a loop is refused as a type by another check anyway.
    fn occurs(&self, value: Value, at: At) -> Result<Option<Hit>, CoreError> {
        let at = at.deeper()?;
        let value = force_at(self.cx, value, at.depth)?;
        match value {
            Value::TypeCon(id, args) => {
                if self.look.has_type(id) {
                    return Ok(Some(Hit::Type(id)));
                }
                self.occurs_in_all(&args, at)
            }
            Value::Ctor(_, args) => self.occurs_in_all(&args, at),
            // The type a tuple was written with is not compared anywhere,
            // and every field of it is a field of the tuple.
            Value::Tuple(_, fields) => self.occurs_in_all(&fields, at),
            Value::Rigid(head, spine) => {
                if let Head::Var(level) = head
                    && self.look.is_param(level)
                {
                    return Ok(Some(Hit::Param));
                }
                self.occurs_in_spine(&spine, at)
            }
            Value::Flex(_, spine) => self.occurs_in_spine(&spine, at),
            Value::Unfold(_, spine, _) => self.occurs_in_spine(&spine, at),
            Value::Pi(closure) | Value::Lam(closure) => {
                let (binders, fresh) = self.open(&closure, at)?;
                let inner = at.under(count(binders.len()));
                for binder in &binders {
                    if let Some(hit) = self.occurs(binder.ty.clone(), inner)? {
                        return Ok(Some(hit));
                    }
                }
                let body = close_body(self.cx, &closure, &fresh, at.depth)?;
                self.occurs(body, inner)
            }
            // The body of a tuple type is the tuple type itself, so its
            // binders are all there is to look at.
            Value::TupleTy(closure, _) => {
                let (binders, _) = self.open(&closure, at)?;
                let inner = at.under(count(binders.len()));
                for binder in &binders {
                    if let Some(hit) = self.occurs(binder.ty.clone(), inner)? {
                        return Ok(Some(hit));
                    }
                }
                Ok(None)
            }
            Value::Sort(_) | Value::Nat(_) | Value::U64(_) | Value::Str(_) => Ok(None),
        }
    }

    /// The first occurrence in a list of values.
    fn occurs_in_all(&self, values: &[Value], at: At) -> Result<Option<Hit>, CoreError> {
        for value in values {
            if let Some(hit) = self.occurs(value.clone(), at)? {
                return Ok(Some(hit));
            }
        }
        Ok(None)
    }

    /// The first occurrence in what waits on a stuck value.
    fn occurs_in_spine(&self, spine: &Spine, at: At) -> Result<Option<Hit>, CoreError> {
        for elim in spine {
            let found = match elim {
                Elim::App(args) => self.occurs_in_all(args, at)?,
                Elim::Proj(_, _) => None,
                Elim::Match(id, env) => self.occurs_in_match(*id, env, at)?,
            };
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// The first occurrence in the branches of a `match` that waits on a stuck
    /// value. A branch body stands under the fields of its constructor, so it
    /// is evaluated under a fresh variable for each of them. The motive is the
    /// type of the `match` and not part of what it stands for, so it is not
    /// read.
    fn occurs_in_match(&self, id: MatchId, env: &Env, at: At) -> Result<Option<Hit>, CoreError> {
        let at = at.deeper()?;
        // A definition that recurses opens to this same node again and again,
        // each time on what the branch before it bound. Reading it once is
        // what the branches say; reading it for ever is what they do not.
        if !self.enter(id) {
            return Ok(None);
        }
        let found = self.in_branches(id, env, at);
        self.leave();
        found
    }

    /// Whether this node of the term is one the walk is not already inside.
    /// A node it is inside is left alone, and the walk ends.
    fn enter(&self, id: MatchId) -> bool {
        let mut inside = self.inside.borrow_mut();
        if inside.contains(&id) {
            return false;
        }
        inside.push(id);
        true
    }

    /// Leaves the node the walk just read.
    fn leave(&self) {
        self.inside.borrow_mut().pop();
    }

    /// The branches of one such `match`, once the walk knows it is not inside
    /// it already.
    fn in_branches(&self, id: MatchId, env: &Env, at: At) -> Result<Option<Hit>, CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let branches = self.cx.store().branches(data.branches).to_vec();
        for branch in branches {
            let bound = match branch.ctor {
                Some(ctor) => {
                    let decl = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                    self.cx.store().telescope_len(decl.fields)
                }
                // A tuple branch binds every field of the tuple, and the names
                // its pattern wrote are what says how many there are.
                None => count(self.cx.store().names(branch.names).len()),
            };
            let mut inner = env.clone();
            for _ in 0..bound {
                inner = inner.push(Value::var(inner.level()));
            }
            let body = eval_at(self.cx, &inner, branch.body, at.depth)?;
            if let Some(hit) = self.occurs(body, at.under(bound))? {
                return Ok(Some(hit));
            }
        }
        // A catch-all stands under no binder: its name is the scrutinee.
        if let Some(body) = data.default {
            let body = eval_at(self.cx, env, body, at.depth)?;
            if let Some(hit) = self.occurs(body, at)? {
                return Ok(Some(hit));
            }
        }
        Ok(None)
    }

    /// The binders of a closure, with a fresh variable for each one. The
    /// variables stand above every variable in scope, so none of them is the
    /// parameter the run may be looking for.
    fn open(&self, closure: &Closure, at: At) -> Result<(Vec<OpenBinder>, Vec<Value>), CoreError> {
        let binders = self.cx.store().telescope_len(closure.telescope);
        let fresh: Vec<Value> = (0..binders)
            .map(|step| Value::var(Lvl(at.level.0.saturating_add(step))))
            .collect();
        let open = open_telescope(self.cx, closure, &fresh, at.depth)?;
        Ok((open, fresh))
    }
}

// ---- the fields of a type former --------------------------------------------

/// One field of one constructor: the binder it was declared with, its type as
/// a value under fresh variables, and where it stands.
struct Field {
    binder: Binder,
    ty: Value,
    at: At,
}

/// Every field of every constructor of a type former, in declaration order.
/// The parameters of the type and the fields before each one are fresh
/// variables, the parameter of place `i` at level `i`.
fn fields_of(cx: &Cx, id: TypeConId) -> Result<Vec<Field>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let (params, ctors) = (decl.params, decl.ctors.clone());
    let (_, env) = open_binders(cx, params, &Env::empty(), 0)?;
    let mut fields = Vec::new();
    for ctor in ctors {
        let telescope = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?.fields;
        let (open, _) = open_binders(cx, telescope, &env, 0)?;
        for (place, (binder, ty)) in open.into_iter().enumerate() {
            fields.push(Field {
                binder,
                ty,
                at: At::field(env.len().saturating_add(count(place))),
            });
        }
    }
    Ok(fields)
}

/// Every binder of a telescope with its type evaluated, and the environment
/// that gives each one a fresh variable.
fn open_binders(
    cx: &Cx,
    telescope: TelescopeId,
    env: &Env,
    depth: u32,
) -> Result<(Vec<(Binder, Value)>, Env), CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = env.clone();
    let mut open = Vec::with_capacity(binders.len());
    for binder in binders {
        let ty = eval_at(cx, &env, binder.ty, depth)?;
        open.push((binder, ty));
        env = env.push(Value::var(env.level()));
    }
    Ok((open, env))
}

/// The parameters of a type former.
fn params_of(cx: &Cx, id: TypeConId) -> Result<Vec<Binder>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    Ok(cx
        .store()
        .telescope(decl.params)
        .ok_or(CoreError::BadId)?
        .to_vec())
}

// ---- the table of positive parameters ---------------------------------------

/// Which parameters of the type formers of a group are used only positively.
///
/// The question is the one of the rules, with the variable of the parameter in
/// place of the group. Every parameter starts positive and one is turned off
/// when a field refuses it. A type former reads its own answer, since `List(T)`
/// holds a `List(T)`, so the answers are taken again until none changes; a
/// parameter only ever goes from positive to not, so that ends.
fn fill_positive_params(
    cx: &Cx,
    group: &[TypeConId],
    info: &mut CheckInfo,
) -> Result<(), CoreError> {
    for &id in group {
        let arity = params_of(cx, id)?.len();
        record(info, id, vec![true; arity])?;
    }
    loop {
        let mut changed = false;
        for &id in group {
            let arity = count(params_of(cx, id)?.len());
            for place in 0..arity {
                if !flag(info, id, place)? {
                    continue;
                }
                let inside = RefCell::new(Vec::new());
                let run = Run {
                    cx,
                    info,
                    look: Looking::Param(Lvl(place)),
                    inside: &inside,
                };
                if !uses_positively(&run, id)? {
                    set_flag(info, id, place)?;
                    changed = true;
                }
            }
        }
        if !changed {
            return Ok(());
        }
    }
}

/// True when every field of every constructor is positive in what the run
/// looks for.
fn uses_positively(run: &Run, id: TypeConId) -> Result<bool, CoreError> {
    for field in fields_of(run.cx, id)? {
        if run.positive(field.ty, field.at)?.is_some() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Writes what a type former uses positively into the table, growing it to the
/// id it was given.
fn record(info: &mut CheckInfo, id: TypeConId, flags: Vec<bool>) -> Result<(), CoreError> {
    let place = id.index() as usize;
    if info.positive_params.len() <= place {
        info.positive_params
            .resize(place.saturating_add(1), Vec::new());
    }
    *info
        .positive_params
        .get_mut(place)
        .ok_or(CoreError::BadId)? = flags;
    Ok(())
}

/// Whether the parameter at `place` is still taken to be positive.
fn flag(info: &CheckInfo, id: TypeConId, place: u32) -> Result<bool, CoreError> {
    info.positive_params
        .get(id.index() as usize)
        .and_then(|flags| flags.get(place as usize))
        .copied()
        .ok_or(CoreError::BadId)
}

/// Says that the parameter at `place` is not used positively.
fn set_flag(info: &mut CheckInfo, id: TypeConId, place: u32) -> Result<(), CoreError> {
    let flag = info
        .positive_params
        .get_mut(id.index() as usize)
        .and_then(|flags| flags.get_mut(place as usize))
        .ok_or(CoreError::BadId)?;
    *flag = false;
    Ok(())
}

/// What a type former uses positively. A type former that no group has checked
/// yet is a fault of the driver: the groups come in definition order.
fn flags_of(info: &CheckInfo, id: TypeConId, arity: usize) -> Result<&[bool], CoreError> {
    let flags = info
        .positive_params
        .get(id.index() as usize)
        .ok_or(CoreError::BadId)?;
    if flags.len() != arity {
        return Err(CoreError::BadId);
    }
    Ok(flags)
}

// ---- the error --------------------------------------------------------------

/// LUS5004 where the type of the field stands: the field, what occurred in it,
/// the rule that refused it, and what that rule names.
fn error_at(cx: &Cx, binder: &Binder, reason: Reason) -> Result<CheckError, CoreError> {
    let origin = cx.store().origin(binder.ty).ok_or(CoreError::BadId)?;
    let mut error = CheckError::new(origin, CheckCode::NotStrictlyPositive)
        .with("field", Datum::Name(binder.name));
    // Only the table of positive parameters looks for a variable, and it
    // reports no error, so every occurrence an error shows is a type former.
    if let Hit::Type(id) = reason.hit {
        error = error.with("occurrence", Datum::TypeCon(id));
    }
    error = error.with("rule", Datum::Text(reason.rule));
    match reason.blamed {
        Some(Blamed::Type(id)) => error = error.with("former", Datum::TypeCon(id)),
        Some(Blamed::Function(id)) => error = error.with("function", Datum::Global(id)),
        None => {}
    }
    if let Some(name) = reason.parameter {
        error = error.with("parameter", Datum::Name(name));
    }
    Ok(error)
}

/// A length as a `u32`. A program never declares more than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
