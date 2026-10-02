//! `Objective` (`lang.md` 3.8): whether a type depends on what a thread
//! has seen. It is decided by looking at the type, as its class is:
//!
//! - an `At(Q, v)` is objective, whatever `Q` is;
//! - a declared type of the library is what the library says of it by name,
//!   and any other declared type is objective when its class is `0`, `*` or
//!   `1`, and is not when it is `tracked`;
//! - a type whose class is known to be `*` or `1` is objective;
//! - a `type` and a tuple type are objective when the type of every field
//!   of every constructor is, the type itself counting as one that is;
//! - a function type is objective;
//! - a `match` that does not reduce is objective when each of its branches
//!   is;
//! - a type variable of sort `* Type` or `1 Type` is objective, and any
//!   other type variable and an application of a variable are not decided.

use crate::class::{Class4, Locals, branch_bodies, class_of, known_class_of};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at, force_at};
use crate::ids::{Class, GlobalId, Lvl, MatchId, Name, TypeConId};
use crate::term::{Binder, SortClass};
use crate::value::{Elim, Env, Head, Value};

/// What `Objective` says of a type.
#[derive(Clone, Debug)]
pub enum Objective {
    /// The type is objective.
    Yes,
    /// It is not: it is, or it holds, this type, which says what its thread
    /// has seen or is of one thread.
    No(Part),
    /// It is not decided: this part of it is a type variable or an
    /// application of a variable, and the fact `Objective` of that part
    /// decides it.
    Open(Part),
}

/// A part of a type that was asked about.
#[derive(Clone, Debug)]
pub struct Part {
    /// The part.
    pub ty: Value,
    /// The names of the variables it stands under, past the ones of the
    /// type that was asked about, the outermost first.
    pub under: Vec<Name>,
}

/// Whether the type `ty`, which stands under `locals`, is objective.
pub fn objective(cx: &Cx, locals: Locals<'_>, ty: &Value) -> Result<Objective, CoreError> {
    let mut judge = Judge {
        cx,
        outer: locals,
        inner: Vec::new(),
        names: Vec::new(),
        formers: Vec::new(),
        matches: Vec::new(),
    };
    judge.judge(ty.clone(), 0)
}

/// One walk over a type. The variables below `outer.depth()` are the
/// caller's; the ones above are what the walk opened.
struct Judge<'a> {
    cx: &'a Cx,
    outer: Locals<'a>,
    /// The type of each variable the walk opened, when it has it.
    inner: Vec<Option<Value>>,
    /// Their names.
    names: Vec<Name>,
    /// The formers whose fields the walk is reading: a field that is one of
    /// them again counts as objective.
    formers: Vec<TypeConId>,
    /// The `match`es whose branches the walk is reading.
    matches: Vec<MatchId>,
}

impl Judge<'_> {
    fn level(&self) -> Lvl {
        let opened = u32::try_from(self.inner.len()).unwrap_or(u32::MAX);
        Lvl(self.outer.depth().saturating_add(opened))
    }

    fn type_of(&self, level: Lvl) -> Option<Value> {
        match level.0.checked_sub(self.outer.depth()) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).cloned().flatten(),
        }
    }

    fn part(&self, ty: Value) -> Part {
        Part {
            ty,
            under: self.names.clone(),
        }
    }

    fn close(&mut self, opened: usize) {
        let keep = self.inner.len().saturating_sub(opened);
        self.inner.truncate(keep);
        self.names.truncate(keep);
    }

    fn judge(&mut self, ty: Value, rec: u32) -> Result<Objective, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let forced = force_at(self.cx, ty, rec)?;
        // A `match` that does not reduce is read branch by branch.
        if let Value::Rigid(_, spine) = &forced
            && let Some(Elim::Match(id, env)) = spine.last()
        {
            return self.branches(*id, env, next);
        }
        // What the library says by name comes before the class: an `Access`
        // is not objective, and neither is what holds one.
        if let Value::Rigid(Head::Global(id), spine) = &forced
            && spine.iter().all(|elim| matches!(elim, Elim::App(_)))
            && let Some(answer) = self.by_name(*id)
        {
            return Ok(match answer {
                true => Objective::Yes,
                false => Objective::No(self.part(forced)),
            });
        }
        let lookup = |level: Lvl| self.type_of(level);
        let seen = Locals::Lookup(self.level(), &lookup);
        // A content only mentions a value of a type in the program.
        if matches!(
            known_class_of(self.cx, seen, &forced)?,
            Class::One | Class::Many
        ) {
            return Ok(Objective::Yes);
        }
        match &forced {
            Value::Sort(..) | Value::Pi(..) => Ok(Objective::Yes),
            Value::TupleTy(closure, _) => {
                let binders = self.cx.store().telescope(closure.telescope);
                let binders = binders.ok_or(CoreError::BadId)?.to_vec();
                self.fields(&binders, closure.env.clone(), next)
            }
            Value::TypeCon(id, args) => self.former(*id, args, forced.clone(), next),
            Value::Array(parts) => self.judge(parts.0.clone(), next),
            Value::Rigid(Head::Global(id), spine)
                if spine.iter().all(|elim| matches!(elim, Elim::App(_))) =>
            {
                let decl = self.cx.signature().global(*id).ok_or(CoreError::BadId)?;
                if decl.body.is_some() {
                    return Ok(Objective::Open(self.part(forced)));
                }
                // Any other declared type: a token is of one thread, and a
                // fact is not.
                Ok(match class_of(self.cx, seen, &forced)? {
                    Class4::Zero | Class4::Many | Class4::One => Objective::Yes,
                    Class4::Tracked => Objective::No(self.part(forced)),
                    Class4::Unknown => Objective::Open(self.part(forced)),
                })
            }
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                let sort = match self.type_of(*level) {
                    Some(ty) => Some(force_at(self.cx, ty, next)?),
                    None => None,
                };
                Ok(match sort {
                    Some(Value::Sort(_, SortClass::Many | SortClass::One)) => Objective::Yes,
                    _ => Objective::Open(self.part(forced)),
                })
            }
            _ => Ok(Objective::Open(self.part(forced))),
        }
    }

    /// What the library says of a declared type by its name.
    fn by_name(&self, id: GlobalId) -> Option<bool> {
        let signature = self.cx.signature();
        if signature.builtins().at == Some(id) {
            return Some(true);
        }
        signature.objective_by_name(id)
    }

    /// A `type` at its arguments: every field of every constructor.
    fn former(
        &mut self,
        id: TypeConId,
        args: &[Value],
        whole: Value,
        rec: u32,
    ) -> Result<Objective, CoreError> {
        if self.formers.contains(&id) {
            return Ok(Objective::Yes);
        }
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let params = self.cx.store().telescope_len(decl.params) as usize;
        let ctors = decl.ctors.clone();
        let Some(given) = args.get(..params) else {
            return Ok(Objective::Open(self.part(whole)));
        };
        self.formers.push(id);
        let mut found = Ok(Objective::Yes);
        for ctor in ctors {
            let fields = self
                .cx
                .signature()
                .ctor(ctor)
                .and_then(|decl| self.cx.store().telescope(decl.fields))
                .ok_or(CoreError::BadId)?
                .to_vec();
            let env = Env::empty().extend(given.iter().cloned());
            found = self.fields(&fields, env, rec);
            if !matches!(found, Ok(Objective::Yes)) {
                break;
            }
        }
        self.formers.pop();
        found
    }

    /// A run of fields, each opened for the ones after it.
    fn fields(
        &mut self,
        binders: &[Binder],
        mut env: Env,
        rec: u32,
    ) -> Result<Objective, CoreError> {
        let mut opened = 0usize;
        let mut found = Ok(Objective::Yes);
        for binder in binders {
            let ty = match eval_at(self.cx, &env, binder.ty, rec) {
                Ok(ty) => ty,
                Err(error) => {
                    found = Err(error);
                    break;
                }
            };
            found = self.judge(ty.clone(), rec);
            if !matches!(found, Ok(Objective::Yes)) {
                break;
            }
            env = env.push(Value::var(self.level()));
            self.inner.push(Some(ty));
            self.names.push(binder.name);
            opened = opened.saturating_add(1);
        }
        self.close(opened);
        found
    }

    /// A `match` that does not reduce: each of its branches. A branch that
    /// is the same `match` again adds nothing.
    fn branches(&mut self, id: MatchId, env: &Env, rec: u32) -> Result<Objective, CoreError> {
        if self.matches.contains(&id) {
            return Ok(Objective::Yes);
        }
        let bodies = branch_bodies(self.cx, self.level(), id, env, rec)?;
        self.matches.push(id);
        let mut found = Ok(Objective::Yes);
        for body in bodies {
            let opened = body.under.len();
            self.inner.extend(body.under.iter().map(|_| None));
            self.names.extend(body.under.iter().copied());
            found = self.judge(body.value, rec);
            self.close(opened);
            if !matches!(found, Ok(Objective::Yes)) {
                break;
            }
        }
        self.matches.pop();
        found
    }
}
