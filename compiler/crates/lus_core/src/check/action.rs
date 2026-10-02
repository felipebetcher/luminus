//! Actions (rule 6 of `lang.md` 1.3). A definition is an action when it runs
//! or is tracked and has a binder or a result declared used once, or when
//! its body calls an action. A declared function is one by its type alone.
//! Nothing is written on the definition: the table is worked out here, as
//! the table of what may not end is (`check::ends`).
//!
//! **By its type.** A binder or a result is declared used once by a class
//! that is known: the mark `tracked`, or a type of class `tracked` with no
//! variable deciding it, and the same for `1` where whatever the program
//! holds once acts (`Signature::resources_act`). A `0 function` counts
//! nothing and is no action.
//!
//! **By its body.** A mention of an action in a position that runs is
//! enough, as for what may not end: `apply(act)` hands `act` to someone who
//! calls it. The body is read as it is written, and a definition that is
//! erased by its type is no action whatever its body holds: a call of an
//! action there is an error, which [`call_in_erased`] finds.
//!
//! **A call that is no term.** A call is a term only when its callee is no
//! action and every argument that holds a code address is closed and holds
//! no action; where whatever the program holds once acts, a call through a
//! function value that is not known is no term either. Such a call never
//! reduces, which is evaluation's part (`eval::call_is_term`). It stands in
//! code only, so one in an erased position is LUS4021: [`call_in_erased`]
//! finds the first. And a binding whose value runs one has no definition:
//! its name is a new value that only its type speaks of
//! ([`binds_a_new_value`]).
//!
//! **A function value that is not known** is one the program holds. A
//! variable held at `0` only mentions a function and holds no code address,
//! so a call through it in an erased position is a term: `Eq(f(a), f(b))`
//! in the type of `cong` is one.
//!
//! Evaluation reads the signature and no table of a pass, so
//! [`fill_actions`] writes its answers there too.

use super::CheckInfo;
use super::erased::{erased_by_type, used_once_under};
use super::typing::{Locals, field_type_at};
use crate::class::{self, Class4, class_of};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Code, Cx, close_body, code_given, eval_at, force_at, gives_a_new_value};
use crate::eval::{open_telescope, project_at};
use crate::ids::{GlobalId, Lvl, Name, Origin, PlaceId, TelescopeId, TermId};
use crate::signature::{GlobalKind, Signature};
use crate::store::TermStore;
use crate::term::{Binder, Form, PiClass, Place, Range, Term, Written};
use crate::value::{Env, Value};

// ---- the table ---------------------------------------------------------------

/// Fills `action` for one group of globals: a cycle of forward declarations,
/// or one definition. The groups are run callees first, so a mention outside
/// the group is read from the table as it stands. Each action is written to
/// the signature too, which is where evaluation reads it.
pub fn fill_actions(
    cx: &mut Cx,
    group: &[GlobalId],
    info: &mut CheckInfo,
) -> Result<(), CoreError> {
    // The body of each member that its type does not settle.
    let mut bodies = Vec::with_capacity(group.len());
    for &id in group {
        let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
        let by_type = action_by_type(cx, decl.ty)?;
        set(info, id, by_type);
        let open = !by_type
            && decl.kind == GlobalKind::Def
            && !cx.signature().is_ghost(id)
            && !erased_by_type(cx, decl.ty)?;
        bodies.push(decl.body.filter(|_| open));
    }
    // The answer for one member depends on the others, so the group is
    // walked again until nothing is raised. Each iteration raises at least
    // one member, so there are at most as many iterations as members.
    loop {
        let mut raised = false;
        for (position, &id) in group.iter().enumerate() {
            if global_is_action(info, id) {
                continue;
            }
            let Some(body) = bodies.get(position).copied().flatten() else {
                continue;
            };
            let table: &CheckInfo = info;
            let acts = |id: GlobalId| global_is_action(table, id);
            if runs_an_action(cx.store(), cx.signature(), &acts, body, 0)?.is_some() {
                set(info, id, true);
                raised = true;
            }
        }
        if !raised {
            break;
        }
    }
    for &id in group {
        if global_is_action(info, id) {
            cx.signature_mut().set_action(id)?;
        }
    }
    Ok(())
}

/// Whether the global is an action, as the table has it. A global the table
/// does not reach yet is a no.
pub fn global_is_action(info: &CheckInfo, id: GlobalId) -> bool {
    info.action
        .get(id.index() as usize)
        .copied()
        .unwrap_or(false)
}

/// Whether a function of this type is an action by its type alone: it runs
/// or is tracked, and a binder or the result is declared used once, through
/// every `Pi` of a curried type. A `0 function` counts nothing and is none;
/// neither is what its type erases, which has no such binder. A type that
/// is no function type is the type of no call.
pub fn action_by_type(cx: &Cx, ty: TermId) -> Result<bool, CoreError> {
    let value = eval_at(cx, &Env::empty(), ty, 0)?;
    acts_by_type(cx, Lvl(0), &|_| None, &value, false)
}

/// The same of a type that stands under variables: `depth` of them, each
/// with the type `outer` gives. It is how a call through a variable is
/// read, a parameter, a field of a key or a function value held at `0`:
/// the call is no term when the type of its callee is such a type,
/// whatever its head (rule 6 of `lang.md` 1.3). With `once`, a binder or a
/// result of a class known to be `1` counts as one declared `tracked`
/// does: a type known to be used once (rule 2).
pub fn acts_by_type(
    cx: &Cx,
    depth: Lvl,
    outer: &dyn Fn(Lvl) -> Option<Value>,
    ty: &Value,
    once: bool,
) -> Result<bool, CoreError> {
    let mut value = force_at(cx, ty.clone(), 0)?;
    if !matches!(value, Value::Pi(..)) {
        return Ok(false);
    }
    // The types of the binders opened so far, which stand after `depth`.
    let mut types: Vec<Value> = Vec::new();
    for step in 0..MAX_DEPTH {
        let under = Lvl(depth.0.saturating_add(count(types.len())));
        let known = types.clone();
        let lookup = move |level: Lvl| match level.0.checked_sub(depth.0) {
            Some(inner) => known.get(inner as usize).cloned(),
            None => outer(level),
        };
        let Value::Pi(closure, class) = value else {
            // The result: a type gives no value to hold, and anything else
            // is held at the class it is known to have.
            if matches!(value, Value::Sort(..)) {
                return Ok(false);
            }
            let locals = class::Locals::Lookup(under, &lookup);
            return Ok(used_once_under(cx, locals, Written::None, &value, once)?.is_some());
        };
        if class == PiClass::Zero {
            return Ok(false);
        }
        let binders = cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let vars: Vec<Value> = (0..binders.len())
            .map(|at| Value::var(Lvl(under.0.saturating_add(count(at)))))
            .collect();
        let opened = open_telescope(cx, &closure, &vars, step)?;
        for (binder, open) in binders.iter().zip(opened) {
            let known = types.clone();
            let lookup = move |level: Lvl| match level.0.checked_sub(depth.0) {
                Some(inner) => known.get(inner as usize).cloned(),
                None => outer(level),
            };
            let here = Lvl(depth.0.saturating_add(count(types.len())));
            let locals = class::Locals::Lookup(here, &lookup);
            if used_once_under(cx, locals, binder.written, &open.ty, once)?.is_some() {
                return Ok(true);
            }
            types.push(open.ty);
        }
        value = force_at(cx, close_body(cx, &closure, &vars, step)?, step)?;
    }
    // A type nested that deep is one no source wrote.
    Err(CoreError::TooDeep)
}

/// Whether a call through this callee is no term by the type of the callee
/// (rule 6 of `lang.md` 1.3): the callee is a variable, or a field of one,
/// whose type the environment knows, and that type is a function type that
/// acts. A callee the environment knows no type of is not read.
pub fn callee_acts(cx: &Cx, env: &Env, callee: &Value, rec: u32) -> Result<bool, CoreError> {
    let Value::Rigid(crate::value::Head::Var(level), spine) = callee else {
        return Ok(false);
    };
    let Some(ty) = env.type_at(*level) else {
        return Ok(false);
    };
    let mut ty = ty.clone();
    let mut base = Value::var(*level);
    for elim in spine {
        let crate::value::Elim::Proj(field, name) = elim else {
            return Ok(false);
        };
        let Ok((_, field_ty)) = field_type_at(cx, &base, &ty, *field, rec) else {
            return Ok(false);
        };
        base = project_at(cx, base, *field, *name, rec)?;
        ty = field_ty;
    }
    acts_by_type(cx, env.level(), &|at| env.type_at(at).cloned(), &ty, true)
}

/// Writes the answer for one global, growing the table to it.
fn set(info: &mut CheckInfo, id: GlobalId, answer: bool) {
    let position = id.index() as usize;
    if info.action.len() <= position {
        info.action.resize(position.saturating_add(1), false);
    }
    if let Some(slot) = info.action.get_mut(position) {
        *slot = answer;
    }
}

// ---- what a term runs --------------------------------------------------------

/// Where the first mention of an action stands in a position of the term
/// that runs: what the term computes when it runs, and not the types it is
/// written with, the motive of a `match`, or the parameters of a
/// constructor, which are erased. `acts` says which globals are actions.
///
/// The order is the order of the source, as `ends::runtime_may_not_end_at`
/// reads it, and the arguments of a call are all read, since which of them
/// are erased is not written on the term.
pub fn runs_an_action(
    store: &TermStore,
    signature: &Signature,
    acts: &dyn Fn(GlobalId) -> bool,
    term: TermId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let all = |parts: &[TermId]| -> Result<Option<Origin>, CoreError> {
        for part in parts {
            if let Some(origin) = runs_an_action(store, signature, acts, *part, next)? {
                return Ok(Some(origin));
            }
        }
        Ok(None)
    };
    // The fields of a value that is built: one that is the bare name of a
    // definition is held, not run.
    let held = |parts: &[TermId]| -> Result<Option<Origin>, CoreError> {
        for part in parts {
            if matches!(store.term(*part), Some(Term::Global(_))) {
                continue;
            }
            if let Some(origin) = runs_an_action(store, signature, acts, *part, next)? {
                return Ok(Some(origin));
            }
        }
        Ok(None)
    };
    match store.term(term).ok_or(CoreError::BadId)? {
        Term::Global(id) => match acts(id) {
            true => Ok(Some(store.origin(term).ok_or(CoreError::BadId)?)),
            false => Ok(None),
        },
        Term::Var(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Decided(_)
        | Term::Pi(..)
        | Term::TupleTy(..)
        | Term::Array(..)
        | Term::Ref(..)
        | Term::Mut(..)
        | Term::Val(_)
        | Term::Place(_) => Ok(None),
        Term::Lend(_, place) | Term::Read(place) => {
            run_in_place(store, signature, acts, place, next)
        }
        Term::Write(place, value) => {
            if let Some(origin) = run_in_place(store, signature, acts, place, next)? {
                return Ok(Some(origin));
            }
            all(&[value])
        }
        Term::List(_, items) => all(store.terms(items)),
        Term::Repeat(_, item, _) => all(&[item]),
        // What runs is the value form (`lang.md` 2.15).
        Term::Const(_, value) => all(&[value]),
        Term::Lam(_, body) => all(&[body]),
        Term::App(fun, args) => {
            if let Some(origin) = all(&[fun])? {
                return Ok(Some(origin));
            }
            let fields = match store.term(fun).ok_or(CoreError::BadId)? {
                Term::Ctor(id) => {
                    let ctor = signature.ctor(id).ok_or(CoreError::BadId)?;
                    let decl = signature.type_con(ctor.type_con).ok_or(CoreError::BadId)?;
                    Some(store.telescope(decl.params).ok_or(CoreError::BadId)?.len())
                }
                _ => None,
            };
            let Some(skip) = fields else {
                return all(store.terms(args));
            };
            // A constructor applied to the name of an action holds it and
            // calls nothing: an instance of a trait is a value form, and no
            // action (`lang.md` 2.15 and 4.7).
            held(store.terms(args).get(skip..).unwrap_or_default())
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            all(&[data.value, data.body])
        }
        Term::Tuple(_, fields) => held(store.terms(fields)),
        Term::Proj(base, _, _) => all(&[base]),
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            if let Some(origin) = all(&[data.scrutinee])? {
                return Ok(Some(origin));
            }
            // The hypotheses of a branch are erased (`lang.md` 2.6): only
            // the body runs.
            for branch in store.branches(data.branches) {
                if let Some(origin) = all(&[branch.body])? {
                    return Ok(Some(origin));
                }
            }
            match data.default {
                Some(body) => all(&[body]),
                None => Ok(None),
            }
        }
        Term::Fix(id) => all(&[store.fix_data(id).ok_or(CoreError::BadId)?.body]),
        // A form that makes or takes a token is an action where it stands:
        // the cell of a local, its end, a cut and a mend (`lang.md` 2.10).
        // The address of a field is an addition, and a term.
        Term::Form(id) => {
            let form = store.form(id).ok_or(CoreError::BadId)?;
            match form.acts() {
                true => Ok(Some(store.origin(term).ok_or(CoreError::BadId)?)),
                false => match form {
                    Form::Field(at, ..) => all(&[at]),
                    _ => Ok(None),
                },
            }
        }
    }
}

/// The same, in the indices of a place: the index of a cell of an array is
/// computed where the place is read, written or lent.
fn run_in_place(
    store: &TermStore,
    signature: &Signature,
    acts: &dyn Fn(GlobalId) -> bool,
    id: PlaceId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    match store.place(id).ok_or(CoreError::BadId)? {
        Place::Cell(_) | Place::Abstract(_) | Place::Static => Ok(None),
        Place::Term(term) => runs_an_action(store, signature, acts, term, next),
        Place::Val(inner) | Place::Proj(inner, ..) => {
            run_in_place(store, signature, acts, inner, next)
        }
        Place::Index(inner, index) => {
            if let Some(origin) = run_in_place(store, signature, acts, inner, next)? {
                return Ok(Some(origin));
            }
            runs_an_action(store, signature, acts, index, next)
        }
    }
}

// ---- a binding with no definition ----------------------------------------------

/// Whether the value of a binding gives a new value: it is a call that is no
/// term, or it runs an action on its way (`lang.md` 2.7 and rule 6 of 1.3).
/// Such a binding has no definition, so nothing unfolds its name, and two
/// calls with equal arguments are two values. The value stands under the
/// binders of `locals`. It is evaluation's own test, asked where a pass
/// brings the binding into scope.
pub fn binds_a_new_value(
    cx: &Cx,
    locals: &Locals,
    value: TermId,
    rec: u32,
) -> Result<bool, CoreError> {
    gives_a_new_value(cx, locals.env(), value, rec)
}

/// Whether a type is a function type that runs: a value of it is a code
/// address (`lang.md` 2.5).
fn runs(cx: &Cx, locals: class::Locals<'_>, ty: Value, rec: u32) -> Result<bool, CoreError> {
    let forced = force_at(cx, ty, rec)?;
    if !matches!(forced, Value::Pi(..)) {
        return Ok(false);
    }
    Ok(class_of(cx, locals, &forced)? == Class4::Many)
}

// ---- a call in an erased position ----------------------------------------------

/// A call that is no term, found where none may stand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NoTerm {
    /// Where the call stands.
    pub origin: Origin,
    /// The global it calls, when its callee is one.
    pub callee: Option<GlobalId>,
}

/// The first call that is no term in a term that stands in an erased
/// position: a type, an argument for a binder held at `0`, the value of a
/// binding written `0`, the body of an erased function (LUS4021). The term
/// stands under the binders of `locals`.
///
/// A function value that is not known is one a variable of the program
/// holds (`lang.md` 2.15), which `Cx::in_program` says of the binders of
/// `locals`. A variable held at `0` only mentions a function, as the `f` of
/// `cong` does; so does every binder the term brings itself, which an
/// erased position holds at `0`. A call through such a variable, and a call
/// that is given one, is a term here. It is read only where whatever the
/// program holds once acts.
pub fn call_in_erased(
    cx: &Cx,
    locals: &Locals,
    term: TermId,
    rec: u32,
) -> Result<Option<NoTerm>, CoreError> {
    let resources_act = cx.signature().resources_act();
    let mut scan = Scan {
        cx,
        outer: locals,
        inner: 0,
        env: locals.env().clone(),
        resources_act,
    };
    scan.term(term, rec)
}

/// The walk of [`call_in_erased`].
struct Scan<'a> {
    cx: &'a Cx,
    /// The binders the term stands under.
    outer: &'a Locals,
    /// How many binders the walk has gone under.
    inner: u32,
    /// What every binder in scope stands for.
    env: Env,
    resources_act: bool,
}

impl Scan<'_> {
    /// The level the next binder takes.
    fn level(&self) -> Lvl {
        Lvl(self.outer.depth().0.saturating_add(self.inner))
    }

    /// Goes under one binder that stands for itself.
    fn push(&mut self) {
        self.env = self.env.push(Value::var(self.level()));
        self.inner = self.inner.saturating_add(1);
    }

    /// Leaves the binders past `inner`, with the environment that stood
    /// there.
    fn leave(&mut self, inner: u32, env: Env) {
        self.inner = inner;
        self.env = env;
    }

    /// Whether the variable at a level holds a function the program does
    /// not know: a binder of the scope the term stands in that is a
    /// variable of the program.
    fn holds_unknown(&self, level: Lvl) -> bool {
        level.0 < self.outer.depth().0 && self.cx.in_program(level)
    }

    fn term(&mut self, term: TermId, rec: u32) -> Result<Option<NoTerm>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match self.cx.store().term(term).ok_or(CoreError::BadId)? {
            Term::Var(_)
            | Term::Global(_)
            | Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Meta(_)
            | Term::Sort(..)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Decided(_) => Ok(None),
            Term::Pi(telescope, body, _) | Term::Lam(telescope, body) => {
                self.under(telescope, &[body], next)
            }
            Term::TupleTy(telescope, _) => self.under(telescope, &[], next),
            Term::App(fun, args) => {
                if let Some(found) = self.call(term, fun, args, next)? {
                    return Ok(Some(found));
                }
                if let Some(found) = self.term(fun, next)? {
                    return Ok(Some(found));
                }
                self.terms(args, next)
            }
            Term::Let(id) => {
                let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
                if let Some(found) = self.parts(&[data.ty, data.value], next)? {
                    return Ok(Some(found));
                }
                let (inner, env) = (self.inner, self.env.clone());
                // The binding is transparent here: its value is what the
                // name stands for.
                let value = eval_at(self.cx, &self.env, data.value, next)?;
                self.env = self.env.push(value);
                self.inner = self.inner.saturating_add(1);
                let found = self.term(data.body, next);
                self.leave(inner, env);
                found
            }
            Term::Tuple(ty, fields) => {
                if let Some(found) = self.term(ty, next)? {
                    return Ok(Some(found));
                }
                self.terms(fields, next)
            }
            Term::Proj(base, _, _) => self.term(base, next),
            Term::Match(id) => self.matching(id, next),
            Term::Fix(id) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                let (inner, env) = (self.inner, self.env.clone());
                let found = self.fix(data.telescope, data.result, data.body, next);
                self.leave(inner, env);
                found
            }
            Term::Array(elem, len) => self.parts(&[elem, len], next),
            Term::Ref(ty, place) | Term::Mut(ty, place) => {
                if let Some(found) = self.term(ty, next)? {
                    return Ok(Some(found));
                }
                self.place(place, next)
            }
            Term::Lend(_, place) | Term::Read(place) | Term::Val(place) | Term::Place(place) => {
                self.place(place, next)
            }
            Term::Write(place, value) => {
                if let Some(found) = self.place(place, next)? {
                    return Ok(Some(found));
                }
                self.term(value, next)
            }
            Term::List(elem, items) => {
                if let Some(found) = self.term(elem, next)? {
                    return Ok(Some(found));
                }
                self.terms(items, next)
            }
            Term::Repeat(elem, item, count) => self.parts(&[elem, item, count], next),
            Term::Const(written, value) => self.parts(&[written, value], next),
            Term::Form(id) => {
                let form = self.cx.store().form(id).ok_or(CoreError::BadId)?;
                if form.acts() {
                    let origin = self.cx.store().origin(term).ok_or(CoreError::BadId)?;
                    return Ok(Some(NoTerm {
                        origin,
                        callee: None,
                    }));
                }
                let parts = self.cx.store().form_parts(form);
                self.parts(&parts, next)
            }
        }
    }

    /// A list of terms, in order.
    fn parts(&mut self, parts: &[TermId], rec: u32) -> Result<Option<NoTerm>, CoreError> {
        for part in parts {
            if let Some(found) = self.term(*part, rec)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// A run of terms, in order.
    fn terms(&mut self, terms: Range<TermId>, rec: u32) -> Result<Option<NoTerm>, CoreError> {
        let parts = self.cx.store().terms(terms).to_vec();
        self.parts(&parts, rec)
    }

    /// The types of the binders of a telescope, each under the ones before
    /// it, and then what stands under all of them.
    fn under(
        &mut self,
        telescope: TelescopeId,
        bodies: &[TermId],
        rec: u32,
    ) -> Result<Option<NoTerm>, CoreError> {
        let (inner, env) = (self.inner, self.env.clone());
        let found = self.binders(telescope, rec).and_then(|found| match found {
            Some(found) => Ok(Some(found)),
            None => self.parts(bodies, rec),
        });
        self.leave(inner, env);
        found
    }

    /// Goes under the binders of a telescope, reading the type of each on
    /// the way. The caller leaves them.
    fn binders(&mut self, telescope: TelescopeId, rec: u32) -> Result<Option<NoTerm>, CoreError> {
        let binders: Vec<Binder> = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for binder in binders {
            if let Some(found) = self.term(binder.ty, rec)? {
                return Ok(Some(found));
            }
            self.push();
        }
        Ok(None)
    }

    /// A local function: its binders, its result under them, then its body
    /// under them and its own name.
    fn fix(
        &mut self,
        telescope: TelescopeId,
        result: TermId,
        body: TermId,
        rec: u32,
    ) -> Result<Option<NoTerm>, CoreError> {
        if let Some(found) = self.binders(telescope, rec)? {
            return Ok(Some(found));
        }
        if let Some(found) = self.term(result, rec)? {
            return Ok(Some(found));
        }
        self.push();
        self.term(body, rec)
    }

    /// A `match`: its scrutinee, its motive under the scrutinee, each branch
    /// under its fields and its hypotheses, then its catch-all.
    fn matching(&mut self, id: crate::ids::MatchId, rec: u32) -> Result<Option<NoTerm>, CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        if let Some(found) = self.term(data.scrutinee, rec)? {
            return Ok(Some(found));
        }
        let (inner, env) = (self.inner, self.env.clone());
        self.push();
        let found = self.term(data.motive, rec);
        self.leave(inner, env.clone());
        if let Some(found) = found? {
            return Ok(Some(found));
        }
        for branch in self.cx.store().branches(data.branches).to_vec() {
            let fields = match branch.ctor {
                Some(ctor) => {
                    let decl = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                    self.cx.store().telescope_len(decl.fields)
                }
                None => branch.names.len(),
            };
            for _ in 0..fields {
                self.push();
            }
            let found = self
                .binders(branch.hypotheses, rec)
                .and_then(|found| match found {
                    Some(found) => Ok(Some(found)),
                    None => self.term(branch.body, rec),
                });
            self.leave(inner, env.clone());
            if let Some(found) = found? {
                return Ok(Some(found));
            }
        }
        match data.default {
            Some(body) => self.term(body, rec),
            None => Ok(None),
        }
    }

    /// The indices of a place, from its head outwards.
    fn place(&mut self, id: PlaceId, rec: u32) -> Result<Option<NoTerm>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match self.cx.store().place(id).ok_or(CoreError::BadId)? {
            Place::Cell(_) | Place::Abstract(_) | Place::Static => Ok(None),
            Place::Term(term) => self.term(term, next),
            Place::Val(inner) | Place::Proj(inner, ..) => self.place(inner, next),
            Place::Index(inner, index) => {
                if let Some(found) = self.place(inner, next)? {
                    return Ok(Some(found));
                }
                self.term(index, next)
            }
        }
    }

    /// Whether one call is no term.
    fn call(
        &mut self,
        term: TermId,
        fun: TermId,
        args: Range<TermId>,
        rec: u32,
    ) -> Result<Option<NoTerm>, CoreError> {
        let origin = self.cx.store().origin(term).ok_or(CoreError::BadId)?;
        match self.cx.store().term(fun).ok_or(CoreError::BadId)? {
            Term::Global(id) => {
                let found = Some(NoTerm {
                    origin,
                    callee: Some(id),
                });
                if self.cx.signature().is_action(id) {
                    return Ok(found);
                }
                let mut values = Vec::new();
                for arg in self.cx.store().terms(args).to_vec() {
                    values.push(eval_at(self.cx, &self.env, arg, rec)?);
                }
                Ok(match code_given(self.cx, id, &values, rec)? {
                    Code::Closed => None,
                    Code::Action => found,
                    Code::Open => found.filter(|_| self.resources_act),
                })
            }
            Term::Var(_) | Term::Proj(..) => {
                let found = Some(NoTerm {
                    origin,
                    callee: None,
                });
                // A field of an instance is the definition it holds there.
                let callee = eval_at(self.cx, &self.env, fun, rec)?;
                if let Some(id) = crate::eval::callee_global(self.cx, callee.clone(), rec)? {
                    let mut values = Vec::new();
                    for arg in self.cx.store().terms(args).to_vec() {
                        values.push(eval_at(self.cx, &self.env, arg, rec)?);
                    }
                    let found = Some(NoTerm {
                        origin,
                        callee: Some(id),
                    });
                    if self.cx.signature().is_action(id) {
                        return Ok(found);
                    }
                    return Ok(match code_given(self.cx, id, &values, rec)? {
                        Code::Closed => None,
                        Code::Action => found,
                        Code::Open => found.filter(|_| self.resources_act),
                    });
                }
                // By the type of the callee, whatever holds it.
                let callee = force_at(self.cx, callee, rec)?;
                if callee_acts(self.cx, &self.env, &callee, rec)? {
                    return Ok(found);
                }
                match self.resources_act && self.through_unknown(fun, rec)? {
                    true => Ok(found),
                    false => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    /// Whether a callee that is a path is a function value that is not
    /// known, of a function type that runs.
    fn through_unknown(&mut self, fun: TermId, rec: u32) -> Result<bool, CoreError> {
        // The fields of the path, the innermost first, and the variable it
        // stands on.
        let mut fields = Vec::new();
        let mut current = fun;
        let ix = loop {
            match self.cx.store().term(current).ok_or(CoreError::BadId)? {
                Term::Var(ix) => break ix,
                Term::Proj(base, field, _) => {
                    fields.push(field);
                    current = base;
                }
                _ => return Ok(false),
            }
            if fields.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
        };
        let level = Lvl::of_index(self.level(), ix).ok_or(CoreError::BadId)?;
        if !self.holds_unknown(level) {
            return Ok(false);
        }
        let Some(mut ty) = self.outer.ty(level).cloned() else {
            return Ok(false);
        };
        let mut value = Value::var(level);
        for field in fields.into_iter().rev() {
            // A path the types do not carry is no call this walk reads.
            let Ok((_, field_ty)) = field_type_at(self.cx, &value, &ty, field, rec) else {
                return Ok(false);
            };
            value = project_at(self.cx, value, field, Name(0), rec)?;
            ty = field_ty;
        }
        let lookup = |level: Lvl| self.outer.ty(level).cloned();
        let seen = class::Locals::Lookup(self.outer.depth(), &lookup);
        runs(self.cx, seen, ty, rec)
    }
}

/// A length as a `u32`. No term holds more binders than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table_answers_no_past_its_end() {
        let info = CheckInfo::default();
        assert!(!global_is_action(&info, GlobalId::new(0)));
        assert!(!global_is_action(&info, GlobalId::new(7)));
    }

    #[test]
    fn writing_one_answer_grows_the_table() {
        let mut info = CheckInfo::default();
        set(&mut info, GlobalId::new(2), true);
        assert_eq!(info.action, vec![false, false, true]);
        set(&mut info, GlobalId::new(0), true);
        assert_eq!(info.action, vec![true, false, true]);
        set(&mut info, GlobalId::new(2), false);
        assert_eq!(info.action, vec![true, false, false]);
    }
}
