//! `depth` (`lang.md` 3.6): the bounds of the `Mask`s a type reaches. The
//! depth of a type is the largest of them, and `0` when it reaches none.
//! It is computed by looking at the type:
//!
//! - `Mask(thread, bound)` reaches `bound`;
//! - a `type` and a tuple type reach what the types of their fields reach,
//!   and an applied declared former what its parameters that are types
//!   reach. A field that is the `type` again at the same parameters reaches
//!   nothing more, and at other parameters what the `type` reaches there;
//! - a `match` that does not reduce reaches what each of its branches
//!   reaches;
//! - a function type of class `0`, erased or tracked, reaches what the
//!   types of its binders and its result reach;
//! - a `Trade(Give, Get, bound)` reaches what `Give` and `Get` reach, and
//!   `bound`;
//! - an `Invariant` reaches nothing;
//! - a type variable, an application of a variable and a call that does not
//!   reduce reach `depth` of themselves, which nothing computes;
//! - any other type reaches nothing.
//!
//! The same walk says whether a type mentions a `Mask`, a `RootMask`, an
//! `Above` or an `Opened`, which are never stored (`lang.md` 4.8). There it
//! reads no function type, whose binders and result are where those four
//! stand, and no `Trade`, which is one; and a part that nothing computes
//! mentions nothing that is known.

use std::rc::Rc;

use crate::class::{Class4, Locals, branch_bodies, class_of};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, apply_at, close_body, eval_at, force_at, open_telescope};
use crate::ids::{GlobalId, Lvl, MatchId, Name, Origin, TypeConId};
use crate::level::LevelGraph;
use crate::term::Binder;
use crate::value::{Args, Closure, Elim, Env, Head, Value};

/// One thing a type reaches.
#[derive(Clone, Debug)]
pub struct Reach {
    /// The bound, a `Nat`: that of a `Mask` or of a `Trade`, or `depth(X)`
    /// for a part `X` that nothing computes.
    pub bound: Value,
    /// The part of the type that reaches it: the `Mask`, the `Trade`, or
    /// the part that is not computed.
    pub ty: Value,
    /// Whether the bound was read off the type. It is `depth` of the part
    /// otherwise, an atom of `lang.md` 3.1.
    pub computed: bool,
    /// The names of the variables the part stands under, past the ones of
    /// the type that was asked about, the outermost first.
    pub under: Vec<Name>,
    /// Where it stands in the type that was asked about: the name of each
    /// field the walk went into, the outermost first.
    pub path: Vec<Name>,
}

/// How many applications of `type`s one walk stands inside at once. A `type`
/// that holds itself at parameters that never come back, `Self(.Succ(n))`,
/// reaches without end, and the walk stops here.
pub const MAX_FORMERS: usize = 256;

/// How many applications of `type`s one walk reads in all. A `type` that
/// holds itself twice at other parameters is not deep and does not end in
/// years.
pub const MAX_FORMERS_READ: u32 = MAX_DEPTH;

/// Everything the type `ty`, which stands under `locals`, reaches, in the
/// order the walk meets it: the fields in order, the constructors in order,
/// and a `type` met again at other parameters read where it stands.
///
/// `levels` takes the edges that comparing the parameters of a `type` with
/// those it was met at records. A reach that does not end is `TooDeep`.
pub fn reaches(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: Locals<'_>,
    ty: &Value,
) -> Result<Vec<Reach>, CoreError> {
    let mut judge = Judge {
        cx,
        levels,
        read: 0,
        outer: locals,
        inner: Vec::new(),
        names: Vec::new(),
        path: Vec::new(),
        formers: Vec::new(),
        matches: Vec::new(),
        found: Vec::new(),
        stored: false,
    };
    judge.judge(ty.clone(), 0)?;
    Ok(judge.found)
}

/// The first `Mask`, `RootMask`, `Above` or `Opened` that the type `ty`
/// mentions (`lang.md` 4.8), with the fields it stands under: `ty` of the
/// answer is the mention. A family of types is read under its binders.
pub fn stored(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: Locals<'_>,
    ty: &Value,
) -> Result<Option<Reach>, CoreError> {
    let mut judge = Judge {
        cx,
        levels,
        read: 0,
        outer: locals,
        inner: Vec::new(),
        names: Vec::new(),
        path: Vec::new(),
        formers: Vec::new(),
        matches: Vec::new(),
        found: Vec::new(),
        stored: true,
    };
    let mut ty = ty.clone();
    for rec in 0..MAX_DEPTH {
        let Value::Lam(closure) = force_at(judge.cx, ty.clone(), rec)? else {
            break;
        };
        let binders = judge.cx.store().telescope(closure.telescope);
        let binders = binders.ok_or(CoreError::BadId)?.to_vec();
        let fresh: Vec<Value> = binders
            .iter()
            .map(|binder| judge.open(binder.name, None))
            .collect();
        ty = close_body(judge.cx, &closure, &fresh, rec)?;
    }
    judge.judge(ty, 0)?;
    Ok(judge.found.into_iter().next())
}

/// The `P` of a value that is `depth(P)`.
pub fn depth_of(cx: &Cx, value: &Value, rec: u32) -> Result<Option<Value>, CoreError> {
    let Some(depth) = cx.signature().builtins().depth else {
        return Ok(None);
    };
    let Value::Rigid(Head::Global(id), spine) = force_at(cx, value.clone(), rec)? else {
        return Ok(None);
    };
    if id != depth {
        return Ok(None);
    }
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    Ok(match &args[..] {
        [of] => Some(of.clone()),
        _ => None,
    })
}

/// One walk over a type. The variables below `outer.depth()` are the
/// caller's; the ones above are what the walk opened.
struct Judge<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    /// How many applications of `type`s were read so far.
    read: u32,
    outer: Locals<'a>,
    /// The type of each variable the walk opened, when it has it.
    inner: Vec<Option<Value>>,
    /// Their names.
    names: Vec<Name>,
    /// The fields the walk is inside of.
    path: Vec<Name>,
    /// The formers whose fields the walk is reading, each with its
    /// parameters: a field that is one of them again at the same parameters
    /// reaches nothing more.
    formers: Vec<(TypeConId, Vec<Value>)>,
    /// The `match`es whose branches the walk is reading.
    matches: Vec<MatchId>,
    /// What was reached so far.
    found: Vec<Reach>,
    /// True for the walk that looks for what is never stored
    /// (`lang.md` 4.8), and not for bounds.
    stored: bool,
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

    fn close(&mut self, opened: usize) {
        let keep = self.inner.len().saturating_sub(opened);
        self.inner.truncate(keep);
        self.names.truncate(keep);
    }

    /// Opens one variable for what comes after it.
    fn open(&mut self, name: Name, ty: Option<Value>) -> Value {
        let var = Value::var(self.level());
        self.inner.push(ty);
        self.names.push(name);
        var
    }

    fn reach(&mut self, bound: Value, ty: Value, computed: bool) {
        self.found.push(Reach {
            bound,
            ty,
            computed,
            under: self.names.clone(),
            path: self.path.clone(),
        });
    }

    /// A part that nothing computes reaches `depth` of itself.
    fn atom(&mut self, ty: Value) -> Result<(), CoreError> {
        if self.stored {
            return Ok(());
        }
        let depth = self.cx.signature().builtins().depth;
        let depth = depth.ok_or(CoreError::Malformed)?;
        let args: Args = Rc::from(vec![ty.clone()]);
        let bound = Value::Rigid(Head::Global(depth), vec![Elim::App(args)]);
        self.reach(bound, ty, false);
        Ok(())
    }

    fn judge(&mut self, ty: Value, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let forced = force_at(self.cx, ty, rec)?;
        // A `match` that does not reduce is read branch by branch.
        if let Value::Rigid(_, spine) = &forced
            && let Some(Elim::Match(id, env)) = spine.last()
        {
            let (id, env) = (*id, env.clone());
            return self.branches(id, &env, next);
        }
        match &forced {
            Value::TupleTy(closure, _) => {
                let binders = self.cx.store().telescope(closure.telescope);
                let binders = binders.ok_or(CoreError::BadId)?.to_vec();
                self.fields(&binders, closure.env.clone(), next)
            }
            Value::TypeCon(id, args) => self.former(*id, args, next),
            Value::Array(parts) => self.judge(parts.0.clone(), next),
            // The binders and the result of a function are where a mask
            // stands (`lang.md` 4.8).
            Value::Pi(..) if self.stored => Ok(()),
            Value::Pi(closure, _) => {
                // A function that runs holds a code address and no token.
                let class = {
                    let lookup = |level: Lvl| self.type_of(level);
                    let seen = Locals::Lookup(self.level(), &lookup);
                    class_of(self.cx, seen, &forced)?
                };
                if class != Class4::Zero {
                    return Ok(());
                }
                self.function(closure, next)
            }
            Value::Rigid(Head::Global(id), spine) => {
                let (id, spine) = (*id, spine.clone());
                self.declared(id, &spine, forced, next)
            }
            Value::Rigid(Head::Var(_), _) => self.atom(forced),
            _ => Ok(()),
        }
    }

    /// A declared type at its arguments, or a call that does not reduce.
    fn declared(
        &mut self,
        id: GlobalId,
        spine: &[Elim],
        whole: Value,
        rec: u32,
    ) -> Result<(), CoreError> {
        let builtins = *self.cx.signature().builtins();
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let (declared, has_body) = (decl.ty, decl.body.is_some());
        let args: &[Value] = match spine {
            [] => &[],
            [Elim::App(args)] => args,
            // A field of a declared value, or a call of what a call gave:
            // nothing reads it.
            _ => return self.atom(whole),
        };
        if has_body {
            return self.atom(whole);
        }
        // An `Invariant` is a fact, and what its content reaches is behind
        // its level.
        if builtins.invariant == Some(id) {
            return Ok(());
        }
        if self.stored {
            let never = [
                builtins.mask,
                builtins.root_mask,
                builtins.above,
                builtins.opened,
            ];
            if never.contains(&Some(id)) {
                self.reach(whole.clone(), whole, true);
                return Ok(());
            }
            // A `Trade` is used as a function is called: `Give` is what its
            // use takes and `Get` what it gives.
            if builtins.trade == Some(id) {
                return Ok(());
            }
        }
        if builtins.mask == Some(id) {
            if let [_, bound] = args {
                self.reach(bound.clone(), whole, true);
            }
            return Ok(());
        }
        // The parameters that are types, and the families of types.
        let ty = eval_at(self.cx, &Env::empty(), declared, rec)?;
        if let Value::Pi(closure, _) = force_at(self.cx, ty, rec)? {
            let binders = open_telescope(self.cx, &closure, args, rec)?;
            for (binder, arg) in binders.iter().zip(args.iter()) {
                self.parameter(binder.ty.clone(), arg.clone(), rec)?;
            }
        }
        if builtins.trade == Some(id)
            && let [_, _, bound] = args
        {
            self.reach(bound.clone(), whole, true);
        }
        Ok(())
    }

    /// An argument of a declared former: a type is read, and a family of
    /// types is read under its parameters.
    fn parameter(&mut self, sort: Value, arg: Value, rec: u32) -> Result<(), CoreError> {
        let mut sort = force_at(self.cx, sort, rec)?;
        let mut arg = arg;
        let mut opened = 0usize;
        let mut found = Ok(());
        for _ in 0..MAX_DEPTH {
            match sort {
                Value::Sort(..) => {
                    found = self.judge(arg, rec);
                    break;
                }
                Value::Pi(closure, _) => {
                    let binders = self.cx.store().telescope(closure.telescope);
                    let binders = binders.ok_or(CoreError::BadId)?.to_vec();
                    let mut fresh = Vec::with_capacity(binders.len());
                    for binder in &binders {
                        fresh.push(self.open(binder.name, None));
                        opened = opened.saturating_add(1);
                    }
                    let result = close_body(self.cx, &closure, &fresh, rec)?;
                    sort = force_at(self.cx, result, rec)?;
                    arg = apply_at(self.cx, arg, Args::from(fresh), rec)?;
                }
                _ => break,
            }
        }
        self.close(opened);
        found
    }

    /// A function type of class `0`: the types of its binders and its
    /// result.
    fn function(&mut self, closure: &Closure, rec: u32) -> Result<(), CoreError> {
        let binders = self.cx.store().telescope(closure.telescope);
        let binders = binders.ok_or(CoreError::BadId)?.to_vec();
        let mut env = closure.env.clone();
        let mut fresh = Vec::with_capacity(binders.len());
        let mut found = Ok(());
        for binder in &binders {
            let ty = match eval_at(self.cx, &env, binder.ty, rec) {
                Ok(ty) => ty,
                Err(error) => {
                    found = Err(error);
                    break;
                }
            };
            found = self.judge(ty.clone(), rec);
            if found.is_err() {
                break;
            }
            let var = self.open(binder.name, Some(ty));
            env = env.push(var.clone());
            fresh.push(var);
        }
        if found.is_ok() && fresh.len() == binders.len() {
            found = match close_body(self.cx, closure, &fresh, rec) {
                Ok(result) => self.judge(result, rec),
                Err(error) => Err(error),
            };
        }
        self.close(fresh.len());
        found
    }

    /// Whether two lists of parameters of one `type` are the same.
    fn same(&mut self, held: &[Value], given: &[Value], rec: u32) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: self.level(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        for (left, right) in held.iter().zip(given) {
            let same = convert_at(self.cx, self.levels, at, left, right, &mut NoSolving, rec)?;
            if !same.is_equal() {
                return Ok(false);
            }
        }
        Ok(held.len() == given.len())
    }

    /// A `type` at its arguments: every field of every constructor. Met
    /// again inside itself at the same parameters it reaches nothing more,
    /// and at other parameters it is read there (`lang.md` 3.6).
    fn former(&mut self, id: TypeConId, args: &[Value], rec: u32) -> Result<(), CoreError> {
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let params = self.cx.store().telescope_len(decl.params) as usize;
        let ctors = decl.ctors.clone();
        let Some(given) = args.get(..params) else {
            return Ok(());
        };
        let given = given.to_vec();
        for at in 0..self.formers.len() {
            let Some((former, held)) = self.formers.get(at).cloned() else {
                break;
            };
            if former == id && self.same(&held, &given, rec)? {
                return Ok(());
            }
        }
        if self.formers.len() >= MAX_FORMERS || self.read >= MAX_FORMERS_READ {
            return Err(CoreError::TooDeep);
        }
        self.read = self.read.saturating_add(1);
        self.formers.push((id, given.clone()));
        let mut found = Ok(());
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
            if found.is_err() {
                break;
            }
        }
        self.formers.pop();
        found
    }

    /// A run of fields, each opened for the ones after it.
    fn fields(&mut self, binders: &[Binder], mut env: Env, rec: u32) -> Result<(), CoreError> {
        let mut opened = 0usize;
        let mut found = Ok(());
        for binder in binders {
            let ty = match eval_at(self.cx, &env, binder.ty, rec) {
                Ok(ty) => ty,
                Err(error) => {
                    found = Err(error);
                    break;
                }
            };
            self.path.push(binder.name);
            found = self.judge(ty.clone(), rec);
            self.path.pop();
            if found.is_err() {
                break;
            }
            let var = self.open(binder.name, Some(ty));
            env = env.push(var);
            opened = opened.saturating_add(1);
        }
        self.close(opened);
        found
    }

    /// A `match` that does not reduce: each of its branches. A branch that
    /// is the same `match` again reaches nothing more.
    fn branches(&mut self, id: MatchId, env: &Env, rec: u32) -> Result<(), CoreError> {
        if self.matches.contains(&id) {
            return Ok(());
        }
        let bodies = branch_bodies(self.cx, self.level(), id, env, rec)?;
        self.matches.push(id);
        let mut found = Ok(());
        for body in bodies {
            let opened = body.under.len();
            self.inner.extend(body.under.iter().map(|_| None));
            self.names.extend(body.under.iter().copied());
            found = self.judge(body.value, rec);
            self.close(opened);
            if found.is_err() {
                break;
            }
        }
        self.matches.pop();
        found
    }
}
