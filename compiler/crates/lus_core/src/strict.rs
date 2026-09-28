//! The strict evaluator of `const` (`lang.md` 2.15): a closed term is run
//! to its value form, as the machine would run it, and the value is written
//! back as a term.
//!
//! Evaluation in `eval.rs` is lazy: a call is glued and unfolded when someone
//! looks. That is what conversion wants, and it is wrong for running a
//! program: a `loop` of ten thousand turns would be ten thousand glued calls
//! nested in one another. Here what runs is evaluated before it is passed,
//! and a call in tail position is taken by iteration, so a loop turns in
//! place and never deepens the stack. What is erased, a type or a proof, is
//! left to the lazy evaluator: it never runs, and running it could only get
//! stuck where the program does not.
//!
//! Every node visited is a step. Past the limit the evaluation is cut short,
//! which is a limit of the compiler and not an error of the program
//! (LUS9005). A head that stops the evaluation is named: a runtime variable,
//! an `extern` with no equation, a definition that may not end, a function
//! that needs a cell.

use std::collections::BTreeMap;

use crate::class::{Class4, Locals, class_of};
use crate::error::CoreError;
use crate::eval::{self, Cx, force, open_telescope, reduce_builtin};
use crate::ids::{CtorId, FixId, GlobalId, Lvl, MetaId, TermId};
use crate::nat;
use crate::quote::{QuoteMode, quote};
use crate::signature::GlobalKind;
use crate::term::{Binder, FixKind, PiClass, Term, Unfold, Written};
use crate::value::{Args, Closure, Env, Head, Lazy, UnfoldHead, Value};

/// How many steps a `const` may take before it is cut short (`lang.md`
/// 2.15).
pub const STEP_LIMIT: u64 = 10_000_000;

/// How deep the strict evaluator nests on the machine stack: a call that is
/// not in tail position, an argument, a scrutinee. A tail call does not
/// count, so a loop of any length stays at one level.
pub const NESTING_LIMIT: u32 = 2_000;

/// The head a `const` stopped at (`lang.md` 2.15, LUS2029).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stuck {
    /// A variable of the scope the `const` stands in, by its level.
    Var(Lvl),
    /// An `extern` function with no equation.
    Extern(GlobalId),
    /// A definition that may not end (`lang.md` 2.8).
    MayNotEnd(GlobalId),
    /// An `unbounded` loop.
    Unbounded(FixId),
    /// A function that takes a `mut` or a `Ptr`: it needs a cell, which no
    /// closed term has.
    Cell(GlobalId),
    /// An unknown the elaborator did not solve.
    Meta(MetaId),
}

/// Why a strict evaluation did not give a value form.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// It stopped at a head.
    Stuck(Stuck),
    /// It took more steps than the limit, or nested deeper than the machine
    /// stack allows.
    CutShort,
    /// The core found its own data wrong.
    Core(CoreError),
}

impl From<CoreError> for Stop {
    fn from(error: CoreError) -> Stop {
        match error {
            // A lazy part nested past the depth of the core is a limit of the
            // compiler too.
            CoreError::TooDeep => Stop::CutShort,
            other => Stop::Core(other),
        }
    }
}

/// The value form a strict evaluation gave, as a term, and how many steps it
/// took.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Normal {
    /// The value form, under the binders of the scope.
    pub term: TermId,
    /// How many steps the evaluation took.
    pub steps: u64,
}

/// Where a strict evaluation stands: the environment of its scope, the types
/// of the variables of that scope, and which globals may not end.
pub struct Scope<'a> {
    /// What the variables of the scope stand for: a variable, or the value of
    /// a transparent binding.
    pub env: &'a Env,
    /// The type of each variable of the scope, by its level.
    pub types: &'a [Value],
    /// Whether a global may not end (`lang.md` 2.8).
    pub may_not_end: &'a dyn Fn(GlobalId) -> bool,
    /// How many steps it may take.
    pub limit: u64,
}

/// Runs `term` strictly in the scope to a value form, and gives it with the
/// number of steps it took (`lang.md` 2.15).
pub fn evaluate(cx: &Cx, scope: &Scope<'_>, term: TermId) -> Result<(Value, u64), Stop> {
    let mut run = Run::new(cx, scope);
    let value = run.eval(scope.env, term)?;
    let value = run.whnf(value)?;
    run.value_form(&value)?;
    Ok((value, run.steps))
}

/// Writes a value form back as a term under the binders of a scope of that
/// many variables.
pub fn write_back(cx: &mut Cx, depth: Lvl, value: &Value) -> Result<TermId, Stop> {
    Ok(quote(cx, depth, value, QuoteMode::Folded)?)
}

/// Runs `term` strictly in the scope and writes its value form back as a
/// term under the binders of the scope (`lang.md` 2.15).
pub fn normalize(cx: &mut Cx, scope: &Scope<'_>, term: TermId) -> Result<Normal, Stop> {
    let (value, steps) = evaluate(cx, scope, term)?;
    let term = write_back(cx, Lvl(scope.env.len()), &value)?;
    Ok(Normal { term, steps })
}

/// What a node in tail position leaves: a value, or a call still to make.
enum Next {
    /// The value.
    Done(Value),
    /// A call in tail position, which the caller makes by iteration.
    Call(Value, Args),
}

/// One strict evaluation.
struct Run<'c, 's> {
    cx: &'c Cx,
    scope: &'s Scope<'s>,
    steps: u64,
    nesting: u32,
    /// The value of each constant already run: a top-level name that is not a
    /// function is its value (`lang.md` 2.2), computed once.
    constants: BTreeMap<GlobalId, Value>,
}

impl<'c, 's> Run<'c, 's> {
    fn new(cx: &'c Cx, scope: &'s Scope<'s>) -> Self {
        Run {
            cx,
            scope,
            steps: 0,
            nesting: 0,
            constants: BTreeMap::new(),
        }
    }

    /// Counts one step, and cuts the evaluation short past the limit.
    fn step(&mut self) -> Result<(), Stop> {
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.scope.limit {
            return Err(Stop::CutShort);
        }
        Ok(())
    }

    /// The value of a term, with every call in tail position taken by
    /// iteration.
    fn eval(&mut self, env: &Env, term: TermId) -> Result<Value, Stop> {
        if self.nesting >= NESTING_LIMIT {
            return Err(Stop::CutShort);
        }
        self.nesting = self.nesting.saturating_add(1);
        let answer = self.eval_nested(env, term);
        self.nesting = self.nesting.saturating_sub(1);
        answer
    }

    fn eval_nested(&mut self, env: &Env, term: TermId) -> Result<Value, Stop> {
        let mut next = self.eval_tail(env.clone(), term)?;
        loop {
            match next {
                Next::Done(value) => return Ok(value),
                Next::Call(fun, args) => next = self.apply_tail(fun, args)?,
            }
        }
    }

    /// The value of a term in tail position. A `Let` body and a branch are in
    /// tail position too, so they are taken here by iteration.
    fn eval_tail(&mut self, env: Env, term: TermId) -> Result<Next, Stop> {
        let mut env = env;
        let mut term = term;
        loop {
            self.step()?;
            let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
            match node {
                Term::Var(ix) => {
                    let value = env.lookup(ix).cloned().ok_or(CoreError::BadId)?;
                    return Ok(Next::Done(value));
                }
                Term::Global(id) => return Ok(Next::Done(self.global(id)?)),
                Term::App(fun, args) => {
                    let head = self.eval(&env, fun)?;
                    let head = self.whnf(head)?;
                    let terms = self.cx.store().terms(args).to_vec();
                    let values = self.arguments(&env, &head, &terms)?;
                    return Ok(Next::Call(head, values));
                }
                Term::Let(id) => {
                    let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
                    let ty = eval::eval(self.cx, &env, data.ty)?;
                    let value = if self.erased(data.written, &ty)? {
                        eval::eval(self.cx, &env, data.value)?
                    } else {
                        let value = self.eval(&env, data.value)?;
                        self.whnf(value)?
                    };
                    env = env.push(value);
                    term = data.body;
                }
                Term::Tuple(ty, fields) => {
                    let ty_value = eval::eval(self.cx, &env, ty)?;
                    let terms = self.cx.store().terms(fields).to_vec();
                    let values = self.tuple_fields(&env, &ty_value, &terms)?;
                    return Ok(Next::Done(Value::Tuple(Lazy::ready(ty_value), values)));
                }
                Term::Proj(base, field, name) => {
                    let value = self.eval(&env, base)?;
                    let value = self.whnf(value)?;
                    let found = match value {
                        Value::Tuple(..) | Value::Ctor(..) | Value::Join(_) => {
                            eval::project(self.cx, value, field, name)?
                        }
                        other => return Err(Stop::Stuck(self.stuck_at(&other)?)),
                    };
                    return Ok(Next::Done(found));
                }
                Term::Match(id) => {
                    let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
                    let scrutinee = self.eval(&env, data.scrutinee)?;
                    let scrutinee = self.whnf(scrutinee)?;
                    let (body_env, body) = self.branch(&env, id, scrutinee)?;
                    env = body_env;
                    term = body;
                }
                Term::Fix(id) => {
                    let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                    let value = eval::eval(self.cx, &env, term)?;
                    // A loop of no state is called where it is written
                    // (`lang.md` 2.14); a function waits for its call.
                    let stateless = data.kind == FixKind::Loop
                        && self.cx.store().telescope_len(data.telescope) == 0;
                    if !stateless {
                        return Ok(Next::Done(value));
                    }
                    if data.unfold == Unfold::Opaque {
                        return Err(Stop::Stuck(Stuck::Unbounded(id)));
                    }
                    env = env.push(value);
                    term = data.body;
                }
                // What is left is a type, a literal, a function, a constructor
                // alone or a proof: the lazy evaluator's value is the value.
                Term::Ctor(_)
                | Term::TypeCon(_)
                | Term::Meta(_)
                | Term::Sort(..)
                | Term::Pi(..)
                | Term::Lam(..)
                | Term::TupleTy(..)
                | Term::Nat(_)
                | Term::U64(_)
                | Term::Str(_)
                | Term::Decided(_)
                | Term::Join(_)
                // A memory term evaluates as erased evaluation has it:
                // `lang.md` 2.10 gives it no closed value of its own. A
                // `const` is its value form.
                | Term::Array(..)
                | Term::Ref(..)
                | Term::Mut(..)
                | Term::Lend(..)
                | Term::Read(_)
                | Term::Write(..)
                | Term::Val(_)
                | Term::List(..)
                | Term::Repeat(..)
                | Term::Const(..) => return Ok(Next::Done(eval::eval(self.cx, &env, term)?)),
            }
        }
    }

    /// A top-level name: a function stands for itself and is called by
    /// [`Run::apply_tail`]; a constant is its value, run once.
    fn global(&mut self, id: GlobalId) -> Result<Value, Stop> {
        if let Some(value) = self.constants.get(&id) {
            return Ok(value.clone());
        }
        let decl = *self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let name = Value::Rigid(Head::Global(id), Vec::new());
        let ty = force(self.cx, eval::eval(self.cx, &Env::empty(), decl.ty)?)?;
        if matches!(ty, Value::Pi(..)) {
            return Ok(name);
        }
        let Some(body) = decl.body else {
            // A declared value: a symbol, or a ghost. Either is its name.
            return Ok(name);
        };
        if class_of(self.cx, Locals::closed(), &ty)? == Class4::Zero {
            // A ghost or a type is the checker's, and never runs.
            return Ok(eval::eval(self.cx, &Env::empty(), body)?);
        }
        if decl.unfold == Unfold::Opaque || (self.scope.may_not_end)(id) {
            return Err(Stop::Stuck(Stuck::MayNotEnd(id)));
        }
        let value = self.eval(&Env::empty(), body)?;
        let value = self.whnf(value)?;
        self.constants.insert(id, value.clone());
        Ok(value)
    }

    /// The arguments of a call, each evaluated as its binder asks: strictly
    /// when it runs, lazily when it is erased.
    fn arguments(&mut self, env: &Env, head: &Value, terms: &[TermId]) -> Result<Args, Stop> {
        let (mut binder_env, binders, lazy_first) = self.binders_of(head)?;
        let mut values = Vec::with_capacity(terms.len());
        for (at, &term) in terms.iter().enumerate() {
            let erased = if at < lazy_first {
                true
            } else {
                match binders.get(at - lazy_first) {
                    Some(binder) => {
                        let ty = eval::eval(self.cx, &binder_env, binder.ty)?;
                        self.erased(binder.written, &ty)?
                    }
                    None => false,
                }
            };
            let value = if erased {
                eval::eval(self.cx, env, term)?
            } else {
                let value = self.eval(env, term)?;
                self.whnf(value)?
            };
            // A constructor's fields stand under the parameters of its type,
            // so every argument goes into the environment of the binders.
            binder_env = binder_env.push(value.clone());
            values.push(value);
        }
        Ok(Args::from(values))
    }

    /// The binders a callee takes, the environment their types are read in,
    /// and how many arguments before them are erased whatever they are: the
    /// parameters of a constructor's type. A callee whose binders cannot be
    /// read takes every argument strictly.
    fn binders_of(&self, head: &Value) -> Result<(Env, Vec<Binder>, usize), Stop> {
        let store = self.cx.store();
        let telescope = |id| -> Result<Vec<Binder>, Stop> {
            Ok(store.telescope(id).ok_or(CoreError::BadId)?.to_vec())
        };
        match head {
            Value::Lam(closure) => Ok((closure.env.clone(), telescope(closure.telescope)?, 0)),
            Value::Unfold(UnfoldHead::Fix(id, made_in), spine, _) if spine.is_empty() => {
                let data = store.fix_data(*id).ok_or(CoreError::BadId)?;
                Ok((made_in.clone(), telescope(data.telescope)?, 0))
            }
            Value::Rigid(Head::Global(id), spine) if spine.is_empty() => {
                let decl = self.cx.signature().global(*id).ok_or(CoreError::BadId)?;
                let ty = force(self.cx, eval::eval(self.cx, &Env::empty(), decl.ty)?)?;
                match ty {
                    Value::Pi(closure, _) => {
                        Ok((closure.env.clone(), telescope(closure.telescope)?, 0))
                    }
                    _ => Ok((Env::empty(), Vec::new(), 0)),
                }
            }
            Value::Ctor(id, held) if held.is_empty() => {
                let decl = self.cx.signature().ctor(*id).ok_or(CoreError::BadId)?;
                let owner = self
                    .cx
                    .signature()
                    .type_con(decl.type_con)
                    .ok_or(CoreError::BadId)?;
                let params = store.telescope_len(owner.params) as usize;
                // The fields stand under the parameters, which are types and
                // are read lazily; the binder environment is filled as the
                // arguments come, so it starts from the parameters' values.
                Ok((Env::empty(), telescope(decl.fields)?, params))
            }
            // A type former's arguments are types.
            Value::TypeCon(..) => Ok((Env::empty(), Vec::new(), usize::MAX)),
            _ => Ok((Env::empty(), Vec::new(), 0)),
        }
    }

    /// The fields of a tuple, each evaluated as the tuple type asks.
    fn tuple_fields(&mut self, env: &Env, ty: &Value, terms: &[TermId]) -> Result<Args, Stop> {
        let binders = match force(self.cx, ty.clone())? {
            Value::TupleTy(closure, _) => Some((
                closure.env.clone(),
                self.cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec(),
            )),
            _ => None,
        };
        let mut values = Vec::with_capacity(terms.len());
        let mut binder_env = binders
            .as_ref()
            .map(|(env, _)| env.clone())
            .unwrap_or_default();
        for (at, &term) in terms.iter().enumerate() {
            let binder = binders.as_ref().and_then(|(_, list)| list.get(at).copied());
            let erased = match binder {
                Some(binder) => {
                    let ty = eval::eval(self.cx, &binder_env, binder.ty)?;
                    self.erased(binder.written, &ty)?
                }
                None => false,
            };
            let value = if erased {
                eval::eval(self.cx, env, term)?
            } else {
                let value = self.eval(env, term)?;
                self.whnf(value)?
            };
            binder_env = binder_env.push(value.clone());
            values.push(value);
        }
        Ok(Args::from(values))
    }

    /// True when a binder with this mark and this type is erased: written
    /// `0`, or of a type of class `0` (`lang.md` 1.1). A class that is not
    /// known runs.
    fn erased(&self, written: Written, ty: &Value) -> Result<bool, Stop> {
        if written == Written::Ghost {
            return Ok(true);
        }
        let class = class_of(self.cx, Locals::Types(self.scope.types), ty)?;
        Ok(class == Class4::Zero)
    }

    /// A call in tail position.
    fn apply_tail(&mut self, fun: Value, args: Args) -> Result<Next, Stop> {
        self.step()?;
        match fun {
            Value::Lam(closure) => self.enter(&closure, args),
            Value::Unfold(UnfoldHead::Fix(id, made_in), spine, work) if spine.is_empty() => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                if self.cx.store().telescope_len(data.telescope) as usize != args.len() {
                    return Err(Stop::Core(CoreError::Arity));
                }
                let itself = Value::Unfold(UnfoldHead::Fix(id, made_in.clone()), spine, work);
                let env = made_in.extend(args.iter().cloned()).push(itself);
                self.eval_tail(env, data.body)
            }
            Value::Rigid(Head::Global(id), spine) if spine.is_empty() => self.call_global(id, args),
            Value::Rigid(Head::Fix(id, _), _) => Err(Stop::Stuck(Stuck::Unbounded(id))),
            Value::Ctor(..) | Value::TypeCon(..) | Value::Rigid(Head::Decided(_), _) => {
                Ok(Next::Done(eval::apply(self.cx, fun, args)?))
            }
            other => {
                let other = self.whnf(other)?;
                match other {
                    Value::Lam(_) | Value::Unfold(UnfoldHead::Fix(..), _, _) => {
                        self.apply_tail(other, args)
                    }
                    Value::Rigid(Head::Global(_), ref spine) if spine.is_empty() => {
                        self.apply_tail(other, args)
                    }
                    stuck => Err(Stop::Stuck(self.stuck_at(&stuck)?)),
                }
            }
        }
    }

    /// The body of a lambda under its arguments.
    fn enter(&mut self, closure: &Closure, args: Args) -> Result<Next, Stop> {
        if self.cx.store().telescope_len(closure.telescope) as usize != args.len() {
            return Err(Stop::Core(CoreError::Arity));
        }
        let env = closure.env.extend(args.iter().cloned());
        self.eval_tail(env, closure.body)
    }

    /// A call of a top-level function: a rule of `lang.md` 2.11 or 2.15 when
    /// one fires, the body when there is one that may be run, and stuck
    /// otherwise.
    fn call_global(&mut self, id: GlobalId, args: Args) -> Result<Next, Stop> {
        if let Some(value) = reduce_builtin(self.cx, id, &args, 0)? {
            return Ok(Next::Done(value));
        }
        let decl = *self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let ty = force(self.cx, eval::eval(self.cx, &Env::empty(), decl.ty)?)?;
        let Value::Pi(closure, class) = &ty else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let erased = class_of(self.cx, Locals::closed(), &ty)? == Class4::Zero;
        if erased {
            // A `0 function` or a function to a type never runs: its call is
            // the checker's, and it stays as it was written.
            return Ok(Next::Done(eval::apply(
                self.cx,
                Value::Rigid(Head::Global(id), Vec::new()),
                args,
            )?));
        }
        if *class == PiClass::Runs || self.takes_a_cell(closure, &args)? {
            return Err(Stop::Stuck(Stuck::Cell(id)));
        }
        if decl.unfold == Unfold::Opaque || (self.scope.may_not_end)(id) {
            return Err(Stop::Stuck(Stuck::MayNotEnd(id)));
        }
        match (decl.kind, decl.body) {
            (GlobalKind::Def, Some(body)) => {
                let fun = self.eval(&Env::empty(), body)?;
                let fun = self.whnf(fun)?;
                self.apply_tail(fun, args)
            }
            _ => {
                // An argument that is a variable of the scope is what stopped
                // a machine operation, and it is the better name for it.
                for arg in args.iter() {
                    match arg {
                        Value::Rigid(Head::Var(level), _) => {
                            return Err(Stop::Stuck(Stuck::Var(*level)));
                        }
                        // A declared value is a symbol whose value only the
                        // linker knows.
                        Value::Rigid(Head::Global(value), spine)
                            if spine.is_empty() && self.declared_value(*value)? =>
                        {
                            return Err(Stop::Stuck(Stuck::Extern(*value)));
                        }
                        _ => {}
                    }
                }
                Err(Stop::Stuck(Stuck::Extern(id)))
            }
        }
    }

    /// True for a declared value that is not a function or a type.
    fn declared_value(&self, id: GlobalId) -> Result<bool, Stop> {
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        if decl.body.is_some() {
            return Ok(false);
        }
        let ty = force(self.cx, eval::eval(self.cx, &Env::empty(), decl.ty)?)?;
        Ok(!matches!(ty, Value::Pi(..) | Value::Sort(..)))
    }

    /// True when a binder of the function is a `Ptr`: a pointer is a cell,
    /// which no closed term holds (`lang.md` 2.15).
    fn takes_a_cell(&self, closure: &Closure, args: &Args) -> Result<bool, Stop> {
        let Some(ptr) = self.cx.signature().builtins().ptr else {
            return Ok(false);
        };
        if self.cx.store().telescope_len(closure.telescope) as usize != args.len() {
            return Ok(false);
        }
        for binder in open_telescope(self.cx, closure, args, 0)? {
            if let Value::Rigid(Head::Global(id), _) = force(self.cx, binder.ty)?
                && id == ptr
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The branch a `match` takes on a value, and the environment its body
    /// stands in.
    fn branch(
        &mut self,
        env: &Env,
        id: crate::ids::MatchId,
        scrutinee: Value,
    ) -> Result<(Env, TermId), Stop> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let builtins = *self.cx.signature().builtins();
        let (ctor, fields): (Option<CtorId>, Vec<Value>) = match scrutinee {
            Value::Ctor(ctor, args) => {
                let (params, _) = self.ctor_arity(ctor)?;
                (Some(ctor), args.iter().skip(params).cloned().collect())
            }
            Value::Nat(value) => match nat::pred(&value) {
                None => (builtins.zero, Vec::new()),
                Some(before) => (builtins.succ, vec![Value::Nat(before)]),
            },
            Value::Tuple(_, fields) => (None, fields.to_vec()),
            other => {
                // A proof of a type of one constructor with no field, `Eq`,
                // is taken apart with nothing to read: its branch is the
                // only one (`lang.md` 2.6).
                if let Some((ctor, 0)) = self.only_ctor(data.type_con)? {
                    (Some(ctor), Vec::new())
                } else {
                    return Err(Stop::Stuck(self.stuck_at(&other)?));
                }
            }
        };
        let branches = self.cx.store().branches(data.branches).to_vec();
        match branches.iter().find(|branch| branch.ctor == ctor) {
            Some(branch) => {
                // What a branch knows past its fields is erased and never
                // read by what runs, but an erased part of the value form is
                // written back as a term: each hypothesis is given its
                // proof, `.Refl`, as the lazy evaluator gives it (`lang.md`
                // 2.6).
                let body_env = env.extend(fields);
                let body_env = eval::branch_proofs(self.cx, &body_env, branch.hypotheses, 0)?;
                Ok((body_env, branch.body))
            }
            None => match data.default {
                Some(body) => Ok((env.clone(), body)),
                None => Err(Stop::Core(CoreError::Malformed)),
            },
        }
    }

    /// The one constructor of a type and how many fields it takes, when the
    /// type has exactly one.
    fn only_ctor(
        &self,
        type_con: Option<crate::ids::TypeConId>,
    ) -> Result<Option<(CtorId, u32)>, Stop> {
        let Some(id) = type_con else {
            return Ok(None);
        };
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let [only] = decl.ctors.as_slice() else {
            return Ok(None);
        };
        let ctor = self.cx.signature().ctor(*only).ok_or(CoreError::BadId)?;
        Ok(Some((*only, self.cx.store().telescope_len(ctor.fields))))
    }

    /// How many parameters the type of a constructor takes, and how many
    /// fields the constructor takes.
    fn ctor_arity(&self, id: CtorId) -> Result<(usize, usize), Stop> {
        let decl = self.cx.signature().ctor(id).ok_or(CoreError::BadId)?;
        let owner = self
            .cx
            .signature()
            .type_con(decl.type_con)
            .ok_or(CoreError::BadId)?;
        Ok((
            self.cx.store().telescope_len(owner.params) as usize,
            self.cx.store().telescope_len(decl.fields) as usize,
        ))
    }

    /// A value in the form the strict evaluator works on: a glued call a
    /// lazy part left is run strictly now, a solved unknown is its solution,
    /// and a variable a `match` gave a definition is that definition.
    fn whnf(&mut self, value: Value) -> Result<Value, Stop> {
        let mut current = value;
        loop {
            self.step()?;
            match current {
                Value::Unfold(UnfoldHead::Global(id), spine, _) => {
                    let mut value = self.global(id)?;
                    for elim in spine {
                        value = self.eliminate(value, elim)?;
                    }
                    current = value;
                    if !matches!(current, Value::Unfold(UnfoldHead::Global(_), _, _)) {
                        return Ok(current);
                    }
                }
                Value::Unfold(UnfoldHead::Fix(id, made_in), spine, work) => {
                    if spine.is_empty() {
                        return Ok(Value::Unfold(UnfoldHead::Fix(id, made_in), spine, work));
                    }
                    let mut value = Value::Unfold(UnfoldHead::Fix(id, made_in), Vec::new(), work);
                    for elim in spine {
                        value = self.eliminate(value, elim)?;
                    }
                    return Ok(value);
                }
                Value::Flex(meta, spine) => match self.cx.metas().lookup(meta).cloned() {
                    Some(solution) => {
                        current = eval::apply_spine(self.cx, solution, spine, 0)?;
                    }
                    None => return Ok(Value::Flex(meta, spine)),
                },
                Value::Rigid(Head::Var(level), spine) => match self.cx.def(level).cloned() {
                    Some(value) => current = eval::apply_spine(self.cx, value, spine, 0)?,
                    None => return Ok(Value::Rigid(Head::Var(level), spine)),
                },
                Value::Rigid(Head::Global(id), spine) if !spine.is_empty() => {
                    // A call the lazy evaluator left stuck: the rule of a
                    // machine extern fires once its arguments are literals.
                    let mut value = Value::Rigid(Head::Global(id), Vec::new());
                    for elim in spine {
                        value = self.eliminate(value, elim)?;
                    }
                    return Ok(value);
                }
                other => return Ok(other),
            }
        }
    }

    /// One elimination of a spine, run strictly.
    fn eliminate(&mut self, value: Value, elim: crate::value::Elim) -> Result<Value, Stop> {
        use crate::value::Elim;
        match elim {
            Elim::App(args) => {
                let mut forced = Vec::with_capacity(args.len());
                for arg in args.iter() {
                    forced.push(arg.clone());
                }
                let mut next = self.apply_tail(value, Args::from(forced))?;
                loop {
                    match next {
                        Next::Done(value) => return self.whnf_once(value),
                        Next::Call(fun, args) => next = self.apply_tail(fun, args)?,
                    }
                }
            }
            Elim::Proj(field, name) => {
                let value = self.whnf(value)?;
                match value {
                    Value::Tuple(..) | Value::Ctor(..) | Value::Join(_) => {
                        Ok(eval::project(self.cx, value, field, name)?)
                    }
                    other => Err(Stop::Stuck(self.stuck_at(&other)?)),
                }
            }
            Elim::Match(id, env) => {
                let value = self.whnf(value)?;
                let (env, body) = self.branch(&env, id, value)?;
                let value = self.eval(&env, body)?;
                self.whnf(value)
            }
        }
    }

    /// [`Run::whnf`] for a value a call gave, which holds no glued call at
    /// its head unless a lazy part left one.
    fn whnf_once(&mut self, value: Value) -> Result<Value, Stop> {
        match value {
            Value::Unfold(..) | Value::Flex(..) => self.whnf(value),
            other => Ok(other),
        }
    }

    /// The head a stuck value stopped at.
    fn stuck_at(&self, value: &Value) -> Result<Stuck, Stop> {
        match value {
            Value::Rigid(Head::Var(level), _) => Ok(Stuck::Var(*level)),
            Value::Rigid(Head::Global(id), _) => {
                let decl = self.cx.signature().global(*id).ok_or(CoreError::BadId)?;
                if decl.body.is_some() {
                    Ok(Stuck::MayNotEnd(*id))
                } else {
                    Ok(Stuck::Extern(*id))
                }
            }
            Value::Rigid(Head::Fix(id, _), _) => Ok(Stuck::Unbounded(*id)),
            Value::Flex(meta, _) => Ok(Stuck::Meta(*meta)),
            _ => Err(Stop::Core(CoreError::Malformed)),
        }
    }

    /// Checks that a value is a value form (`lang.md` 2.15): what runs in it
    /// is a literal, a constructor or tuple of value forms, a function, a
    /// type or a declared value. What is erased in it may be anything.
    fn value_form(&mut self, value: &Value) -> Result<(), Stop> {
        self.step()?;
        match value {
            Value::U64(_)
            | Value::Nat(_)
            | Value::Str(_)
            | Value::Sort(..)
            | Value::Pi(..)
            | Value::TupleTy(..)
            | Value::TypeCon(..)
            | Value::Lam(_)
            | Value::Join(_) => Ok(()),
            Value::Unfold(UnfoldHead::Fix(..), spine, _) if spine.is_empty() => Ok(()),
            Value::Unfold(UnfoldHead::Global(_), spine, _) if spine.is_empty() => Ok(()),
            Value::Rigid(Head::Global(_) | Head::Decided(_), spine) if spine.is_empty() => Ok(()),
            Value::Ctor(id, args) => {
                let (params, fields) = self.ctor_arity(*id)?;
                if args.len() != params.saturating_add(fields) {
                    // A constructor given only its parameters is a function.
                    return Ok(());
                }
                let decl = *self.cx.signature().ctor(*id).ok_or(CoreError::BadId)?;
                let binders = self
                    .cx
                    .store()
                    .telescope(decl.fields)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let mut env = Env::empty().extend(args.iter().take(params).cloned());
                for (binder, field) in binders.iter().zip(args.iter().skip(params)) {
                    let ty = eval::eval(self.cx, &env, binder.ty)?;
                    if !self.erased(binder.written, &ty)? {
                        self.value_form(field)?;
                    }
                    env = env.push(field.clone());
                }
                Ok(())
            }
            Value::Tuple(ty, fields) => {
                let ty = ty.get(self.cx, 0)?;
                let Value::TupleTy(closure, _) = force(self.cx, ty)? else {
                    return Err(Stop::Core(CoreError::Malformed));
                };
                if self.cx.store().telescope_len(closure.telescope) as usize != fields.len() {
                    return Err(Stop::Core(CoreError::Malformed));
                }
                let opened = open_telescope(self.cx, &closure, fields, 0)?;
                for (binder, field) in opened.iter().zip(fields.iter()) {
                    if !self.erased(binder.written, &binder.ty)? {
                        self.value_form(field)?;
                    }
                }
                Ok(())
            }
            other => {
                let forced = self.whnf(other.clone())?;
                if matches!(
                    forced,
                    Value::Rigid(..) | Value::Flex(..) | Value::Unfold(..)
                ) {
                    return Err(Stop::Stuck(self.stuck_at(&forced)?));
                }
                self.value_form(&forced)
            }
        }
    }
}
