//! The strict evaluator of closed terms, which `const` runs (`lang.md` 2.15).
//!
//! `eval` and `whnf` are lazy: an argument is kept as it was given, and a
//! loop of many turns builds a chain of calls that each turn forces again.
//! Here every argument is a value before the call, and the evaluator is a
//! machine with its own stack of what is left to do: a call in tail position
//! replaces the term it runs, so a loop turns in place, and a call that is
//! not in tail position grows that stack, never the stack of the kernel.
//! A `Fix` is unrolled by iteration, not recursion.
//!
//! What cannot reduce is kept as a stuck value, as `eval` keeps it: a proof
//! or a type that mentions a variable, or a call of an extern with no
//! equation. It stops the evaluation only where its value is needed, when a
//! `match` takes it apart, or when it stands in a field of the result that
//! runs. That place names the head that stopped it: a variable, an extern
//! with no equation, or a definition that may not end.
//!
//! The kernel adds no term to the store, so the result is not quoted to a
//! term: it is a value whose runtime part is a value form all the way down,
//! and `conv` compares it with the value form the elaborator wrote.

use std::collections::BTreeMap;

use lus_core::ids::{FixId, GlobalId, Lvl, MatchId, Origin, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Range, Term, Unfold, Written};
use num_bigint::BigUint;

use crate::class::{self, Class4};
use crate::eval::{self, apart};
use crate::typing::Context;
use crate::value::{Closure, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// How many steps one strict evaluation may take (`lang.md` 2.15). A `const`
/// cut short there is refused with `Why::Limit`: a limit of the compiler, not
/// of the language.
pub const MAX_STRICT_STEPS: u64 = 10_000_000;

/// The head that stopped a strict evaluation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stuck {
    /// A variable with no value: a runtime variable of the context.
    Variable(Lvl),
    /// An extern with no equation, or a machine extern on what is not a
    /// literal, or a definition with no body.
    Extern(GlobalId),
    /// A definition that may not end, which never reduces (`lang.md` 2.8).
    MayNotEnd(GlobalId),
    /// An `unbounded` loop, which never reduces (`lang.md` 2.8).
    Unbounded(FixId),
    /// Something that is no value form and has no head of those kinds: a
    /// decided hole or a permission where a value that runs is asked for.
    Other,
}

/// What a strict evaluation ends with.
#[derive(Clone, Debug)]
pub enum Outcome {
    /// A value whose runtime part is a value form.
    Value(Value),
    /// The head that stopped it.
    Stuck(Stuck),
}

/// Evaluates `term`, of type `ty`, strictly in `cx`, within the limit of
/// `lang.md` 2.15. The variables of `cx` that have a value are read at it;
/// the others are stuck.
pub fn normalize(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    ty: &Value,
) -> Result<Outcome, Refusal> {
    normalize_within(kernel, cx, term, ty, MAX_STRICT_STEPS)
}

/// The same, within `limit` steps. A step is one move of the machine: a term
/// taken up, a value handed back, or a part of the result read back.
pub fn normalize_within(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    ty: &Value,
    limit: u64,
) -> Result<Outcome, Refusal> {
    let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
    let mut machine = Machine {
        kernel,
        frames: Vec::new(),
        globals: BTreeMap::new(),
        steps: 0,
        limit,
        at,
    };
    let value = match machine.run(term, cx.env().clone())? {
        Ok(value) => value,
        Err(stuck) => return Ok(Outcome::Stuck(stuck)),
    };
    match machine.read_back(cx, &value, ty)? {
        None => Ok(Outcome::Value(value)),
        Some(stuck) => Ok(Outcome::Stuck(stuck)),
    }
}

/// True when `term`, evaluated strictly, is a value that converts with the
/// value form `form`: what a `const` computes is what the elaborator wrote
/// in its place.
pub fn agrees(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    form: TermId,
    ty: &Value,
) -> Result<bool, Refusal> {
    let Outcome::Value(value) = normalize(kernel, cx, term, ty)? else {
        return Ok(false);
    };
    let written = eval::eval(kernel, cx.env(), form)?;
    crate::conv::conv(kernel, cx.depth(), &value, &written)
}

/// What the machine does next.
enum Control {
    /// Evaluate this term in this environment.
    Eval(TermId, Env),
    /// Hand this value to the frame on top of the stack.
    Return(Value),
}

/// What is left to do with a value when it comes back.
enum Frame {
    /// The value is the head of a call; its arguments come next.
    Fun {
        args: Range<TermId>,
        env: Env,
        at: Origin,
    },
    /// The value is the next argument of a call.
    Arg {
        fun: Value,
        done: Vec<Value>,
        args: Range<TermId>,
        env: Env,
        at: Origin,
    },
    /// The value is a function, to be called with these arguments.
    Apply { args: Vec<Value>, at: Origin },
    /// The value is bound, and the body runs under it.
    Let { body: TermId, env: Env },
    /// The value is the next field of a tuple.
    Field {
        done: Vec<Value>,
        fields: Range<TermId>,
        env: Env,
    },
    /// The value is projected.
    Proj { field: u32, at: Origin },
    /// The value is taken apart.
    Match { id: MatchId, env: Env, at: Origin },
    /// The value is the body of this global, kept for its next mention.
    Global(GlobalId),
}

/// One move: go on, or stop at a head.
enum Next {
    Go(Control),
    Stuck(Stuck),
}

struct Machine<'k, 'a> {
    kernel: &'k mut Kernel<'a>,
    frames: Vec<Frame>,
    /// The value of each global of no call that the run unfolded, so that a
    /// table is computed once.
    globals: BTreeMap<GlobalId, Value>,
    steps: u64,
    limit: u64,
    /// Where a refusal of the whole evaluation stands.
    at: Origin,
}

impl<'k, 'a> Machine<'k, 'a> {
    fn tick(&mut self) -> Result<(), Refusal> {
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.limit {
            return Err(self.kernel.refuse(self.at, Why::Limit));
        }
        Ok(())
    }

    fn place(&self, term: TermId) -> Origin {
        self.kernel.store.origin(term).unwrap_or(Origin::CHECKER)
    }

    fn malformed(&self, at: Origin) -> Refusal {
        self.kernel.refuse(at, Why::Malformed)
    }

    /// Runs the machine on `term` until the stack is empty.
    fn run(&mut self, term: TermId, env: Env) -> Result<Result<Value, Stuck>, Refusal> {
        let mut control = Control::Eval(term, env);
        loop {
            self.tick()?;
            let next = match control {
                Control::Eval(term, env) => self.eval(term, env)?,
                Control::Return(value) => match self.frames.pop() {
                    None => return Ok(Ok(value)),
                    Some(frame) => self.resume(frame, value)?,
                },
            };
            control = match next {
                Next::Go(control) => control,
                Next::Stuck(stuck) => return Ok(Err(stuck)),
            };
        }
    }

    /// Takes up a term.
    fn eval(&mut self, term: TermId, env: Env) -> Result<Next, Refusal> {
        let store = self.kernel.store;
        let at = self.place(term);
        let Some(node) = store.term(term) else {
            return Err(self.malformed(at));
        };
        let control = match node {
            Term::Var(ix) => match env.get(ix) {
                Some(value) => Control::Return(value.clone()),
                None => return Err(self.malformed(at)),
            },
            Term::Meta(_) => return Err(self.kernel.refuse(at, Why::Meta)),
            Term::App(fun, args) => {
                self.frames.push(Frame::Fun {
                    args,
                    env: env.clone(),
                    at,
                });
                Control::Eval(fun, env)
            }
            Term::Let(id) => {
                let Some(data) = store.let_data(id) else {
                    return Err(self.malformed(at));
                };
                self.frames.push(Frame::Let {
                    body: data.body,
                    env: env.clone(),
                });
                Control::Eval(data.value, env)
            }
            Term::Tuple(_, fields) => match store.terms(fields).first() {
                None => Control::Return(Value::new(ValueKind::Tuple(Vec::new()))),
                Some(&first) => {
                    self.frames.push(Frame::Field {
                        done: Vec::new(),
                        fields,
                        env: env.clone(),
                    });
                    Control::Eval(first, env)
                }
            },
            Term::Proj(base, field, _) => {
                self.frames.push(Frame::Proj { field, at });
                Control::Eval(base, env)
            }
            Term::Match(id) => {
                let Some(data) = store.match_data(id) else {
                    return Err(self.malformed(at));
                };
                self.frames.push(Frame::Match {
                    id,
                    env: env.clone(),
                    at,
                });
                Control::Eval(data.scrutinee, env)
            }
            Term::Global(id) => self.global(id)?,
            Term::Fix(id) => {
                let itself = Value::new(ValueKind::Fix(id, env.clone(), Vec::new()));
                // A loop with no state is its result where it is written
                // (`lang.md` 2.14): it runs now.
                match store.fix_data(id) {
                    Some(data)
                        if data.unfold == Unfold::Transparent
                            && eval::is_stateless_loop(self.kernel, id) =>
                    {
                        Control::Eval(data.body, env.push(itself))
                    }
                    Some(_) => Control::Return(itself),
                    None => return Err(self.malformed(at)),
                }
            }
            // The rest computes nothing: a type, a function, a literal, a
            // constructor with no argument yet, a hole, a permission.
            _ => Control::Return(apart(self.kernel, |kernel| eval::eval(kernel, &env, term))?),
        };
        Ok(Next::Go(control))
    }

    /// A global mentioned: the value of its body when it reduces, from the
    /// ones kept when it was unfolded before, and otherwise the global itself.
    /// A builtin a rule computes stays itself until it is called.
    fn global(&mut self, id: GlobalId) -> Result<Control, Refusal> {
        let kernel = &*self.kernel;
        if eval::is_literal_builtin(kernel, id) || eval::machine(kernel, id).is_some() {
            return Ok(Control::Return(bare(id)));
        }
        if let Some(value) = self.globals.get(&id) {
            return Ok(Control::Return(value.clone()));
        }
        match self.body(id) {
            Some(body) => {
                self.frames.push(Frame::Global(id));
                Ok(Control::Eval(body, Env::new()))
            }
            None => Ok(Control::Return(bare(id))),
        }
    }

    /// The body of a global that reduces: a transparent definition with a
    /// body that may end (`lang.md` 2.8, 2.15).
    fn body(&self, id: GlobalId) -> Option<TermId> {
        let decl = self.kernel.signature.global(id)?;
        let reduces = decl.kind == GlobalKind::Def
            && decl.unfold == Unfold::Transparent
            && !self.table_says_may_not_end(id);
        if reduces { decl.body } else { None }
    }

    fn table_says_may_not_end(&self, id: GlobalId) -> bool {
        self.kernel.info.may_not_end.get(id.index() as usize) == Some(&true)
    }

    /// Hands a value to a frame.
    fn resume(&mut self, frame: Frame, value: Value) -> Result<Next, Refusal> {
        let store = self.kernel.store;
        let control = match frame {
            Frame::Fun { args, env, at } => match store.terms(args).first() {
                None => return self.apply(value, Vec::new(), at),
                Some(&first) => {
                    self.frames.push(Frame::Arg {
                        fun: value,
                        done: Vec::new(),
                        args,
                        env: env.clone(),
                        at,
                    });
                    Control::Eval(first, env)
                }
            },
            Frame::Arg {
                fun,
                mut done,
                args,
                env,
                at,
            } => {
                done.push(value);
                match store.terms(args).get(done.len()) {
                    None => return self.apply(fun, done, at),
                    Some(&next) => {
                        self.frames.push(Frame::Arg {
                            fun,
                            done,
                            args,
                            env: env.clone(),
                            at,
                        });
                        Control::Eval(next, env)
                    }
                }
            }
            Frame::Apply { args, at } => return self.apply(value, args, at),
            Frame::Let { body, env } => Control::Eval(body, env.push(value)),
            Frame::Field {
                mut done,
                fields,
                env,
            } => {
                done.push(value);
                match store.terms(fields).get(done.len()) {
                    None => Control::Return(Value::new(ValueKind::Tuple(done))),
                    Some(&next) => {
                        self.frames.push(Frame::Field {
                            done,
                            fields,
                            env: env.clone(),
                        });
                        Control::Eval(next, env)
                    }
                }
            }
            Frame::Proj { field, at } => {
                let value = self.forced(value)?;
                Control::Return(apart(self.kernel, |kernel| {
                    eval::project(kernel, &value, field, at)
                })?)
            }
            Frame::Match { id, env, at } => return self.take_apart(id, env, value, at),
            Frame::Global(id) => {
                self.globals.insert(id, value.clone());
                Control::Return(value)
            }
        };
        Ok(Next::Go(control))
    }

    /// A value whose head may still reduce, as a value made outside the
    /// machine can be, in weak head normal form. Anything else is returned as
    /// it is.
    fn forced(&mut self, value: Value) -> Result<Value, Refusal> {
        match value.kind() {
            ValueKind::Var(..)
            | ValueKind::Global(..)
            | ValueKind::Fix(..)
            | ValueKind::Decided(..) => apart(self.kernel, |kernel| eval::whnf(kernel, &value)),
            _ => Ok(value),
        }
    }

    /// `fun` called with `args`, every one a value already. A function
    /// substitutes and runs its body in the place of the call, so a call in
    /// tail position takes no room on the stack.
    fn apply(&mut self, fun: Value, args: Vec<Value>, at: Origin) -> Result<Next, Refusal> {
        let store = self.kernel.store;
        match fun.kind() {
            ValueKind::Lam(telescope, Closure::Term { env, term }) => {
                let count = eval::binders(self.kernel, telescope, at)?.len();
                if count != args.len() {
                    return Err(self.kernel.refuse(at, Why::Arity));
                }
                return Ok(Next::Go(Control::Eval(*term, env.extend(&args))));
            }
            ValueKind::Fix(id, env, spine) if spine.is_empty() => {
                let Some(data) = store.fix_data(*id) else {
                    return Err(self.malformed(at));
                };
                if data.unfold == Unfold::Transparent {
                    let stateless = eval::is_stateless_loop(self.kernel, *id);
                    let wanted = store.telescope_len(data.telescope) as usize;
                    if args.len() != wanted {
                        return Err(self.kernel.refuse(at, Why::Arity));
                    }
                    let inner = if stateless {
                        env.push(fun.clone())
                    } else {
                        env.extend(&args).push(fun.clone())
                    };
                    return Ok(Next::Go(Control::Eval(data.body, inner)));
                }
            }
            ValueKind::Global(id, spine) if spine.is_empty() => {
                let id = *id;
                let kernel = &*self.kernel;
                if let Some(which) = eval::machine(kernel, id) {
                    let computed = apart(self.kernel, |kernel| {
                        eval::equation(kernel, which, id, &args)
                    })?;
                    if let Some(value) = computed {
                        return Ok(Next::Go(Control::Return(value)));
                    }
                } else if eval::is_literal_builtin(kernel, id) {
                    let computed =
                        apart(self.kernel, |kernel| eval::literal_call(kernel, id, &args))?;
                    if let Some(value) = computed {
                        return Ok(Next::Go(Control::Return(value)));
                    }
                    // Not closed numbers: the builtin runs through its body,
                    // as `whnf` runs it.
                    if let Some(body) = self.body(id) {
                        self.frames.push(Frame::Apply { args, at });
                        return Ok(Next::Go(Control::Eval(body, Env::new())));
                    }
                }
            }
            _ => {}
        }
        // A constructor or a type former takes its arguments; a stuck head
        // keeps the call waiting on it.
        let value = apart(self.kernel, |kernel| eval::apply(kernel, &fun, args, at))?;
        Ok(Next::Go(Control::Return(value)))
    }

    /// The `match` `id`, under `env`, on `scrutinee`: the branch of its
    /// constructor with the fields bound, the `zero` or `succ` branch of a
    /// literal, the branch of a tuple, or the catch-all. A stuck scrutinee
    /// stops the evaluation at its head.
    fn take_apart(
        &mut self,
        id: MatchId,
        env: Env,
        scrutinee: Value,
        at: Origin,
    ) -> Result<Next, Refusal> {
        let scrutinee = self.forced(scrutinee)?;
        let store = self.kernel.store;
        let Some(data) = store.match_data(id) else {
            return Err(self.malformed(at));
        };
        let branches = store.branches(data.branches);
        let taken = match scrutinee.kind() {
            ValueKind::Ctor(ctor, args) => {
                let Some((params, _)) = eval::ctor_shape(self.kernel, *ctor) else {
                    return Err(self.malformed(at));
                };
                let fields = args.get(params..).unwrap_or(&[]);
                branches
                    .iter()
                    .find(|branch| branch.ctor == Some(*ctor))
                    .map(|branch| (branch.body, fields.to_vec()))
            }
            ValueKind::Nat(number) => {
                let builtins = self.kernel.signature.builtins();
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
            _ => return Ok(Next::Stuck(self.head(&scrutinee))),
        };
        let control = match (taken, data.default) {
            (Some((body, fields)), _) => Control::Eval(body, env.extend(&fields)),
            (None, Some(default)) => Control::Eval(default, env),
            (None, None) => return Err(self.kernel.refuse_at(data.scrutinee, Why::NoBranch)),
        };
        Ok(Next::Go(control))
    }

    /// The head that keeps a stuck value from reducing. A builtin or a
    /// machine extern waits on its arguments, so a stuck argument is the
    /// head that stopped it.
    fn head(&self, value: &Value) -> Stuck {
        let kernel = &*self.kernel;
        let mut at = value.clone();
        // A stuck argument is smaller than the call that holds it, so the
        // walk ends; the bound keeps a malformed value from looping.
        for _ in 0..eval::MAX_DEPTH {
            let next = match at.kind() {
                ValueKind::Var(lvl, _) => return Stuck::Variable(*lvl),
                ValueKind::Global(id, spine) => {
                    let Some(decl) = kernel.signature.global(*id) else {
                        return Stuck::Other;
                    };
                    if self.table_says_may_not_end(*id) || decl.unfold == Unfold::Opaque {
                        return Stuck::MayNotEnd(*id);
                    }
                    let computed = eval::machine(kernel, *id).is_some()
                        || eval::is_literal_builtin(kernel, *id);
                    let waiting = match spine.first() {
                        Some(crate::value::Elim::App(args)) if computed => {
                            args.iter().find(|arg| stuck_value(arg)).cloned()
                        }
                        _ => None,
                    };
                    match waiting {
                        Some(arg) => arg,
                        None if decl.kind == GlobalKind::Extern || decl.body.is_none() => {
                            return Stuck::Extern(*id);
                        }
                        None => return Stuck::Other,
                    }
                }
                ValueKind::Fix(id, ..) => {
                    let opaque = kernel
                        .store
                        .fix_data(*id)
                        .is_some_and(|data| data.unfold == Unfold::Opaque);
                    return if opaque {
                        Stuck::Unbounded(*id)
                    } else {
                        Stuck::Other
                    };
                }
                _ => return Stuck::Other,
            };
            at = next;
        }
        Stuck::Other
    }

    /// Reads the result back: every part of it that runs, by the class of its
    /// type, is a value form (`lang.md` 2.15). A part of class `0` is not
    /// looked at: a proof in it may stay stuck. The walk keeps its own list
    /// of what is left, so a long list costs no stack. It gives the head of
    /// the first part that is no value form, or `None`.
    fn read_back(
        &mut self,
        cx: &Context,
        value: &Value,
        ty: &Value,
    ) -> Result<Option<Stuck>, Refusal> {
        let store = self.kernel.store;
        let mut todo: Vec<(Value, Value)> = vec![(value.clone(), ty.clone())];
        while let Some((value, ty)) = todo.pop() {
            self.tick()?;
            let class = apart(self.kernel, |kernel| class::class_of(kernel, cx, &ty))?;
            if class == Class4::Zero {
                continue;
            }
            let value = self.forced(value)?;
            match value.kind() {
                ValueKind::U64(_)
                | ValueKind::Nat(_)
                | ValueKind::Str(_)
                | ValueKind::Sort(..)
                | ValueKind::Pi(..)
                | ValueKind::TupleTy(..)
                | ValueKind::TypeCon(..)
                | ValueKind::Lam(..) => {}
                // The name of a function, or an extern value with a size.
                ValueKind::Global(_, spine) if spine.is_empty() => {}
                // A local function, which captures no runtime variable.
                ValueKind::Fix(id, _, spine)
                    if spine.is_empty()
                        && !eval::is_stateless_loop(self.kernel, *id)
                        && store
                            .fix_data(*id)
                            .is_some_and(|data| data.unfold == Unfold::Transparent) => {}
                ValueKind::Ctor(ctor, args) => {
                    let parts = self.ctor_parts(*ctor, args)?;
                    todo.extend(parts);
                }
                ValueKind::Tuple(fields) => {
                    let ty = apart(self.kernel, |kernel| eval::whnf(kernel, &ty))?;
                    let ValueKind::TupleTy(telescope, _) = ty.kind() else {
                        return Ok(Some(Stuck::Other));
                    };
                    let list = eval::binders(self.kernel, telescope, self.at)?;
                    if list.len() != fields.len() {
                        return Err(self.malformed(self.at));
                    }
                    for (at, (binder, field)) in list.iter().zip(fields).enumerate() {
                        if binder.written == Written::Ghost {
                            continue;
                        }
                        let before = fields.get(..at).unwrap_or(&[]);
                        let field_ty = apart(self.kernel, |kernel| {
                            eval::binder_type(kernel, telescope, binder, before)
                        })?;
                        todo.push((field.clone(), field_ty));
                    }
                }
                _ => return Ok(Some(self.head(&value))),
            }
        }
        Ok(None)
    }

    /// The fields of a constructor applied to its parameters and fields, each
    /// with its type at them, but the ghosts. A constructor that waits for
    /// more is a function, and has no part to read.
    fn ctor_parts(
        &mut self,
        ctor: lus_core::ids::CtorId,
        args: &[Value],
    ) -> Result<Vec<(Value, Value)>, Refusal> {
        let store = self.kernel.store;
        let Some((params, count)) = eval::ctor_shape(self.kernel, ctor) else {
            return Err(self.malformed(self.at));
        };
        if args.len() != params + count {
            return Ok(Vec::new());
        }
        let Some(fields) = self
            .kernel
            .signature
            .ctor(ctor)
            .and_then(|decl| store.telescope(decl.fields))
        else {
            return Err(self.malformed(self.at));
        };
        let mut parts = Vec::with_capacity(count);
        for (at, binder) in fields.iter().enumerate() {
            if binder.written == Written::Ghost {
                continue;
            }
            let before = args.get(..params + at).unwrap_or(&[]);
            let env = Env::new().extend(before);
            let ty = apart(self.kernel, |kernel| eval::eval(kernel, &env, binder.ty))?;
            if let Some(field) = args.get(params + at) {
                parts.push((field.clone(), ty));
            }
        }
        Ok(parts)
    }
}

/// A global with nothing waiting on it.
fn bare(id: GlobalId) -> Value {
    Value::new(ValueKind::Global(id, Vec::new()))
}

/// True when a value is stuck: a head that waits, with what waits on it.
fn stuck_value(value: &Value) -> bool {
    matches!(
        value.kind(),
        ValueKind::Var(..) | ValueKind::Global(..) | ValueKind::Fix(..) | ValueKind::Decided(..)
    )
}
