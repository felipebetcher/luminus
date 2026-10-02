//! Whether a type has no size (`lang.md` 3.3): whether a value of it occupies
//! nothing at runtime.
//!
//! The five rules are read in the order 3.3 writes them, on the forced type. A
//! declared type has a size when it is in the backend's table, `u64` and
//! `Ptr`, and none otherwise; a tuple type has no size when every runtime field has none; a `type`
//! has no size when every runtime field of every constructor has none and no
//! two constructors have result types that unify; a function type has a size;
//! an array `[T; n]` has none when `T` has none; a lend `ref T` or `mut T` is
//! one word, and none when `T` has none, but a lend of `Str` is one word;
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
//! A hypothesis in scope also counts (`lang.md` 3.3). The caller gathers
//! them and gives the whole type of each as `known`. `NoSize(X)` covers a type
//! equal to `X`; `function (x: A, ..) -> NoSize(S)` covers every type its
//! parameters make from `S`, whatever the five rules would say of it.
//!
//! **Which instance a family covers** is found by first-order matching of `S`
//! against the type, with the parameters of the hypothesis as the only
//! unknowns (`lang.md` 3.3 and section 7). Unification would solve a name of
//! the program, and "does this hypothesis cover this type" must not. The
//! matcher only proposes: the instance it proposes is built with the
//! solutions and compared with the type by conversion, and that comparison is
//! the answer.
//!
//! **A runtime field** is one written `1`, or one with nothing written whose
//! type is not of class `0` at the instance being judged (`lang.md` 1.3, rule
//! 2): the class is read after the parameters are replaced by the arguments.
//!
//! **Whether a type splits** (`lang.md` 3.7) is the other judgment on a type
//! that lives here: [`splits`] reads the type as [`no_size`] does, and says
//! whether every token a content of it holds has a part.

use crate::class::{Class4, Locals, class_of};
use crate::conv::{Conv, ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, Unfolding, close_body, eval_at, force_at, force_at_with, open_telescope};
use crate::ids::{CtorId, GlobalId, Lvl, Name, Origin, TelescopeId, TermId, TypeConId};
use crate::index_unify::{Indices, Occurs, as_constructor, occurs, unify_indices_at};
use crate::integer::closed_width_at;
use crate::level::LevelGraph;
use crate::quote::{QuoteMode, quote_at};
use crate::signature::GlobalKind;
use crate::term::{Binder, Term, Written};
use crate::value::{Closure, Elim, Env, FormValue, Head, Spine, UnfoldHead, Value};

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
/// section 8 name.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SizeReason {
    /// A declared type in the backend's table, which gives it a layout.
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
#[derive(Clone, PartialEq, Eq, Debug)]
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

/// Two answers are the same when they name the same two constructors and
/// both left an equation open or neither did. A value has no equality of its
/// own: conversion is what compares two of them, and it needs a context.
impl PartialEq for UnifyingCtors {
    fn eq(&self, other: &UnifyingCtors) -> bool {
        self.first == other.first
            && self.second == other.second
            && self.equation.is_some() == other.equation.is_some()
    }
}

impl Eq for UnifyingCtors {}

/// One type former that counts as having no size while an answer is being
/// found: `Self`, which is the former at the same parameters and any indices
/// (`lang.md` 3.3), or a former of a cycle a caller assumes, at any arguments.
#[derive(Clone)]
struct Assumed {
    /// The former.
    id: TypeConId,
    /// The parameters it stands at, or `None` for a former a caller assumes
    /// whatever its arguments.
    params: Option<Vec<Value>>,
}

/// What counts as having no size while an answer is being found: the type
/// formers a caller assumes, the ones being looked at, and the hypotheses in
/// scope.
#[derive(Clone, Copy)]
struct Taken<'a> {
    /// The type formers of a cycle, and the ones being looked at.
    assume: &'a [Assumed],
    /// The whole type of each hypothesis in scope.
    known: &'a [Value],
}

impl<'a> Taken<'a> {
    /// The same, with one more type former assumed.
    fn with(self, assume: &'a [Assumed]) -> Taken<'a> {
        Taken {
            assume,
            known: self.known,
        }
    }
}

/// Whether `ty` has no size, where `depth` says how many variables are in
/// scope around it, `assume` holds the type formers that count as having none
/// and `known` the type of each hypothesis in scope: `NoSize(X)`, or a
/// function type whose result is one.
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
    let assumed: Vec<Assumed> = assume
        .iter()
        .map(|&id| Assumed { id, params: None })
        .collect();
    let taken = Taken {
        assume: &assumed,
        known,
    };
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
        // Rule 1 speaks of the type an `extern` declares. A
        // `match` waiting on such a value is not that type: it is a type
        // stuck on an erased value, which the rules cannot read.
        Value::Rigid(Head::Global(id), spine)
            if !spine.iter().any(|elim| matches!(elim, Elim::Match(..))) =>
        {
            if cx.signature().builtins().integer == Some(id) {
                return integer(cx, ty, id, rec);
            }
            declared(cx, id)
        }
        // Rule 2: a tuple type.
        Value::TupleTy(closure, _) => tuple(cx, levels, depth, &closure, taken, rec),
        // Rule 3: a `type`.
        Value::TypeCon(id, args) => inductive(cx, levels, depth, id, &args, taken, rec),
        // Rule 4.
        Value::Pi(_, _) => Ok(NoSize::No(SizeReason::FunctionType)),
        // An array is `n` times its element, so it has no size when its
        // element has none (`lang.md` 3.3).
        Value::Array(parts) => judge(cx, levels, depth, &parts.0, taken, rec),
        // A lend is one word, the address, and none for a type with no size:
        // a lend of a token is nothing. `Str` has no size of its own, and its
        // bytes are held behind a lend (`lang.md` 3.3), which is then one
        // word, as a `Ptr` is.
        Value::Lent(_, parts) => {
            if is_str(cx, &parts.0, rec)? {
                return Ok(NoSize::No(lend_of_str(cx)));
            }
            judge(cx, levels, depth, &parts.0, taken, rec)
        }
        // The frame mark of a cell is a token, and a token occupies nothing
        // (`lang.md` 2.10).
        Value::Rigid(Head::Form(form), spine)
            if spine.is_empty() && matches!(&*form, FormValue::Frame(_)) =>
        {
            Ok(NoSize::Yes)
        }
        // Rule 5: a `Type` is erased and is never there to occupy anything
        // (`lang.md` 1.3 rule 3). Everything else is a value and no type, or a
        // type the rules cannot read: a variable, a stuck term, a
        // metavariable. A hypothesis `NoSize(T)` is what answers those, and
        // the caller holds the hypotheses.
        Value::Sort(..) => Ok(NoSize::Yes),
        _ => Ok(NoSize::No(SizeReason::Unknown)),
    }
}

/// Whether a hypothesis in scope already says this type has no size
/// (`lang.md` 3.3, the last rule).
fn is_known(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    ty: &Value,
    known: &[Value],
    rec: u32,
) -> Result<bool, CoreError> {
    for hypothesis in known {
        if covers(cx, levels, depth, hypothesis, ty, rec)? {
            return Ok(true);
        }
    }
    Ok(false)
}

// ---- a hypothesis about a family of types -------------------------------------

/// Whether one hypothesis says that `ty` has no size (`lang.md` 3.3, the last
/// rule). `hypothesis` is its whole type and `ty` stands under `depth`
/// variables.
///
/// `NoSize(X)` covers a type equal to `X`, compared as they stand with
/// nothing solved. `function (x: A, ..) -> NoSize(S)` covers the type that
/// first-order matching of `S` against `ty` finds, with the parameters as the
/// only unknowns, once the instance built from what it found is equal to `ty`
/// by conversion.
pub fn covers(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    hypothesis: &Value,
    ty: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let rec = rec.saturating_add(1);
    let Some(opened) = open_hypothesis(cx, depth, hypothesis, rec)? else {
        return Ok(false);
    };
    let unknowns = opened
        .arities
        .iter()
        .fold(0u32, |sum, arity| sum.saturating_add(*arity));
    if unknowns == 0 {
        return equal(cx, levels, depth, ty, &opened.subject, rec);
    }
    let mut matcher = Matcher {
        base: opened.base,
        top: Lvl(opened.base.0.saturating_add(unknowns)),
        solutions: vec![None; unknowns as usize],
    };
    // The matcher compares subterms and repeated parameters by conversion,
    // which records level equalities as it goes. It only proposes, and a
    // match that fails at a later place must leave no equality behind, so
    // everything it recorded is taken back. Only the last comparison below
    // writes into the graph.
    let mark = levels.mark();
    let matched = matcher.pattern(cx, levels, &opened.subject, ty, rec);
    levels.rewind(mark);
    if !matched? {
        return Ok(false);
    }
    // The solutions are not type-checked, and need not be: each one is a
    // subterm of `ty`, which is well typed, taken at the position of its
    // parameter in the subject. Nothing downstream reads them but the
    // conversion below, which compares the instance they build with `ty`.
    let Some(solutions) = matcher.solved(cx, rec)? else {
        return Ok(false);
    };
    // The matcher only proposes. What is believed is that the hypothesis at
    // those arguments gives the type, by conversion.
    let Some(instance) = instance(cx, hypothesis, &opened.arities, &solutions, rec)? else {
        return Ok(false);
    };
    equal(cx, levels, depth, ty, &instance, rec)
}

/// Whether a type is a hypothesis about sizes: `NoSize(X)`, or a function
/// type whose result is one, through any number of parameter lists.
pub fn is_hypothesis(cx: &Cx, ty: &Value, rec: u32) -> Result<bool, CoreError> {
    Ok(open_hypothesis(cx, Lvl(0), ty, rec)?.is_some())
}

/// A hypothesis with its parameters opened: the level of the first unknown,
/// how many each parameter list has, and the `S` of the `NoSize(S)` it ends
/// in.
struct OpenHypothesis {
    base: Lvl,
    arities: Vec<u32>,
    subject: Value,
}

/// Opens every parameter list of a hypothesis under fresh variables, down to
/// the `NoSize(S)` it gives. `None` when it gives something else.
///
/// The variables stand above everything in scope: above the context the
/// question stands in and above the environment the hypothesis was written
/// in, whichever reaches further, so that no unknown can be taken for a
/// variable of the program.
fn open_hypothesis(
    cx: &Cx,
    depth: Lvl,
    hypothesis: &Value,
    rec: u32,
) -> Result<Option<OpenHypothesis>, CoreError> {
    let mut value = hypothesis.clone();
    let mut base: Option<Lvl> = None;
    let mut next = depth;
    let mut arities = Vec::new();
    for step in 0..MAX_DEPTH {
        let at = rec.saturating_add(step);
        match force_at(cx, value, at)? {
            Value::Pi(closure, _) => {
                // The unknowns of every list follow one another, so a list
                // whose environment reaches past the ones before it has no
                // place among them.
                match base {
                    None => {
                        next = Lvl(depth.0.max(closure.env.len()));
                        base = Some(next);
                    }
                    Some(_) if closure.env.len() > next.0 => return Ok(None),
                    Some(_) => {}
                }
                let arity = cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..arity)
                    .map(|place| Value::var(Lvl(next.0.saturating_add(place))))
                    .collect();
                value = close_body(cx, &closure, &fresh, at)?;
                arities.push(arity);
                next = Lvl(next.0.saturating_add(arity));
            }
            other => {
                return Ok(subject_of(cx, &other).map(|subject| OpenHypothesis {
                    base: base.unwrap_or(depth),
                    arities,
                    subject,
                }));
            }
        }
    }
    Err(CoreError::TooDeep)
}

/// The hypothesis at the arguments the matcher found: each parameter list
/// closed with its share of them, down to the type its `NoSize` names.
fn instance(
    cx: &Cx,
    hypothesis: &Value,
    arities: &[u32],
    solutions: &[Value],
    rec: u32,
) -> Result<Option<Value>, CoreError> {
    let mut value = hypothesis.clone();
    let mut rest = solutions;
    for &arity in arities {
        let Value::Pi(closure, _) = force_at(cx, value, rec)? else {
            return Ok(None);
        };
        if cx.store().telescope_len(closure.telescope) != arity {
            return Ok(None);
        }
        let split = arity as usize;
        let (Some(now), Some(later)) = (rest.get(..split), rest.get(split..)) else {
            return Ok(None);
        };
        value = close_body(cx, &closure, now, rec)?;
        rest = later;
    }
    let forced = force_at(cx, value, rec)?;
    Ok(subject_of(cx, &forced))
}

/// The type a `NoSize(X)` speaks of, or nothing when the value is not one.
fn subject_of(cx: &Cx, value: &Value) -> Option<Value> {
    let declared = cx.signature().builtins().no_size?;
    let Value::Rigid(Head::Global(id), spine) = value else {
        return None;
    };
    if *id != declared {
        return None;
    }
    match spine.as_slice() {
        [Elim::App(args)] if args.len() == 1 => args.first().cloned(),
        _ => None,
    }
}

/// Whether two values are the same by conversion, with nothing solved.
fn equal(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    one: &Value,
    other: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let answer = convert_at(cx, levels, at, one, other, &mut NoSolving, rec)?;
    Ok(matches!(answer, Conv::Equal))
}

/// First-order matching of the subject of a hypothesis against a type. The
/// unknowns are the levels from `base` up to `top`, one for each parameter
/// of the hypothesis.
struct Matcher {
    base: Lvl,
    top: Lvl,
    solutions: Vec<Option<Value>>,
}

impl Matcher {
    /// The place of an unknown among the solutions, when the level is one.
    fn unknown(&self, level: Lvl) -> Option<usize> {
        if level.0 >= self.base.0 && level.0 < self.top.0 {
            Some(level.0.saturating_sub(self.base.0) as usize)
        } else {
            None
        }
    }

    /// Whether any unknown stands in a value.
    fn mentions_an_unknown(&self, cx: &Cx, value: &Value, rec: u32) -> Result<bool, CoreError> {
        for level in self.base.0..self.top.0 {
            if occurs(cx, Lvl(level), self.top, value, false, rec)? != Occurs::Absent {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Matches a part of the subject against a part of the type. Both are
    /// forced without unfolding: what is matched is what was written.
    fn pattern(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        pattern: &Value,
        target: &Value,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let rec = rec.saturating_add(1);
        // A part with no unknown in it has nothing to find, and the two are
        // compared as they are.
        if !self.mentions_an_unknown(cx, pattern, rec)? {
            return equal(cx, levels, self.top, pattern, target, rec);
        }
        let pattern = force_at_with(cx, pattern.clone(), rec, Unfolding::No)?;
        let forced = force_at_with(cx, target.clone(), rec, Unfolding::No)?;
        match (&pattern, &forced) {
            (Value::Rigid(Head::Var(level), spine), _) => match self.unknown(*level) {
                // An unknown applied to arguments asks for a function, which
                // no first-order answer gives.
                Some(_) if !spine.is_empty() => Ok(false),
                Some(place) => self.bind(cx, levels, place, target, rec),
                None => match &forced {
                    Value::Rigid(Head::Var(other), second) if other == level => {
                        self.spines(cx, levels, spine, second, rec)
                    }
                    _ => Ok(false),
                },
            },
            (Value::Rigid(Head::Global(one), first), Value::Rigid(Head::Global(other), second)) => {
                if one != other {
                    return Ok(false);
                }
                self.spines(cx, levels, first, second, rec)
            }
            (
                Value::Unfold(UnfoldHead::Global(one), first, _),
                Value::Unfold(UnfoldHead::Global(other), second, _),
            ) => {
                if one != other {
                    return Ok(false);
                }
                self.spines(cx, levels, first, second, rec)
            }
            (Value::TypeCon(one, first), Value::TypeCon(other, second)) => {
                if one != other {
                    return Ok(false);
                }
                self.all(cx, levels, first, second, rec)
            }
            // A closed number counts as `zero` or `succ` of the one before it
            // (`lang.md` 2.11), so `succ(p)` peels one off a literal.
            (Value::Ctor(..), Value::Ctor(..) | Value::Nat(_)) => {
                let (Some(one), Some(other)) =
                    (as_constructor(cx, &pattern), as_constructor(cx, &forced))
                else {
                    return Ok(false);
                };
                if one.ctor != other.ctor {
                    return Ok(false);
                }
                self.all(cx, levels, &one.fields, &other.fields, rec)
            }
            // A lambda, a function type, a metavariable, a stuck loop, or two
            // shapes that differ: no first-order match is sure there.
            _ => Ok(false),
        }
    }

    /// An unknown met: bound the first time, and compared by conversion with
    /// what it was bound to every time after.
    fn bind(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        place: usize,
        target: &Value,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let top = self.top;
        match self.solutions.get_mut(place) {
            Some(Some(before)) => {
                let before = before.clone();
                equal(cx, levels, top, &before, target, rec)
            }
            Some(slot) => {
                *slot = Some(target.clone());
                Ok(true)
            }
            None => Ok(false),
        }
    }

    /// Two lists of values, place by place.
    fn all(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        patterns: &[Value],
        targets: &[Value],
        rec: u32,
    ) -> Result<bool, CoreError> {
        if patterns.len() != targets.len() {
            return Ok(false);
        }
        for (pattern, target) in patterns.iter().zip(targets.iter()) {
            if !self.pattern(cx, levels, pattern, target, rec)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Two spines of the same length: calls with as many arguments, and the
    /// same field. A `match` that waits on a stuck value is no first-order
    /// shape.
    fn spines(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        first: &Spine,
        second: &Spine,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if first.len() != second.len() {
            return Ok(false);
        }
        for (one, other) in first.iter().zip(second.iter()) {
            let fits = match (one, other) {
                (Elim::App(left), Elim::App(right)) => self.all(cx, levels, left, right, rec)?,
                (Elim::Proj(left, _), Elim::Proj(right, _)) => left == right,
                _ => false,
            };
            if !fits {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Every solution, once each unknown has one and none of them mentions a
    /// level at or above the base. A solution comes from the type, which
    /// stands below the base; one that reached that high would name an
    /// unknown, or a variable the type does not have.
    fn solved(&self, cx: &mut Cx, rec: u32) -> Result<Option<Vec<Value>>, CoreError> {
        let mut out = Vec::with_capacity(self.solutions.len());
        for solution in &self.solutions {
            let Some(solution) = solution else {
                return Ok(None);
            };
            // Writing the value out under the binders below the base is what
            // says that it needs none above: a level there has no index.
            match quote_at(cx, self.base, solution, QuoteMode::Folded, rec) {
                Ok(_) => out.push(solution.clone()),
                Err(CoreError::BadId) => return Ok(None),
                Err(error) => return Err(error),
            }
        }
        Ok(Some(out))
    }
}

/// Rule 1: a declared type has a size when it is in the backend's table,
/// `u64` and `Ptr`, and none otherwise (`lang.md` 2.2, 3.3). `Str` is not in
/// it: it has no size of its own, and its bytes are held behind a lend or a
/// `Ptr`. A definition that is stuck never unfolds, so nothing of it can be
/// read.
fn declared(cx: &Cx, id: GlobalId) -> Result<NoSize, CoreError> {
    let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
    Ok(match decl.kind {
        GlobalKind::Extern if in_table(cx, id) => NoSize::No(SizeReason::Extern(id)),
        GlobalKind::Extern => NoSize::Yes,
        GlobalKind::Def => NoSize::No(SizeReason::Unknown),
    })
}

/// Rule 1 for an integer type: `Integer(sign, width)` has as many bits as
/// its width, whatever its sign (`lang.md` 3.3 and section 5), so at a closed
/// width the backend's table gives it a layout. A width that is not closed
/// names no row of the table: the type is not known, and counts as having a
/// size.
fn integer(cx: &Cx, ty: &Value, id: GlobalId, rec: u32) -> Result<NoSize, CoreError> {
    Ok(match closed_width_at(cx, ty, rec)? {
        Some(_) => NoSize::No(SizeReason::Extern(id)),
        None => NoSize::No(SizeReason::Unknown),
    })
}

/// Whether a type is the declared `Str`, which has no size of its own
/// (`lang.md` 3.3).
fn is_str(cx: &Cx, ty: &Value, rec: u32) -> Result<bool, CoreError> {
    let Some(str_type) = cx.signature().builtins().str_type else {
        return Ok(false);
    };
    Ok(matches!(
        force_at(cx, ty.clone(), rec)?,
        Value::Rigid(Head::Global(id), spine) if id == str_type && spine.is_empty()
    ))
}

/// Why a lend of `Str` has a size: it is an address, one word, as a `Ptr` is,
/// and `Ptr` is in the backend's table.
fn lend_of_str(cx: &Cx) -> SizeReason {
    match cx.signature().builtins().ptr {
        Some(ptr) => SizeReason::Extern(ptr),
        None => SizeReason::Unknown,
    }
}

/// Whether a declared type is one the backend lays out (`lang.md` 2.2). A
/// `Ref(T)` is one word, whatever it points to, and `Integer` is the former
/// of the integer types, each of the size of its width.
pub fn in_table(cx: &Cx, id: GlobalId) -> bool {
    let builtins = cx.signature().builtins();
    builtins.u64_type == Some(id)
        || builtins.integer == Some(id)
        || builtins.ptr == Some(id)
        || builtins.ref_type == Some(id)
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
    let types: Vec<Value> = open.iter().map(|binder| binder.ty.clone()).collect();
    for (place, binder) in open.iter().enumerate() {
        let before = types.get(..place).unwrap_or_default();
        if !is_runtime(cx, binder.written, &binder.ty, base, before)? {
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
    // A type of the cycle being looked at counts as having no size while it
    // is looked at, and so does `Self`: the former at the same parameters,
    // whatever its indices (`lang.md` 3.3). The former at other parameters,
    // `Box(u64)` inside `Box(Box(u64))`, is another type and is read by the
    // rules.
    if is_assumed(cx, levels, depth, id, &given, taken.assume, rec)? {
        return Ok(NoSize::Yes);
    }
    let mut inner = taken.assume.to_vec();
    inner.push(Assumed {
        id,
        params: Some(given.clone()),
    });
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

/// Whether a former at these parameters is one that counts as having no size
/// while the answer is found.
fn is_assumed(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    id: TypeConId,
    given: &[Value],
    assume: &[Assumed],
    rec: u32,
) -> Result<bool, CoreError> {
    // Only a parameter that is a type, or a family of types, can change the
    // size: a value parameter is erased, and a layout cannot depend on an
    // erased value (`lang.md` 5). So `Chain(next, tail)` inside `chain_node`
    // is `Self` whatever `next` is, and `Box(u64)` inside `Box(Box(u64))` is
    // not.
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let binders = cx
        .store()
        .telescope(decl.params)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let is_type: Vec<bool> = binders
        .iter()
        .map(|binder| gives_a_type(cx, binder.ty))
        .collect();
    for assumed in assume {
        if assumed.id != id {
            continue;
        }
        let Some(params) = &assumed.params else {
            return Ok(true);
        };
        if params.len() != given.len() {
            continue;
        }
        let mut same = true;
        for (place, (one, other)) in params.iter().zip(given.iter()).enumerate() {
            if !is_type.get(place).copied().unwrap_or(true) {
                continue;
            }
            if !equal(cx, levels, depth, one, other, rec)? {
                same = false;
                break;
            }
        }
        if same {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether a binder's type, as declared, is `Type` or a function type to
/// `Type`: a type or a family of types, which is what a layout may depend on.
fn gives_a_type(cx: &Cx, ty: TermId) -> bool {
    let mut at = ty;
    for _ in 0..MAX_DEPTH {
        match cx.store().term(at) {
            Some(Term::Sort(..)) => return true,
            Some(Term::Pi(_, body, _)) => at = body,
            _ => return false,
        }
    }
    false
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
    let types: Vec<Value> = open.iter().map(|(_, ty)| ty.clone()).collect();
    for (place, (binder, ty)) in open.iter().enumerate() {
        let before = types.get(..place).unwrap_or_default();
        if !is_runtime(cx, binder.written, ty, depth, before)? {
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

/// Whether a field is there at runtime: written `1`, or nothing written on
/// it and its type of class `1` or `*` at this instance (`lang.md` 1.3, rule
/// 2). A field written `tracked` or of class `tracked` is a token, which is
/// not. `before` holds the types of the fields before it, the first at the
/// level `base`; a variable below `base` has a type this judgment does not
/// see, and a class that is not known counts as `1`, which is there.
fn is_runtime(
    cx: &Cx,
    written: Written,
    ty: &Value,
    base: Lvl,
    before: &[Value],
) -> Result<bool, CoreError> {
    match written {
        Written::Ghost | Written::Tracked => return Ok(false),
        // `1` stands only on a type of class `*` (`lang.md` 1.2).
        Written::Once => return Ok(true),
        Written::None => {}
    }
    let lookup = |level: Lvl| {
        level
            .0
            .checked_sub(base.0)
            .and_then(|at| before.get(at as usize).cloned())
    };
    let top = Lvl(base.0.saturating_add(count(before.len())));
    let class = class_of(cx, Locals::Lookup(top, &lookup), ty)?;
    Ok(class.counts_as().in_program())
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

// ---- splits ----------------------------------------------------------------------

/// Whether an access to a cell of a type may be split by part (`lang.md`
/// 3.7): whether every token a content of the type holds has a part.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Splits {
    /// Every token it holds has a part, or it holds none.
    Yes,
    /// It does not split, or nothing says that it does, and this is why.
    No(NoPart),
}

impl Splits {
    /// True for `Yes` only.
    pub fn is_yes(&self) -> bool {
        matches!(self, Splits::Yes)
    }
}

/// Why a type does not split. It is what LUS4019 shows: "the content holds
/// a `Prophecy`".
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NoPart {
    /// It holds a token of this declared type, which has no part.
    Holds(GlobalId),
    /// Nothing the rules of `lang.md` 3.7 read: a type variable whose sort
    /// is not `* Type` or `0 Type`, a term that does not reduce. A
    /// hypothesis `Splits(T)` is what answers those.
    Unknown,
}

/// Whether `ty` splits, where `locals` holds the types of the variables in
/// scope around it and `known` the type of each hypothesis `Splits(X)` in
/// scope.
///
/// The rules are read in the order `lang.md` 3.7 writes them, on the forced
/// type. An `Access` to a cell of `U` holds what a content of `U` holds, so
/// it splits when `U` does; an `Alloc` holds nothing. Any other declared
/// type of class `tracked` is a token with no part. A declared type of
/// another class holds no token, and an array holds what its element does.
/// A `type` and a tuple type split when the type of every field that is not
/// written `0` does, the type itself counting as one that does while it is
/// looked at. A function type and a sort hold no token. A type variable
/// splits when its sort is `* Type` or `0 Type`.
pub fn splits(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: Locals<'_>,
    ty: &Value,
    known: &[Value],
) -> Result<Splits, CoreError> {
    let mut walk = Parts {
        outer: locals,
        inner: Vec::new(),
        assume: Vec::new(),
        known,
    };
    walk.judge(cx, levels, ty, 0)
}

/// One walk of [`splits`]. The variables below `outer.depth()` are the
/// caller's; the ones above are the fields the walk went under, and `inner`
/// holds their types.
struct Parts<'a> {
    outer: Locals<'a>,
    inner: Vec<Value>,
    /// The type formers being looked at, each at its parameters.
    assume: Vec<Assumed>,
    known: &'a [Value],
}

impl Parts<'_> {
    /// The level the next variable the walk goes under takes.
    fn depth(&self) -> Lvl {
        Lvl(self.outer.depth().saturating_add(count(self.inner.len())))
    }

    /// The class of a type where the walk stands.
    fn class(&self, cx: &Cx, ty: &Value) -> Result<Class4, CoreError> {
        let outer = self.outer.depth();
        let lookup = |level: Lvl| match level.0.checked_sub(outer) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).cloned(),
        };
        class_of(cx, Locals::Lookup(self.depth(), &lookup), ty)
    }

    fn judge(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        ty: &Value,
        rec: u32,
    ) -> Result<Splits, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let rec = rec.saturating_add(1);
        let depth = self.depth();
        let builtins = *cx.signature().builtins();
        // A hypothesis in scope settles the type it speaks of.
        for hypothesis in self.known {
            let said = match (builtins.splits, force_at(cx, hypothesis.clone(), rec)?) {
                (Some(former), Value::Rigid(Head::Global(id), spine)) if id == former => {
                    match spine.as_slice() {
                        [Elim::App(args)] => args.first().cloned(),
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(said) = said
                && equal(cx, levels, depth, ty, &said, rec)?
            {
                return Ok(Splits::Yes);
            }
        }
        let forced = force_at(cx, ty.clone(), rec)?;
        match &forced {
            Value::Rigid(Head::Global(id), spine)
                if !spine.iter().any(|elim| matches!(elim, Elim::Match(..))) =>
            {
                let first = match spine.as_slice() {
                    [Elim::App(args)] => args.first().cloned(),
                    _ => None,
                };
                // An access holds what the content of its cell holds, and
                // an array what its elements do.
                if Some(*id) == builtins.access || Some(*id) == builtins.array {
                    return match first {
                        Some(held) => self.judge(cx, levels, &held, rec),
                        None => Ok(Splits::No(NoPart::Unknown)),
                    };
                }
                if Some(*id) == builtins.alloc {
                    return Ok(Splits::Yes);
                }
                let decl = cx.signature().global(*id).ok_or(CoreError::BadId)?;
                if decl.kind != GlobalKind::Extern {
                    return Ok(Splits::No(NoPart::Unknown));
                }
                Ok(match self.class(cx, &forced)? {
                    Class4::Tracked => Splits::No(NoPart::Holds(*id)),
                    Class4::Zero | Class4::One | Class4::Many => Splits::Yes,
                    Class4::Unknown => Splits::No(NoPart::Unknown),
                })
            }
            Value::TupleTy(closure, _) => {
                let binders = cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                self.fields(cx, levels, &binders, closure.env.clone(), rec)
            }
            Value::TypeCon(id, args) => self.inductive(cx, levels, *id, args, rec),
            Value::Array(parts) => self.judge(cx, levels, &parts.0, rec),
            // A function is code or nothing, an address is a word, and a
            // type is erased: none holds a token.
            Value::Pi(..) | Value::Sort(..) | Value::Lent(..) => Ok(Splits::Yes),
            // A type variable of `* Type` or of `0 Type` stands for types
            // that hold no token. Any other waits for a hypothesis.
            _ => Ok(match self.class(cx, &forced)? {
                Class4::Many | Class4::Zero => Splits::Yes,
                _ => Splits::No(NoPart::Unknown),
            }),
        }
    }

    /// A `type` applied to its parameters and its indices: every field of
    /// every constructor.
    fn inductive(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        id: TypeConId,
        args: &[Value],
        rec: u32,
    ) -> Result<Splits, CoreError> {
        let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let (params, ctors) = (decl.params, decl.ctors.clone());
        let params = cx.store().telescope_len(params) as usize;
        let Some(given) = args.get(..params) else {
            return Ok(Splits::No(NoPart::Unknown));
        };
        let given = given.to_vec();
        let depth = self.depth();
        if is_assumed(cx, levels, depth, id, &given, &self.assume, rec)? {
            return Ok(Splits::Yes);
        }
        self.assume.push(Assumed {
            id,
            params: Some(given.clone()),
        });
        let mut answer = Splits::Yes;
        for ctor in ctors {
            let fields = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?.fields;
            let binders = cx
                .store()
                .telescope(fields)
                .ok_or(CoreError::BadId)?
                .to_vec();
            let env = Env::empty().extend(given.iter().cloned());
            answer = self.fields(cx, levels, &binders, env, rec)?;
            if !answer.is_yes() {
                break;
            }
        }
        self.assume.pop();
        Ok(answer)
    }

    /// The fields of a constructor or of a tuple type, each under the ones
    /// before it. A field written `0` is only mentioned: it holds no token.
    fn fields(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        binders: &[Binder],
        mut env: Env,
        rec: u32,
    ) -> Result<Splits, CoreError> {
        let before = self.inner.len();
        let mut answer = Splits::Yes;
        for binder in binders {
            let ty = eval_at(cx, &env, binder.ty, rec)?;
            if binder.written != Written::Ghost {
                answer = self.judge(cx, levels, &ty, rec)?;
                if !answer.is_yes() {
                    break;
                }
            }
            env = env.push(Value::var(self.depth()));
            self.inner.push(ty);
        }
        self.inner.truncate(before);
        Ok(answer)
    }
}

/// A length as a `u32`. A program never declares more than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
