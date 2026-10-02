//! The translation from a goal and the hypotheses in scope to a problem of
//! linear arithmetic (`lang.md` 3.1).
//!
//! The problem is the hypotheses **and the negated goal**, so a certificate
//! that refutes it is what proves the goal. Nothing here searches: it only
//! reads types and terms as inequalities between unknown numbers, natural
//! numbers for a term of type `Nat` and rationals for a term of type `Part`.
//!
//! This is part of the trusted checker (`lang.md` section 0): a reading that
//! says more than the source does would let a false goal be proved. So every
//! step below is either exact or weaker than the truth. A term that is not
//! interpreted becomes a fresh unknown, which says only that it is a natural
//! number; a hypothesis that is not of a goal form is dropped. Both leave the
//! problem easier to satisfy and so harder to refute, which can lose a proof
//! but never make one up.
//!
//! **What the heads are read as.** `Le(a, b)` is `b - a >= 0`. `Lt(a, b)` is
//! a definition whose body is `Le(succ(a), b)`, so forcing it is all it takes.
//! `Eq(Nat, a, b)` is two facts. `Not(P)` is a definition whose body is a
//! function type, so it has to be seen before anything is unfolded, exactly as
//! `lang.md` 3.1 lists it.
//!
//! **What a part is.** `PartLe(p, q)` is `q - p >= 0` and `PartLt(p, q)` is
//! `q - p > 0`, strict: between two rationals there is no next one. `Eq(Part,
//! p, q)` is two facts. A term of type `Part` is a sum of unknowns with
//! fractions as coefficients, and a statement over parts is multiplied by the
//! least common multiple of its denominators before it is stated, so that a
//! problem holds whole numbers only. An unknown that stands for a part is
//! above zero, and that is a strict fact of the problem, not a thing the
//! unknown carries.
//!
//! **What a meta is.** The goal is decided last, after unification has fixed
//! the expected type (`lang.md` 3.1, "When"), and nothing here solves
//! anything. A metavariable that is still unsolved therefore stands for a
//! number nobody knows yet, which is an atom like any other.

use std::collections::{BTreeMap, BTreeSet};

use crate::arith::linear::{BigInt, Linear, Unknown, gcd};
use crate::arith::problem::{Guarded, Problem};
use crate::arith::rational::Rational;
use crate::conv::{ConvAt, ConvMode, NoSolving, convert};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, Unfolding, apply_at, force_at, force_at_with, global_value, part_literal};
use crate::ids::{GlobalId, Lvl, Origin, TermId};
use crate::level::LevelGraph;
use crate::nat::BigUint;
use crate::signature::Builtins;
use crate::value::{Args, Elim, Head, UnfoldHead, Value};

/// A goal and its hypotheses read as a problem, with what the reading stands
/// for.
#[derive(Clone, Debug)]
pub struct Translated {
    /// The hypotheses and the negated goal.
    pub problem: Problem,
    /// The value `Unknown(i)` stands for: an atom, or the `sub`, the `half`
    /// or the `part_of` call the unknown names.
    pub unknowns: Vec<Value>,
    /// Which rule made each unknown, in the same order. A counterexample is
    /// read out as one line for each atom, so what is an atom is said here
    /// and not worked out again outside.
    pub kinds: Vec<Kind>,
    /// For each fact of `problem.facts`, the hypothesis it came from.
    /// `None` for a fact of the negated goal, and for a fact that only says
    /// what an interpreted head or a `nat` atom means.
    pub facts: Vec<Option<u32>>,
    /// The same for each of `problem.differ`, which is where a
    /// `Not(Eq(Nat, a, b))` went.
    ///
    /// `problem.guarded` has no such list: a guarded fact says what a
    /// truncated `sub` means and rests on no hypothesis at all.
    pub differ_from: Vec<Option<u32>>,
}

/// The goal was not of a goal form (`lang.md` 3.1), with why. Only a goal is
/// ever reported: a hypothesis that is not of a goal form is skipped, because
/// the scope of a hole holds whatever the definition bound.
///
/// The reason says the shape and not the type itself: `lus_core` holds no
/// table of names, so a type printed here would have a number in the place of
/// every name. Whoever reports the error holds the names and writes the type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NotInFragment {
    /// The goal, which is an error: there is nothing else to prove it with.
    Goal(String),
}

/// A goal and the hypotheses in scope as a problem whose refutation proves the
/// goal.
///
/// Every value stands under `depth` binders, the ones the goal was found
/// under. A hypothesis is a proof term and the type it has; the term rides
/// along so that the caller can name what a fact came from.
///
/// `levels` takes the universe constraints that comparing two atoms records,
/// so they reach the one cycle check of the run (`lang.md` 1.4). They are the
/// caller's, because a graph of its own would hold none of the levels the
/// values name and every comparison that met a `Sort` would fail.
pub fn translate(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    goal: &Value,
    hypotheses: &[(TermId, Value)],
) -> Result<Result<Translated, NotInFragment>, CoreError> {
    let mut run = Translation::new(cx, levels, depth);
    // The hypotheses come first so that the facts of the problem are read in
    // the order the scope was written, and the negated goal is what is left.
    run.read_hypotheses(cx, hypotheses)?;
    let Some(read) = run.read_prop(cx, goal)? else {
        return Ok(Err(NotInFragment::Goal(why_not(cx, &run.builtins, goal)?)));
    };
    run.assert(cx, &read.negated())?;
    run.state_built_in()?;
    Ok(Ok(run.finish()?))
}

/// The hypotheses in scope as a problem whose refutation proves the goal
/// `Empty`. `Empty` has no atom and nothing to negate, so the problem is the
/// hypotheses alone and the bound of each atom, and a certificate of it says
/// that they contradict each other (`lang.md` 3.1).
///
/// Everything else is as [`translate`] reads it, so the facts are numbered as
/// they would be under any goal, without the facts of a negated one.
pub fn translate_empty(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    hypotheses: &[(TermId, Value)],
) -> Result<Translated, CoreError> {
    let mut run = Translation::new(cx, levels, depth);
    run.read_hypotheses(cx, hypotheses)?;
    run.state_built_in()?;
    run.finish()
}

// ---- propositions -----------------------------------------------------------

/// What a proposition of the fragment compares, and whether a `Not` stands in
/// front of it.
#[derive(Clone, Debug)]
struct Read {
    /// The two terms and how they are compared.
    prop: Prop,
    /// True when the source wrote `Not` around it.
    negated: bool,
}

/// How two terms of type `Nat`, or two of type `Part`, are compared.
#[derive(Clone, Debug)]
enum Prop {
    /// `Le(a, b)`, which is `a <= b`.
    Le(Value, Value),
    /// `Eq(Nat, a, b)`.
    Eq(Value, Value),
    /// `PartLe(p, q)`, which is `p <= q`.
    PartLe(Value, Value),
    /// `PartLt(p, q)`, which is `p < q`.
    PartLt(Value, Value),
    /// `Eq(Part, p, q)`.
    PartEq(Value, Value),
}

impl Read {
    /// The proposition with the `Not` put on or taken off. This is what makes
    /// the problem hold the negated goal.
    fn negated(&self) -> Read {
        Read {
            prop: self.prop.clone(),
            negated: !self.negated,
        }
    }
}

// ---- the run ----------------------------------------------------------------

/// What kind of thing an unknown names. Two unknowns of different kinds are
/// never the same, whatever their values.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kind {
    /// A term of type `Nat` that no rule interprets: what a counterexample
    /// gives a number to.
    Atom,
    /// A truncated `sub(a, b)`, which the guarded facts of the problem
    /// describe.
    Sub,
    /// A `half(t)`, which two plain facts describe.
    Half,
    /// A term of type `Part` that no rule interprets: an unknown of the
    /// rational sort, above zero, that a counterexample gives a part to.
    Part,
    /// A `part_of(p, q)` of two parts that are not literals: one unknown of
    /// the rational sort, above zero. The problem says nothing of what it is
    /// a product of.
    Product,
}

impl Kind {
    /// True when an unknown of this kind is of the rational sort
    /// (`lang.md` 3.1).
    pub fn is_rational(self) -> bool {
        matches!(self, Kind::Part | Kind::Product)
    }
}

/// One unknown: what it names, and what says two of them are the same.
struct Named {
    /// Which rule made it.
    kind: Kind,
    /// The arguments compared to decide that two of them are one. For an
    /// atom it is the atom itself.
    args: Vec<Value>,
    /// The value the unknown stands for, as it was written.
    value: Value,
    /// True when one of the values this unknown stands for is a `nat(x)`, so
    /// that it carries the bound of `lang.md` 3.1, "Built in". Two values
    /// that merged into one unknown are convertible, so the bound of either
    /// one holds for both.
    bounded: bool,
}

/// The problem as it is being built.
struct Translation<'a> {
    /// How many binders every value stands under.
    depth: Lvl,
    /// The names the checker knows (`lang.md` 2.11).
    builtins: Builtins,
    /// The unknowns, in the order they were first met.
    named: Vec<Named>,
    /// The facts so far.
    facts: Vec<Linear>,
    /// The facts that are strict, each by its index in `facts`.
    strict: BTreeSet<u32>,
    /// Where each fact came from.
    from_each: Vec<Option<u32>>,
    /// The differences so far.
    differ: Vec<Linear>,
    /// Where each difference came from.
    differ_from: Vec<Option<u32>>,
    /// The guarded facts so far.
    guarded: Vec<Guarded>,
    /// Which hypothesis is being read, and `None` for the goal.
    from: Option<u32>,
    /// The levels of the run, where comparing two atoms records what its
    /// answer rests on.
    levels: &'a mut LevelGraph,
}

impl<'a> Translation<'a> {
    fn new(cx: &Cx, levels: &'a mut LevelGraph, depth: Lvl) -> Translation<'a> {
        Translation {
            depth,
            builtins: *cx.signature().builtins(),
            named: Vec::new(),
            facts: Vec::new(),
            strict: BTreeSet::new(),
            from_each: Vec::new(),
            differ: Vec::new(),
            differ_from: Vec::new(),
            guarded: Vec::new(),
            from: None,
            levels,
        }
    }

    /// The problem, with what each unknown stands for.
    ///
    /// The problem is put through `Problem::check` here, so that nothing
    /// outside has to: a term out of normal form, or one over an unknown the
    /// problem does not have, could only be a defect of the reading above,
    /// and is a failure of the checker and not a problem to search.
    fn finish(self) -> Result<Translated, CoreError> {
        let unknowns = u32::try_from(self.named.len()).map_err(|_| CoreError::TooDeep)?;
        let mut rational = BTreeSet::new();
        for (at, named) in self.named.iter().enumerate() {
            if named.kind.is_rational() {
                rational.insert(Unknown(count(at)?));
            }
        }
        let problem = Problem {
            unknowns,
            rational,
            facts: self.facts,
            strict: self.strict,
            differ: self.differ,
            guarded: self.guarded,
        };
        // A statement over both sorts is refused here too. Well typed terms
        // give none: a term of type `Nat` is never read as a part.
        problem.check().map_err(|_| CoreError::Malformed)?;
        let mut values = Vec::with_capacity(self.named.len());
        let mut kinds = Vec::with_capacity(self.named.len());
        for named in self.named {
            values.push(named.value);
            kinds.push(named.kind);
        }
        Ok(Translated {
            problem,
            unknowns: values,
            kinds,
            facts: self.from_each,
            differ_from: self.differ_from,
        })
    }

    /// States every hypothesis of a goal form, in the order of the scope, each
    /// fact marked with the hypothesis it came from.
    fn read_hypotheses(
        &mut self,
        cx: &mut Cx,
        hypotheses: &[(TermId, Value)],
    ) -> Result<(), CoreError> {
        for (at, (_, ty)) in hypotheses.iter().enumerate() {
            let at = u32::try_from(at).map_err(|_| CoreError::TooDeep)?;
            let Some(read) = self.read_prop(cx, ty)? else {
                // `lang.md` 3.1 names the hypotheses a hole reads; a local of
                // any other type says nothing about numbers and is passed
                // over.
                continue;
            };
            self.from = Some(at);
            self.assert(cx, &read)?;
        }
        self.from = None;
        Ok(())
    }

    /// The proposition a type states, or `None` when it is not of a goal form.
    ///
    /// The head is read twice, as `lang.md` 3.1 states the forms: `Not` is a
    /// definition whose body is a function type, so it is gone once anything
    /// is unfolded, while `Le`, `Lt` and `Eq` are definitions whose body is
    /// the type former, so only the forced head names them.
    fn read_prop(&mut self, cx: &mut Cx, ty: &Value) -> Result<Option<Read>, CoreError> {
        let folded = force_at_with(cx, ty.clone(), 0, Unfolding::No)?;
        let mut negated = false;
        let mut inner = ty.clone();
        if let Some((id, args)) = global_call(&folded)
            && self.builtins.not == Some(id)
            && let [only] = args.as_ref()
        {
            negated = true;
            inner = only.clone();
        }
        let forced = force_at(cx, inner, 0)?;
        // The orders of parts are declared and have no body, so the forced
        // head still names them.
        if let Some((id, args)) = global_call(&forced)
            && let [left, right] = args.as_ref()
        {
            if self.builtins.part_le == Some(id) {
                let prop = Prop::PartLe(left.clone(), right.clone());
                return Ok(Some(Read { prop, negated }));
            }
            if self.builtins.part_lt == Some(id) {
                let prop = Prop::PartLt(left.clone(), right.clone());
                return Ok(Some(Read { prop, negated }));
            }
        }
        let Value::TypeCon(id, args) = forced else {
            return Ok(None);
        };
        if self.builtins.le == Some(id)
            && let [left, right] = args.as_ref()
        {
            let prop = Prop::Le(left.clone(), right.clone());
            return Ok(Some(Read { prop, negated }));
        }
        if self.builtins.eq == Some(id)
            && let [ty, left, right] = args.as_ref()
        {
            if is_nat(cx, &self.builtins, ty)? {
                let prop = Prop::Eq(left.clone(), right.clone());
                return Ok(Some(Read { prop, negated }));
            }
            if is_part(cx, &self.builtins, ty)? {
                let prop = Prop::PartEq(left.clone(), right.clone());
                return Ok(Some(Read { prop, negated }));
            }
        }
        Ok(None)
    }

    /// Puts what the proposition says into the problem.
    ///
    /// `Le(a, b)` is `b - a >= 0` and its `Not` is `a - b - 1 >= 0`, because
    /// an unknown is a natural number and "not less or equal" is "greater",
    /// which on whole numbers is "greater by at least one". `Eq(Nat, a, b)`
    /// is `a - b >= 0` and `b - a >= 0`, and its `Not` is `a - b != 0`.
    ///
    /// Over parts nothing is added to turn an order around: the `Not` of
    /// `PartLe(p, q)` is `p - q > 0`, and `PartLt(p, q)` is `q - p > 0`.
    fn assert(&mut self, cx: &mut Cx, read: &Read) -> Result<(), CoreError> {
        match (&read.prop, read.negated) {
            (Prop::Le(left, right), false) => {
                let (left, right) = self.two(cx, left, right)?;
                self.fact(minus(&right, &left));
            }
            (Prop::Le(left, right), true) => {
                let (left, right) = self.two(cx, left, right)?;
                self.fact(shifted(&minus(&left, &right), -1));
            }
            (Prop::Eq(left, right), false) => {
                let (left, right) = self.two(cx, left, right)?;
                self.fact(minus(&left, &right));
                self.fact(minus(&right, &left));
            }
            (Prop::Eq(left, right), true) => {
                let (left, right) = self.two(cx, left, right)?;
                self.differ.push(minus(&left, &right));
                self.differ_from.push(self.from);
            }
            (Prop::PartLe(left, right), false) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.fact(right.minus(&left).whole());
            }
            (Prop::PartLe(left, right), true) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.strict_fact(left.minus(&right).whole())?;
            }
            (Prop::PartLt(left, right), false) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.strict_fact(right.minus(&left).whole())?;
            }
            (Prop::PartLt(left, right), true) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.fact(left.minus(&right).whole());
            }
            (Prop::PartEq(left, right), false) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                let difference = left.minus(&right).whole();
                self.fact(difference.clone());
                self.fact(difference.negate());
            }
            (Prop::PartEq(left, right), true) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.differ.push(left.minus(&right).whole());
                self.differ_from.push(self.from);
            }
        }
        Ok(())
    }

    /// Both sides of a proposition, read as linear terms.
    fn two(
        &mut self,
        cx: &mut Cx,
        left: &Value,
        right: &Value,
    ) -> Result<(Linear, Linear), CoreError> {
        let left = self.term(cx, left)?;
        let right = self.term(cx, right)?;
        Ok((left, right))
    }

    /// Both sides of a proposition over parts, the left one read first.
    fn two_parts(
        &mut self,
        cx: &mut Cx,
        left: &Value,
        right: &Value,
    ) -> Result<(Mix, Mix), CoreError> {
        let left = self.part_term(cx, left)?;
        let right = self.part_term(cx, right)?;
        Ok((left, right))
    }

    /// A strict fact of whatever is being read now: `term > 0`.
    fn strict_fact(&mut self, term: Linear) -> Result<(), CoreError> {
        self.strict.insert(count(self.facts.len())?);
        self.fact(term);
        Ok(())
    }

    /// A fact of whatever is being read now.
    fn fact(&mut self, term: Linear) {
        self.facts.push(term);
        self.from_each.push(self.from);
    }

    /// A fact that only says what an interpreted head means. It holds
    /// whatever the hypotheses are, so it names none of them.
    fn given_fact(&mut self, term: Linear) {
        self.facts.push(term);
        self.from_each.push(None);
    }

    /// A term of type `Nat` as a linear term.
    ///
    /// The walk is a stack and not a recursion, so a term that is nested
    /// deeper than the checker allows gives `CoreError::TooDeep` and never
    /// runs the machine out of stack. How far the walk has come is no part of
    /// how far evaluation may go: the reading of a subterm is the same
    /// wherever it stands.
    fn term(&mut self, cx: &mut Cx, value: &Value) -> Result<Linear, CoreError> {
        let mut jobs = vec![Job::Read(value.clone())];
        let mut done: Vec<Linear> = Vec::new();
        while let Some(job) = jobs.pop() {
            // How wide the walk is allowed to get. Evaluating one subterm has
            // a budget of its own: a term deep in a chain is forced with as
            // many steps as the same term written at the top.
            if jobs.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            match job {
                Job::Read(value) => match shape_of(cx, &self.builtins, &value)? {
                    Shape::Number(number) => done.push(Linear::constant(BigInt::from(number))),
                    Shape::Succ(inner) => {
                        jobs.push(Job::Succ);
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Add(left, right) => {
                        jobs.push(Job::Add);
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Sub(left, right) => {
                        let args = vec![left.clone(), right.clone()];
                        jobs.push(Job::Sub(value, args));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Half(inner) => {
                        let args = vec![inner.clone()];
                        jobs.push(Job::Half(value, args));
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Sized(call, elem, length) => {
                        let size = self.builtins.size.ok_or(CoreError::Malformed)?;
                        let of_one =
                            apply_at(cx, global_value(cx, size)?, Args::from(vec![elem]), 0)?;
                        jobs.push(Job::Sized(call));
                        jobs.push(Job::Read(length));
                        jobs.push(Job::Read(of_one));
                    }
                    Shape::Atom(atom) => {
                        let args = vec![atom.clone()];
                        let (unknown, _) = self.name(cx, Kind::Atom, &args, atom)?;
                        done.push(Linear::unknown(unknown));
                    }
                },
                Job::Sized(call) => {
                    let length = done.pop().ok_or(CoreError::Malformed)?;
                    let of_one = done.pop().ok_or(CoreError::Malformed)?;
                    let args = vec![call.clone()];
                    let (unknown, fresh) = self.name(cx, Kind::Atom, &args, call)?;
                    if fresh {
                        self.sized(unknown, &length, &of_one);
                    }
                    done.push(Linear::unknown(unknown));
                }
                Job::Succ => {
                    let inner = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(shifted(&inner, 1));
                }
                Job::Add => {
                    let right = done.pop().ok_or(CoreError::Malformed)?;
                    let left = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(left.add(&right));
                }
                Job::Sub(call, args) => {
                    let right = done.pop().ok_or(CoreError::Malformed)?;
                    let left = done.pop().ok_or(CoreError::Malformed)?;
                    let (unknown, fresh) = self.name(cx, Kind::Sub, &args, call)?;
                    if fresh {
                        self.truncated(unknown, &left, &right);
                    }
                    done.push(Linear::unknown(unknown));
                }
                Job::Half(call, args) => {
                    let inner = done.pop().ok_or(CoreError::Malformed)?;
                    let (unknown, fresh) = self.name(cx, Kind::Half, &args, call)?;
                    if fresh {
                        self.halved(unknown, &inner);
                    }
                    done.push(Linear::unknown(unknown));
                }
            }
        }
        done.pop().ok_or(CoreError::Malformed)
    }

    /// What `sub(a, b)` means: it is `a - b` when `a` is at least `b`, and
    /// zero otherwise (`lang.md` 3.1). Neither case is a fact on its own, so
    /// each one is a guard with what holds under it.
    fn truncated(&mut self, unknown: Unknown, left: &Linear, right: &Linear) {
        let difference = minus(left, right);
        let named = Linear::unknown(unknown);
        self.guarded.push(Guarded {
            guard: difference.clone(),
            then: vec![minus(&named, &difference), minus(&difference, &named)],
        });
        self.guarded.push(Guarded {
            guard: shifted(&minus(right, left), -1),
            then: vec![named.clone(), named.negate()],
        });
    }

    /// What the size `s` of an `Array(T, n)` is known to be, with `e` the size
    /// of `T`: above zero exactly when `n` and `e` are (`lang.md` 3.1). When
    /// `s >= 1`, then `n >= 1` and `e >= 1`. When `n >= 1`, then `s >= e`:
    /// an array of one cell or more is at least as large as one cell, so it
    /// has a size when its cell has one. Each is a guard with what holds
    /// under it, as the two cases of a `sub` are.
    fn sized(&mut self, unknown: Unknown, length: &Linear, of_one: &Linear) {
        let size = Linear::unknown(unknown);
        self.guarded.push(Guarded {
            guard: shifted(&size, -1),
            then: vec![shifted(length, -1), shifted(of_one, -1)],
        });
        self.guarded.push(Guarded {
            guard: shifted(length, -1),
            then: vec![minus(&size, of_one)],
        });
    }

    /// A term of type `Part` as a sum of unknowns with fractions as
    /// coefficients (`lang.md` 3.1). The walk is a stack, as the walk over a
    /// term of type `Nat` is.
    fn part_term(&mut self, cx: &mut Cx, value: &Value) -> Result<Mix, CoreError> {
        let mut jobs = vec![PartJob::Read(value.clone())];
        let mut done: Vec<Mix> = Vec::new();
        while let Some(job) = jobs.pop() {
            if jobs.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            match job {
                PartJob::Read(value) => match part_shape(cx, &self.builtins, &value)? {
                    PartShape::Literal(part) => done.push(Mix::constant(part)),
                    PartShape::Sum(left, right) => {
                        jobs.push(PartJob::Sum);
                        jobs.push(PartJob::Read(right));
                        jobs.push(PartJob::Read(left));
                    }
                    PartShape::Scaled(by, inner) => {
                        jobs.push(PartJob::Scale(by));
                        jobs.push(PartJob::Read(inner));
                    }
                    PartShape::Product(call, left, right) => {
                        // The two parts are compared and not read: the
                        // problem says nothing of what the product is of.
                        let args = vec![left, right];
                        let (unknown, _) = self.name(cx, Kind::Product, &args, call)?;
                        done.push(Mix::unknown(unknown));
                    }
                    PartShape::Atom(atom) => {
                        let args = vec![atom.clone()];
                        let (unknown, _) = self.name(cx, Kind::Part, &args, atom)?;
                        done.push(Mix::unknown(unknown));
                    }
                },
                PartJob::Sum => {
                    let right = done.pop().ok_or(CoreError::Malformed)?;
                    let left = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(left.add(&right));
                }
                PartJob::Scale(by) => {
                    let inner = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(inner.scale(&by));
                }
            }
        }
        done.pop().ok_or(CoreError::Malformed)
    }

    /// What `half(t)` means: `2h <= t <= 2h + 1` (`lang.md` 3.1). Both hold
    /// whatever `t` is, so neither needs a guard and `half` costs no case.
    fn halved(&mut self, unknown: Unknown, inner: &Linear) {
        let twice = Linear::unknown(unknown).scale(&BigUint::from(2u32));
        self.given_fact(minus(inner, &twice));
        self.given_fact(shifted(&minus(&twice, inner), 1));
    }

    /// The unknown for this value, and whether it is a new one. An atom, a
    /// `sub` or a `half` whose arguments are convertible to those of one
    /// already named is that same unknown (`lang.md` 3.1).
    fn name(
        &mut self,
        cx: &mut Cx,
        kind: Kind,
        args: &[Value],
        value: Value,
    ) -> Result<(Unknown, bool), CoreError> {
        for at in 0..self.named.len() {
            let Some(named) = self.named.get(at) else {
                break;
            };
            if named.kind != kind || named.args.len() != args.len() {
                continue;
            }
            let theirs = named.args.clone();
            let mut same = true;
            for (ours, theirs) in args.iter().zip(theirs.iter()) {
                if !self.convertible(cx, ours, theirs)? {
                    same = false;
                    break;
                }
            }
            if same {
                let bounded = kind == Kind::Atom && self.is_nat_call(cx, &value)?;
                if let Some(named) = self.named.get_mut(at) {
                    named.bounded |= bounded;
                }
                let at = u32::try_from(at).map_err(|_| CoreError::TooDeep)?;
                return Ok((Unknown(at), false));
            }
        }
        let at = u32::try_from(self.named.len()).map_err(|_| CoreError::TooDeep)?;
        let bounded = kind == Kind::Atom && self.is_nat_call(cx, &value)?;
        self.named.push(Named {
            kind,
            args: args.to_vec(),
            value,
            bounded,
        });
        Ok((Unknown(at), true))
    }

    /// True when the value is `nat(x)` of `machine.lus`, which is what carries
    /// the built-in bound of `lang.md` 3.1.
    ///
    /// The head is read in normal form, the very form that says two atoms are
    /// one unknown: a definition whose body is `nat(x)` is `nat(x)` and is
    /// bounded like it. `nat` is an axiom, so no unfolding loses it.
    fn is_nat_call(&self, cx: &Cx, value: &Value) -> Result<bool, CoreError> {
        let forced = force_at(cx, value.clone(), 0)?;
        Ok(match global_call(&forced) {
            Some((id, args)) => self.builtins.nat_of_u64 == Some(id) && args.len() == 1,
            None => false,
        })
    }

    /// Whether two values are the same with nothing solved (`lang.md` 3.1
    /// reads two convertible atoms as one unknown).
    ///
    /// A comparison that cannot be made is read as "not the same", which only
    /// splits one unknown in two: the problem then says less and is harder to
    /// refute, so a goal may be lost but none is invented. Running out of
    /// depth is still reported, because that is a term the checker refuses.
    fn convertible(&mut self, cx: &mut Cx, left: &Value, right: &Value) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: self.depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        match convert(cx, self.levels, at, left, right, &mut NoSolving) {
            Ok(answer) => Ok(answer.is_equal()),
            Err(CoreError::TooDeep) => Err(CoreError::TooDeep),
            Err(_) => Ok(false),
        }
    }

    /// What `lang.md` 3.1 lists under "Built in", stated in the order of the
    /// unknowns, in one pass.
    ///
    /// For an atom `nat(x)` it is `Lt(nat(x), pow2_64)`, which `machine.lus`
    /// states as the axiom `u64_bound`. `pow2_64` is `2^64`, so the fact is
    /// `nat(x) <= 2^64 - 1`, and that bound is the largest machine word.
    ///
    /// For a `Part` atom and for a product of two parts it is the strict fact
    /// `p > 0`: an unknown of the rational sort carries nothing, and a part is
    /// above zero.
    fn state_built_in(&mut self) -> Result<(), CoreError> {
        let mut stated: Vec<(Unknown, Kind)> = Vec::new();
        for (at, named) in self.named.iter().enumerate() {
            if named.kind.is_rational() || (named.kind == Kind::Atom && named.bounded) {
                stated.push((Unknown(count(at)?), named.kind));
            }
        }
        for (unknown, kind) in stated {
            if kind.is_rational() {
                self.strict.insert(count(self.facts.len())?);
                self.given_fact(Linear::unknown(unknown));
            } else {
                let largest = BigInt::from(u64::MAX);
                self.given_fact(Linear::new(largest, vec![(unknown, BigInt::from(-1))]));
            }
        }
        Ok(())
    }
}

// ---- reading one term -------------------------------------------------------

/// One step of the walk over a term of type `Nat`.
enum Job {
    /// Read this value and leave what it stands for.
    Read(Value),
    /// Take one term and add one.
    Succ,
    /// Take two terms and add them.
    Add,
    /// Take the two arguments of this `sub` call and name its result.
    Sub(Value, Vec<Value>),
    /// Take the argument of this `half` call and name its result.
    Half(Value, Vec<Value>),
    /// Take the size of a cell and the length of the array this `size` call
    /// is of, and name its result.
    Sized(Value),
}

/// One step of the walk over a term of type `Part`.
enum PartJob {
    /// Read this value and leave what it stands for.
    Read(Value),
    /// Take two terms and add them.
    Sum,
    /// Take one term and multiply it by this number.
    Scale(Rational),
}

/// What a term of type `Part` is, by the table of interpreted heads
/// (`lang.md` 3.1).
enum PartShape {
    /// A literal, `1` or `m/n`.
    Literal(Rational),
    /// `part_sum(p, q)`.
    Sum(Value, Value),
    /// `part_half(p)`, or `part_of` with a literal on one side: the other
    /// side times a number.
    Scaled(Rational, Value),
    /// `part_of(p, q)` of two parts that are not literals: the call, and its
    /// two arguments.
    Product(Value, Value, Value),
    /// Anything else, which is one unknown.
    Atom(Value),
}

/// Which row of the table a term of type `Part` falls in.
///
/// A literal is looked for with the term unfolded, since a name can hide
/// one, as for a term of type `Nat`. A call is read as it was written. The
/// functions of parts are declared and have no body, and evaluation computes
/// them on literals (`lang.md` 2.10), so a call that still stands has a side
/// that is no literal.
fn part_shape(cx: &Cx, builtins: &Builtins, value: &Value) -> Result<PartShape, CoreError> {
    let folded = force_at_with(cx, value.clone(), 0, Unfolding::No)?;
    if let Some(part) = part_literal(cx, &folded, 0)? {
        return Ok(PartShape::Literal(part));
    }
    if let Some((id, args)) = global_call(&folded) {
        if builtins.part_sum == Some(id)
            && let [left, right] = args.as_ref()
        {
            return Ok(PartShape::Sum(left.clone(), right.clone()));
        }
        if builtins.part_half == Some(id)
            && let [only] = args.as_ref()
        {
            let half =
                Rational::new(BigInt::from(1), BigInt::from(2)).ok_or(CoreError::Malformed)?;
            return Ok(PartShape::Scaled(half, only.clone()));
        }
        if builtins.part_of == Some(id)
            && let [left, right] = args.as_ref()
        {
            if let Some(by) = part_literal(cx, left, 0)? {
                return Ok(PartShape::Scaled(by, right.clone()));
            }
            if let Some(by) = part_literal(cx, right, 0)? {
                return Ok(PartShape::Scaled(by, left.clone()));
            }
            return Ok(PartShape::Product(
                folded.clone(),
                left.clone(),
                right.clone(),
            ));
        }
    }
    // The atom is kept as it was written, so that a counterexample shows the
    // name the source gave the part.
    Ok(PartShape::Atom(folded))
}

/// A term of type `Part` as it is being read: a constant and a coefficient
/// for each unknown, all fractions. No coefficient is zero.
#[derive(Clone, Debug)]
struct Mix {
    constant: Rational,
    terms: BTreeMap<Unknown, Rational>,
}

impl Mix {
    /// A number.
    fn constant(constant: Rational) -> Mix {
        Mix {
            constant,
            terms: BTreeMap::new(),
        }
    }

    /// One unknown.
    fn unknown(unknown: Unknown) -> Mix {
        Mix {
            constant: Rational::zero(),
            terms: BTreeMap::from([(unknown, Rational::one())]),
        }
    }

    /// `self + other`.
    fn add(&self, other: &Mix) -> Mix {
        let mut terms = self.terms.clone();
        for (unknown, coefficient) in &other.terms {
            let sum = terms.entry(*unknown).or_insert_with(Rational::zero);
            *sum = sum.add(coefficient);
        }
        terms.retain(|_, coefficient| !coefficient.is_zero());
        Mix {
            constant: self.constant.add(&other.constant),
            terms,
        }
    }

    /// `self * by`.
    fn scale(&self, by: &Rational) -> Mix {
        let mut terms: BTreeMap<Unknown, Rational> = self
            .terms
            .iter()
            .map(|(unknown, coefficient)| (*unknown, coefficient.times(by)))
            .collect();
        terms.retain(|_, coefficient| !coefficient.is_zero());
        Mix {
            constant: self.constant.times(by),
            terms,
        }
    }

    /// `self - other`.
    fn minus(&self, other: &Mix) -> Mix {
        self.add(&other.scale(&Rational::one().negate()))
    }

    /// The term brought to whole coefficients: multiplied by the least
    /// common multiple of the denominators of its coefficients and of its
    /// constant, and by nothing else (`lang.md` 3.1). The factor is above
    /// zero, so a fact keeps its direction and a difference stays one.
    fn whole(&self) -> Linear {
        let mut factor = self.constant.denominator().clone();
        for coefficient in self.terms.values() {
            let below = coefficient.denominator();
            factor = &factor / gcd(&factor, below) * below;
        }
        let times =
            |number: &Rational| number.numerator() * BigInt::from(&factor / number.denominator());
        Linear::new(
            times(&self.constant),
            self.terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, times(coefficient)))
                .collect(),
        )
    }
}

/// What a term of type `Nat` is, by the table of interpreted heads
/// (`lang.md` 3.1).
enum Shape {
    /// A closed number.
    Number(BigUint),
    /// `succ(t)`.
    Succ(Value),
    /// `add(a, b)`.
    Add(Value, Value),
    /// `sub(a, b)`, which truncates at zero.
    Sub(Value, Value),
    /// `half(t)`.
    Half(Value),
    /// `size(Array(T, n))`: the call, then `T` and `n`.
    Sized(Value, Value, Value),
    /// Anything else, which is one unknown.
    Atom(Value),
}

/// Which row of the table a term falls in.
///
/// The head is read as it was written first: `add`, `sub` and `half` are
/// definitions, so unfolding them would leave a `match` on a variable and the
/// rule would be lost. Only when no row fires is the term unfolded, because a
/// name can hide a number: `pow2_64` of `machine.lus` is a definition whose
/// body is the literal `2^64`.
fn shape_of(cx: &Cx, builtins: &Builtins, value: &Value) -> Result<Shape, CoreError> {
    let mut folded = force_at_with(cx, value.clone(), 0, Unfolding::No)?;
    // `nat_op(op, a, b)` of `machine.lus` is what an operation computes of
    // two numbers, and its `op` is written at each use, so it is the
    // function of `Nat` that `op` names (`lang.md` 2.11): `add(a, b)` for
    // `.Add`. An `op` that is not closed leaves it an atom.
    if let Value::Unfold(UnfoldHead::Global(id), _, work) = &folded
        && builtins.nat_op == Some(*id)
    {
        let named = force_at_with(cx, work.get(cx, 0)?, 0, Unfolding::No)?;
        if global_call(&named).is_some() {
            folded = named;
        }
    }
    if let Some(shape) = number_shape(builtins, &folded) {
        return Ok(shape);
    }
    if let Some((id, args)) = global_call(&folded) {
        if builtins.add == Some(id)
            && let [left, right] = args.as_ref()
        {
            return Ok(Shape::Add(left.clone(), right.clone()));
        }
        if builtins.sub == Some(id)
            && let [left, right] = args.as_ref()
        {
            return Ok(Shape::Sub(left.clone(), right.clone()));
        }
        if builtins.half == Some(id)
            && let [only] = args.as_ref()
        {
            return Ok(Shape::Half(only.clone()));
        }
        // The size of an array is an atom that two guarded facts speak of
        // (`lang.md` 3.1). The size of any other type is an atom and no more:
        // the layouts are not known here.
        if builtins.size == Some(id)
            && let [ty] = args.as_ref()
            && let Some(array) = builtins.array
            && let Value::Rigid(Head::Global(former), spine) = force_at(cx, ty.clone(), 0)?
            && former == array
            && let [Elim::App(parts)] = spine.as_slice()
            && let [elem, length] = parts.as_ref()
        {
            return Ok(Shape::Sized(folded.clone(), elem.clone(), length.clone()));
        }
    }
    if let Some(shape) = number_shape(builtins, &force_at(cx, folded.clone(), 0)?) {
        return Ok(shape);
    }
    // The atom is kept as it was written, so that whoever reports a
    // counterexample shows `length(items)` and not what it computes to.
    Ok(Shape::Atom(folded))
}

/// A closed number, `zero` or `succ` of something, and `None` for the rest.
///
/// With the builtins set, evaluation already turns `zero` and `succ` of a
/// closed number into a binary number (`lang.md` 2.11); the constructors are
/// read here as well, for a value that was built without going through it.
fn number_shape(builtins: &Builtins, value: &Value) -> Option<Shape> {
    match value {
        Value::Nat(number) => Some(Shape::Number(number.clone())),
        Value::Ctor(id, args) if builtins.zero == Some(*id) && args.is_empty() => {
            Some(Shape::Number(BigUint::ZERO))
        }
        Value::Ctor(id, args) if builtins.succ == Some(*id) => match args.as_ref() {
            [only] => Some(Shape::Succ(only.clone())),
            _ => None,
        },
        _ => None,
    }
}

/// True when this type is `Nat`. `Eq` at anything else is not read here:
/// `lang.md` 3.1 gives it to decided equality instead.
fn is_nat(cx: &Cx, builtins: &Builtins, ty: &Value) -> Result<bool, CoreError> {
    Ok(match force_at(cx, ty.clone(), 0)? {
        Value::TypeCon(id, args) => builtins.nat == Some(id) && args.is_empty(),
        _ => false,
    })
}

/// True when this type is `Part` of `memory.lus`, the type whose terms are
/// read as rationals above zero (`lang.md` 3.1).
pub fn is_part(cx: &Cx, builtins: &Builtins, ty: &Value) -> Result<bool, CoreError> {
    Ok(match force_at(cx, ty.clone(), 0)? {
        Value::Rigid(Head::Global(id), spine) => builtins.part == Some(id) && spine.is_empty(),
        _ => false,
    })
}

/// A global applied to its arguments, whether it has a body to unfold or not.
/// A global applied to nothing gives an empty list.
fn global_call(value: &Value) -> Option<(GlobalId, Args)> {
    let (id, spine) = match value {
        Value::Rigid(Head::Global(id), spine) => (*id, spine),
        Value::Unfold(UnfoldHead::Global(id), spine, _) => (*id, spine),
        _ => return None,
    };
    let args = match spine.as_slice() {
        [] => Args::from(Vec::new()),
        [Elim::App(args)] => Args::clone(args),
        // A projection or a `match` on the result is another term, and the
        // rule is about the call alone.
        _ => return None,
    };
    Some((id, args))
}

/// Why a type is not of a goal form, in a sentence that needs no name.
fn why_not(cx: &mut Cx, builtins: &Builtins, ty: &Value) -> Result<String, CoreError> {
    let folded = force_at_with(cx, ty.clone(), 0, Unfolding::No)?;
    let mut negated = false;
    let mut inner = ty.clone();
    if let Some((id, args)) = global_call(&folded)
        && builtins.not == Some(id)
        && let [only] = args.as_ref()
    {
        negated = true;
        inner = only.clone();
    }
    let forced = force_at(cx, inner, 0)?;
    let at_another_type = matches!(
        &forced,
        Value::TypeCon(id, args) if builtins.eq == Some(*id) && args.len() == 3
    );
    let forms = "`Le`, `Lt`, `Eq(Nat, ..)` or `Not` of one of those";
    Ok(match (negated, at_another_type) {
        (false, true) => "an `Eq` at a type that is not `Nat`".to_string(),
        (true, true) => "`Not` of an `Eq` at a type that is not `Nat`".to_string(),
        (false, false) => format!("not {forms}"),
        (true, false) => format!("`Not` of a proposition that is not {forms}"),
    })
}

// ---- linear terms -----------------------------------------------------------

/// `left - right`.
fn minus(left: &Linear, right: &Linear) -> Linear {
    left.add(&right.negate())
}

/// `term + by`.
fn shifted(term: &Linear, by: i64) -> Linear {
    term.add(&Linear::constant(BigInt::from(by)))
}

/// An index of the problem as a number.
fn count(index: usize) -> Result<u32, CoreError> {
    u32::try_from(index).map_err(|_| CoreError::TooDeep)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_under_hypotheses_of_no_goal_form_is_a_problem_of_no_fact() {
        // `Empty` states nothing of its own, and a hypothesis of no goal form
        // states nothing either (`lang.md` 3.1).
        let mut cx = Cx::default();
        let mut levels = LevelGraph::new();
        let hypotheses = [(TermId::new(0), Value::U64(1))];
        let translated = translate_empty(&mut cx, &mut levels, Lvl(0), &hypotheses);
        let Ok(translated) = translated else {
            panic!("the reading failed: {translated:?}");
        };
        assert_eq!(translated.problem.unknowns, 0);
        assert!(translated.problem.facts.is_empty());
        assert!(translated.problem.differ.is_empty());
        assert!(translated.facts.is_empty());
    }
}
