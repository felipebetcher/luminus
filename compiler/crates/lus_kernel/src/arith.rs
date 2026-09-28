//! The evidence of a decided hole (`lang.md` section 3). An arithmetic goal
//! is translated into a problem of 3.1 by the kernel's own translation, and
//! its certificate is run on the negation of the goal by the kernel's own
//! checker of certificates; the goal `Empty` has no negation, and its
//! certificate is run on the hypotheses alone. A `Lex` case owes what it
//! says (2.8), and a `NoSize` goal holds by the judgment of 3.3.

use std::collections::BTreeMap;

use lus_core::arith::certificate::{Certificate, EndAt, FactRef};
use lus_core::arith::linear::Linear;
use lus_core::ids::{DecidedId, Lvl, Origin, TypeConId};
use lus_core::store::{Evidence, LexCase};
use num_bigint::{BigInt, BigUint};

use crate::eval::{self, binder_type, binders, enter, eval, fresh, leave, open, whnf};
use crate::typing::{self, Context, Local};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, size};

/// Checks the evidence of the decided hole `id` against its goal, closed:
/// none is `Why::Unproved`, and evidence that does not prove the goal is
/// `Why::Evidence`. Both stand at `at`, the place of the hole.
///
/// The goal is closed, `function (locals) -> G` or `G`, and the hypotheses
/// are terms under the locals; `G` is what the evidence proves.
pub fn check_evidence(kernel: &mut Kernel, id: DecidedId, at: Origin) -> Result<(), Refusal> {
    check_evidence_at(kernel, &Context::new(), id, &[], at)
}

/// Checks the evidence of the decided hole `id` where it stands: applied to
/// `args` in `cx`. The first binders of the goal are the arguments, so the
/// goal and the hypotheses are read at the values of the site, and the
/// locals the site defines (what a `match` refined) are seen by `whnf`.
/// With no argument it is the check of the closed goal.
pub fn check_evidence_at(
    kernel: &mut Kernel,
    cx: &Context,
    id: DecidedId,
    args: &[Value],
    at: Origin,
) -> Result<(), Refusal> {
    let store = kernel.store;
    let Some(data) = store.decided(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let Some(certificate) = data.certificate else {
        return Err(kernel.refuse(at, Why::Unproved));
    };
    let Some(evidence) = store.evidence(certificate).cloned() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let goal = eval(kernel, &Env::new(), data.goal)?;
    let opened = open_goal(kernel, cx, &goal, args, at)?;
    // The hypotheses are terms under the locals of the site alone. Values
    // name variables by level, so a type read under those locals stands as
    // it is under the parameters opened after them: that is the weakening
    // past the parameters of a hole of function type (`lang.md` section 3).
    let mut hypotheses = Vec::new();
    for &term in store.terms(data.hypotheses) {
        hypotheses.push(typing::type_of(kernel, &opened.locals, term)?);
    }
    // The facts a `NoSize` goal may read: the hypotheses, and the erased
    // locals of the goal (`lang.md` 3.3).
    let mut known = hypotheses.clone();
    known.extend(opened.erased);
    let scope = Scope {
        depth: opened.cx.depth(),
        cx: opened.cx.clone(),
        hypotheses,
        known,
        at,
    };
    prove(kernel, &scope, &opened.conclusion, &evidence)
}

/// What every goal of one hole is proved under.
struct Scope {
    /// How many locals the goal stands under.
    depth: Lvl,
    /// Those locals, which the size judgment reads the classes of.
    cx: Context,
    /// The type of each hypothesis, in the order the certificate numbers
    /// them.
    hypotheses: Vec<Value>,
    /// The facts that say a type has no size.
    known: Vec<Value>,
    /// The place of the hole, where a refusal stands.
    at: Origin,
}

/// A goal opened under its locals.
struct Opened {
    /// The context of the site with every binder the goal opened after it:
    /// the locals, then the parameters of a hole of function type.
    cx: Context,
    /// The context of the site with the locals alone, the first binders of
    /// the goal. The hypotheses are terms under exactly those.
    locals: Context,
    /// The types of the locals of the goal that are erased.
    erased: Vec<Value>,
    /// What the evidence proves.
    conclusion: Value,
}

/// The locals of a goal and the proposition under them. A hole whose type is
/// a function type to a goal form is decided under its parameters too
/// (`lang.md` section 3), so every function type is opened, but a `Not`,
/// which is a function type to a type with no constructor, stays whole. The
/// first binders are defined to `args`, the values the site gives them; the
/// others are variables.
fn open_goal(
    kernel: &mut Kernel,
    site: &Context,
    goal: &Value,
    args: &[Value],
    at: Origin,
) -> Result<Opened, Refusal> {
    let mut inner = site.erased();
    let mut locals: Option<Context> = None;
    let mut erased = Vec::new();
    let mut conclusion = goal.clone();
    let mut given = Some(args).filter(|args| !args.is_empty());
    loop {
        if given.is_none() && is_not(kernel, &conclusion) {
            break;
        }
        let normal = whnf(kernel, &conclusion)?;
        let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
            if given.is_some() {
                return Err(kernel.refuse(at, Why::Arity));
            }
            conclusion = normal;
            break;
        };
        if given.is_none() && negation(kernel, &normal)?.is_some() {
            conclusion = normal;
            break;
        }
        let list = binders(kernel, telescope, at)?;
        let defining = given.is_some();
        let vars = match given.take() {
            Some(args) if args.len() == list.len() => args.to_vec(),
            Some(_) => return Err(kernel.refuse(at, Why::Arity)),
            None => fresh(inner.depth(), list.len()),
        };
        for (number, binder) in list.iter().enumerate() {
            let before = vars.get(..number).unwrap_or(&[]);
            let ty = binder_type(kernel, telescope, binder, before)?;
            if size::is_erased(kernel, &inner, binder, &ty)? {
                erased.push(ty.clone());
            }
            let definition = defining.then(|| vars.get(number).cloned()).flatten();
            inner = inner.push(Local { ty, definition });
        }
        // The first list of binders is the locals of the hole; any list
        // after it is the parameters of a goal of function type.
        if locals.is_none() {
            locals = Some(inner.clone());
        }
        conclusion = open(kernel, closure, &vars, at)?;
    }
    let locals = locals.unwrap_or_else(|| inner.clone());
    Ok(Opened {
        cx: inner,
        locals,
        erased,
        conclusion,
    })
}

/// The premise `P` when `ty` is a function type from `P` to a type with no
/// constructor, which is what `Not(P)` computes to.
fn negation(kernel: &mut Kernel, ty: &Value) -> Result<Option<Value>, Refusal> {
    let ValueKind::Pi(telescope, closure, _) = ty.kind() else {
        return Ok(None);
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let [binder] = list.as_slice() else {
        return Ok(None);
    };
    let premise = binder_type(kernel, telescope, binder, &[])?;
    let proof = kernel.cache.placeholders(1);
    let result = open(kernel, closure, &fresh(proof, 1), Origin::CHECKER)?;
    let empty = is_empty(kernel, &result)?;
    Ok(empty.then_some(premise))
}

/// True when `ty` is `Empty` of the prelude, the goal that says the
/// hypotheses contradict each other (`lang.md` 3.1). Another type with no
/// constructor is not that goal.
fn is_empty(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let normal = whnf(kernel, ty)?;
    let ValueKind::TypeCon(id, args) = normal.kind() else {
        return Ok(false);
    };
    if !args.is_empty() {
        return Ok(false);
    }
    let id = *id;
    Ok(prelude_empty(kernel)? == Some(id))
}

/// `Empty` of the prelude. The checker names `Not` of the prelude, and
/// `Not(P)` is the function type from `P` to `Empty` (`lang.md` 3.1), so
/// `Empty` is read off it. `None` with no `Not`, or when `Not(P)` is not a
/// function type to a type with no constructor.
fn prelude_empty(kernel: &mut Kernel) -> Result<Option<TypeConId>, Refusal> {
    let Some(not) = kernel.signature.builtins().not else {
        return Ok(None);
    };
    let premise = Value::var(kernel.cache.placeholders(1));
    let applied = eval::apply(
        kernel,
        &Value::new(ValueKind::Global(not, Vec::new())),
        vec![premise],
        Origin::CHECKER,
    )?;
    let normal = whnf(kernel, &applied)?;
    let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
        return Ok(None);
    };
    if binders(kernel, telescope, Origin::CHECKER)?.len() != 1 {
        return Ok(None);
    }
    let proof = kernel.cache.placeholders(1);
    let result = open(kernel, closure, &fresh(proof, 1), Origin::CHECKER)?;
    let result = whnf(kernel, &result)?;
    Ok(match result.kind() {
        ValueKind::TypeCon(id, args)
            if args.is_empty()
                && kernel
                    .signature
                    .type_con(*id)
                    .is_some_and(|decl| decl.ctors.is_empty()) =>
        {
            Some(*id)
        }
        _ => None,
    })
}

/// True when `value` is a call of `Not` of the prelude.
fn is_not(kernel: &Kernel, value: &Value) -> bool {
    let not = kernel.signature.builtins().not;
    matches!(value.kind(), ValueKind::Global(id, spine) if Some(*id) == not && spine.len() == 1)
}

/// Checks that `evidence` proves `goal`.
fn prove(
    kernel: &mut Kernel,
    scope: &Scope,
    goal: &Value,
    evidence: &Evidence,
) -> Result<(), Refusal> {
    enter(kernel, scope.at)?;
    let proved = prove_goal(kernel, scope, goal, evidence);
    leave(kernel);
    proved
}

fn prove_goal(
    kernel: &mut Kernel,
    scope: &Scope,
    goal: &Value,
    evidence: &Evidence,
) -> Result<(), Refusal> {
    let refused = kernel.refuse(scope.at, Why::Evidence);
    match evidence {
        Evidence::Arithmetic(certificate) => {
            let Some(problem) = translate(kernel, scope, goal)? else {
                return Err(refused);
            };
            match refutes(&problem, certificate) {
                Checked::Refuted => Ok(()),
                Checked::Wrong => Err(refused),
                Checked::TooDeep => Err(kernel.refuse(scope.at, Why::Limit)),
            }
        }
        Evidence::Lex(case) => prove_lex(kernel, scope, goal, case),
        Evidence::NoSize => {
            let Some(of) = size::no_size_of(kernel, goal)? else {
                return Err(refused);
            };
            if size::no_size(kernel, &scope.cx, &of, &scope.known)? {
                Ok(())
            } else {
                Err(refused)
            }
        }
    }
}

/// A `Lex(A, B, less_a, less_b, small, big)` goal: `lex_first` owes
/// `less_a(small.first, big.first)`, and `lex_second` owes
/// `Eq(A, small.first, big.first)` and `less_b(small.second, big.second)`
/// (`lang.md` 2.8). What a case owes may be a `Lex` again.
fn prove_lex(
    kernel: &mut Kernel,
    scope: &Scope,
    goal: &Value,
    case: &LexCase,
) -> Result<(), Refusal> {
    let at = scope.at;
    let builtins = *kernel.signature.builtins();
    let goal = whnf(kernel, goal)?;
    let args = match goal.kind() {
        ValueKind::TypeCon(id, args) if Some(*id) == builtins.lex => args.clone(),
        _ => return Err(kernel.refuse(at, Why::Evidence)),
    };
    let [a, _, less_a, less_b, small, big] = args.as_slice() else {
        return Err(kernel.refuse(at, Why::Evidence));
    };
    let small = whnf(kernel, small)?;
    let big = whnf(kernel, big)?;
    let small_first = eval::project(kernel, &small, 0, at)?;
    let big_first = eval::project(kernel, &big, 0, at)?;
    match case {
        LexCase::First(evidence) => {
            let owed = eval::apply(kernel, less_a, vec![small_first, big_first], at)?;
            prove(kernel, scope, &owed, evidence)
        }
        LexCase::Second { same, smaller } => {
            let Some(eq) = builtins.eq else {
                return Err(kernel.refuse(at, Why::Evidence));
            };
            let equal = Value::new(ValueKind::TypeCon(
                eq,
                vec![a.clone(), small_first, big_first],
            ));
            prove(kernel, scope, &equal, &Evidence::Arithmetic(same.clone()))?;
            let small_second = eval::project(kernel, &small, 1, at)?;
            let big_second = eval::project(kernel, &big, 1, at)?;
            let owed = eval::apply(kernel, less_b, vec![small_second, big_second], at)?;
            prove(kernel, scope, &owed, smaller)
        }
    }
}

// ---- linear terms -----------------------------------------------------------------

/// A constant plus a sum of coefficients times unknowns, with no zero
/// coefficient. As a fact it means `constant + terms >= 0`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
struct Lin {
    constant: BigInt,
    terms: BTreeMap<u32, BigInt>,
}

impl Lin {
    fn constant(value: BigInt) -> Lin {
        Lin {
            constant: value,
            terms: BTreeMap::new(),
        }
    }

    fn unknown(unknown: u32) -> Lin {
        Lin {
            constant: BigInt::ZERO,
            terms: BTreeMap::from([(unknown, BigInt::from(1u32))]),
        }
    }

    fn plus(&self, other: &Lin) -> Lin {
        let mut sum = self.clone();
        sum.constant += &other.constant;
        for (unknown, coefficient) in &other.terms {
            let entry = sum.terms.entry(*unknown).or_insert(BigInt::ZERO);
            *entry += coefficient;
            if *entry == BigInt::ZERO {
                sum.terms.remove(unknown);
            }
        }
        sum
    }

    fn times(&self, by: &BigInt) -> Lin {
        if *by == BigInt::ZERO {
            return Lin::default();
        }
        Lin {
            constant: &self.constant * by,
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, coefficient * by))
                .collect(),
        }
    }

    fn minus(&self, other: &Lin) -> Lin {
        self.plus(&other.times(&BigInt::from(-1)))
    }

    fn shifted(&self, by: i64) -> Lin {
        self.plus(&Lin::constant(BigInt::from(by)))
    }

    /// The term a certificate writes, when it is in normal form over the
    /// unknowns of a problem of `unknowns` unknowns: sorted, each unknown
    /// once, no zero coefficient.
    fn of(linear: &Linear, unknowns: u32) -> Option<Lin> {
        let mut terms = BTreeMap::new();
        let mut last: Option<u32> = None;
        for (unknown, coefficient) in &linear.terms {
            let number = unknown.0;
            if number >= unknowns
                || last.is_some_and(|last| number <= last)
                || *coefficient == BigInt::ZERO
            {
                return None;
            }
            last = Some(number);
            terms.insert(number, coefficient.clone());
        }
        Some(Lin {
            constant: linear.constant.clone(),
            terms,
        })
    }
}

// ---- problems -----------------------------------------------------------------

/// Facts that hold only when a guard does.
#[derive(Clone, Debug)]
struct Guarded {
    guard: Lin,
    then: Vec<Lin>,
}

/// The hypotheses of a hole and the negation of its goal, over unknown
/// natural numbers (`lang.md` 3.1).
#[derive(Clone, Debug, Default)]
struct Problem {
    unknowns: u32,
    /// Each means `t >= 0`.
    facts: Vec<Lin>,
    /// Each means `t != 0`.
    differ: Vec<Lin>,
    guarded: Vec<Guarded>,
}

/// A proposition of the fragment, over values of type `Nat`.
enum Prop {
    /// `Le(a, b)`: `b - a >= 0`.
    Le(Value, Value),
    /// `Eq(Nat, a, b)`.
    Eq(Value, Value),
    /// `Not` of one of those.
    Not(Box<Prop>),
}

/// What each unknown of a problem stands for.
enum Kind {
    /// A value the fragment does not interpret, compared by conversion.
    Atom(Value),
    /// `sub(a, b)`, truncated.
    Sub(Value, Value),
    /// `half(t)`.
    Half(Value),
}

/// The problem of a goal under the hypotheses of a hole, as the translation
/// builds it.
///
/// A certificate names facts and unknowns by number, so the order is part
/// of what it means. The hypotheses come first, in order, each as the facts
/// it states, and the negated goal after them. An unknown is numbered when it
/// is first met, reading left to right; the two facts of a `half` are stated
/// when it is met, before the fact that met it, and the two guarded facts of
/// a `sub` go to `guarded` then. The bound of each atom whose normal form is
/// `nat(x)` comes after every other fact, in the order the atoms were met,
/// even when the bound was learned later, on a merge. `Eq(a, b)` is
/// `a - b >= 0` and then `b - a >= 0`.
struct Translation {
    problem: Problem,
    kinds: Vec<Kind>,
    /// The unknowns that are atoms `nat(x)`, each once.
    bounded: Vec<u32>,
    depth: Lvl,
}

/// The problem of `goal` under the hypotheses of `scope`, or `None` when the
/// goal is not of the fragment. A hypothesis that is not of the fragment
/// states nothing. The goal `Empty` has nothing to negate: its problem is the
/// hypotheses alone, and a certificate of it refutes them (`lang.md` 3.1).
fn translate(kernel: &mut Kernel, scope: &Scope, goal: &Value) -> Result<Option<Problem>, Refusal> {
    let mut work = Translation {
        problem: Problem::default(),
        kinds: Vec::new(),
        bounded: Vec::new(),
        depth: scope.depth,
    };
    for hypothesis in &scope.hypotheses {
        if let Some(prop) = proposition(kernel, hypothesis)? {
            work.state(kernel, &prop)?;
        }
    }
    if !is_empty(kernel, goal)? {
        let Some(prop) = proposition(kernel, goal)? else {
            return Ok(None);
        };
        let negated = match prop {
            Prop::Not(inner) => *inner,
            other => Prop::Not(Box::new(other)),
        };
        work.state(kernel, &negated)?;
    }
    let top = (BigInt::from(1u32) << 64u32) - 1u32;
    // Unknowns are numbered as the atoms are met, so their order is the
    // order the atoms were met.
    work.bounded.sort_unstable();
    for &unknown in &work.bounded {
        let bound = Lin::constant(top.clone()).minus(&Lin::unknown(unknown));
        work.problem.facts.push(bound);
    }
    work.problem.unknowns = u32::try_from(work.kinds.len()).unwrap_or(u32::MAX);
    Ok(Some(work.problem))
}

/// Reads a type as a proposition of the fragment: `Le`, `Lt`, `Eq` at
/// `Nat`, and `Not` of one of those. An `Eq` at another type, and its `Not`,
/// state no fact: the atoms they identify reach the hole as hypotheses
/// `Eq(Nat, nat(a), nat(b))` with their proofs (`lang.md` 3.1, 3.2).
fn proposition(kernel: &mut Kernel, ty: &Value) -> Result<Option<Prop>, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = read_proposition(kernel, ty);
    leave(kernel);
    found
}

fn read_proposition(kernel: &mut Kernel, ty: &Value) -> Result<Option<Prop>, Refusal> {
    let builtins = *kernel.signature.builtins();
    if is_not(kernel, ty)
        && let ValueKind::Global(_, spine) = ty.kind()
        && let [Elim::App(args)] = spine.as_slice()
        && let [inner] = args.as_slice()
    {
        return Ok(match proposition(kernel, inner)? {
            Some(Prop::Not(_)) | None => None,
            Some(prop) => Some(Prop::Not(Box::new(prop))),
        });
    }
    let normal = whnf(kernel, ty)?;
    let prop = match normal.kind() {
        // `Lt(a, b)` computes to `Le(succ(a), b)`.
        ValueKind::TypeCon(id, args) if Some(*id) == builtins.le => match args.as_slice() {
            [a, b] => Some(Prop::Le(a.clone(), b.clone())),
            _ => None,
        },
        ValueKind::TypeCon(id, args) if Some(*id) == builtins.eq => match args.as_slice() {
            [of, a, b] => {
                let of = whnf(kernel, of)?;
                match of.kind() {
                    ValueKind::TypeCon(nat, _) if Some(*nat) == builtins.nat => {
                        Some(Prop::Eq(a.clone(), b.clone()))
                    }
                    _ => None,
                }
            }
            _ => None,
        },
        // `Not(P)` computes to a function from `P` to a type with no
        // constructor.
        ValueKind::Pi(..) => match negation(kernel, &normal)? {
            Some(premise) => match proposition(kernel, &premise)? {
                Some(Prop::Not(_)) | None => None,
                Some(prop) => Some(Prop::Not(Box::new(prop))),
            },
            None => None,
        },
        _ => None,
    };
    Ok(prop)
}

impl Translation {
    /// States a proposition as facts: `Le(a, b)` is `b - a >= 0`, `Eq` is
    /// two of those, `Not(Le(a, b))` is `a - b - 1 >= 0`, and `Not(Eq(a, b))`
    /// is `a - b != 0`.
    fn state(&mut self, kernel: &mut Kernel, prop: &Prop) -> Result<(), Refusal> {
        match prop {
            Prop::Le(a, b) => {
                let (a, b) = (self.term(kernel, a)?, self.term(kernel, b)?);
                self.problem.facts.push(b.minus(&a));
            }
            Prop::Eq(a, b) => {
                let (a, b) = (self.term(kernel, a)?, self.term(kernel, b)?);
                self.problem.facts.push(a.minus(&b));
                self.problem.facts.push(b.minus(&a));
            }
            Prop::Not(inner) => match inner.as_ref() {
                Prop::Le(a, b) => {
                    let (a, b) = (self.term(kernel, a)?, self.term(kernel, b)?);
                    self.problem.facts.push(a.minus(&b).shifted(-1));
                }
                Prop::Eq(a, b) => {
                    let (a, b) = (self.term(kernel, a)?, self.term(kernel, b)?);
                    self.problem.differ.push(a.minus(&b));
                }
                Prop::Not(_) => {}
            },
        }
        Ok(())
    }

    /// A value of type `Nat` as a linear term: literals, `zero`, `succ`,
    /// `add`, `sub`, `half` and `nat` of a `u64` literal are read; anything
    /// else is an atom (`lang.md` 3.1).
    fn term(&mut self, kernel: &mut Kernel, value: &Value) -> Result<Lin, Refusal> {
        enter(kernel, Origin::CHECKER)?;
        let found = self.read_term(kernel, value);
        leave(kernel);
        found
    }

    fn read_term(&mut self, kernel: &mut Kernel, value: &Value) -> Result<Lin, Refusal> {
        let builtins = *kernel.signature.builtins();
        match value.kind() {
            ValueKind::Nat(number) => return Ok(Lin::constant(BigInt::from(number.clone()))),
            ValueKind::Ctor(id, args) if Some(*id) == builtins.succ => {
                if let [pred] = args.as_slice() {
                    return Ok(self.term(kernel, pred)?.shifted(1));
                }
            }
            ValueKind::Ctor(id, args) if Some(*id) == builtins.zero && args.is_empty() => {
                return Ok(Lin::default());
            }
            ValueKind::Global(id, spine) => {
                if let [Elim::App(args)] = spine.as_slice() {
                    let id = Some(*id);
                    match args.as_slice() {
                        [a, b] if id == builtins.add => {
                            let a = self.term(kernel, a)?;
                            let b = self.term(kernel, b)?;
                            return Ok(a.plus(&b));
                        }
                        [a, b] if id == builtins.sub => return self.sub(kernel, a, b),
                        [of] if id == builtins.half => return self.half(kernel, of),
                        [machine] if id == builtins.nat_of_u64 => {
                            let machine = whnf(kernel, machine)?;
                            if let ValueKind::U64(number) = machine.kind() {
                                return Ok(Lin::constant(BigInt::from(*number)));
                            }
                            return self.atom(kernel, value, true);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        // What computes to a literal or to `succ` is read as that; anything
        // else stays the atom it is written as.
        let normal = whnf(kernel, value)?;
        match normal.kind() {
            ValueKind::Nat(_) => self.term(kernel, &normal),
            ValueKind::Ctor(id, _) if Some(*id) == builtins.succ || Some(*id) == builtins.zero => {
                self.term(kernel, &normal)
            }
            _ => self.atom(kernel, value, false),
        }
    }

    /// The unknown of an atom: the one of an earlier atom it converts with, or
    /// a new one. An atom whose normal form is `nat(x)` has
    /// `2^64 - 1 - nat(x) >= 0` (`lang.md` 3.1, "Built in"), whatever
    /// spelling it was met under first: `len_nat(x)`, whose body is
    /// `nat(x)`, is bounded when it is created, and an atom met first under
    /// a spelling not seen to be `nat(..)` is bounded when a `nat(x)` merges
    /// into it.
    fn atom(&mut self, kernel: &mut Kernel, value: &Value, bounded: bool) -> Result<Lin, Refusal> {
        let bounded = bounded || self.is_machine_number(kernel, value)?;
        let mut found = None;
        for (number, kind) in self.kinds.iter().enumerate() {
            if let Kind::Atom(earlier) = kind
                && crate::conv::conv(kernel, self.depth, earlier, value)?
            {
                found = Some(unknown_number(number));
                break;
            }
        }
        let unknown = match found {
            Some(unknown) => unknown,
            None => self.fresh(Kind::Atom(value.clone())),
        };
        if bounded && !self.bounded.contains(&unknown) {
            self.bounded.push(unknown);
        }
        Ok(Lin::unknown(unknown))
    }

    /// True when `value` computes to `nat(x)` of `machine.lus`.
    fn is_machine_number(&self, kernel: &mut Kernel, value: &Value) -> Result<bool, Refusal> {
        let Some(nat_of_u64) = kernel.signature.builtins().nat_of_u64 else {
            return Ok(false);
        };
        let normal = whnf(kernel, value)?;
        Ok(matches!(
            normal.kind(),
            ValueKind::Global(id, spine)
                if *id == nat_of_u64 && matches!(spine.as_slice(), [Elim::App(args)] if args.len() == 1)
        ))
    }

    /// `sub(a, b)`: an unknown `d` with `d = a - b` when `a - b >= 0`, and
    /// `d = 0` when `b - a - 1 >= 0`. A `sub` of arguments convertible with an
    /// earlier one is that one's unknown.
    ///
    /// The arguments are read first, so the unknowns they hold are numbered
    /// even when the `sub` is an earlier one.
    fn sub(&mut self, kernel: &mut Kernel, a: &Value, b: &Value) -> Result<Lin, Refusal> {
        let left = self.term(kernel, a)?;
        let right = self.term(kernel, b)?;
        for (number, kind) in self.kinds.iter().enumerate() {
            if let Kind::Sub(first, second) = kind
                && crate::conv::conv(kernel, self.depth, first, a)?
                && crate::conv::conv(kernel, self.depth, second, b)?
            {
                return Ok(Lin::unknown(unknown_number(number)));
            }
        }
        let unknown = self.fresh(Kind::Sub(a.clone(), b.clone()));
        let d = Lin::unknown(unknown);
        let difference = left.minus(&right);
        self.problem.guarded.push(Guarded {
            guard: difference.clone(),
            then: vec![d.minus(&difference), difference.minus(&d)],
        });
        self.problem.guarded.push(Guarded {
            guard: right.minus(&left).shifted(-1),
            then: vec![d.clone(), Lin::default().minus(&d)],
        });
        Ok(d)
    }

    /// `half(t)`: an unknown `h` with `t - 2h >= 0` and `2h + 1 - t >= 0`. A
    /// `half` of an argument convertible with an earlier one is that one's
    /// unknown, and the argument is read first, as for `sub`.
    fn half(&mut self, kernel: &mut Kernel, of: &Value) -> Result<Lin, Refusal> {
        let whole = self.term(kernel, of)?;
        for (number, kind) in self.kinds.iter().enumerate() {
            if let Kind::Half(earlier) = kind
                && crate::conv::conv(kernel, self.depth, earlier, of)?
            {
                return Ok(Lin::unknown(unknown_number(number)));
            }
        }
        let unknown = self.fresh(Kind::Half(of.clone()));
        let twice = Lin::unknown(unknown).times(&BigInt::from(2u32));
        self.problem.facts.push(whole.minus(&twice));
        self.problem.facts.push(twice.minus(&whole).shifted(1));
        Ok(Lin::unknown(unknown))
    }

    fn fresh(&mut self, kind: Kind) -> u32 {
        let number = unknown_number(self.kinds.len());
        self.kinds.push(kind);
        number
    }
}

fn unknown_number(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

// ---- the certificate ------------------------------------------------------------

/// How deep a certificate may nest. It is the depth the core itself allows a
/// term.
const MAX_CERTIFICATE_DEPTH: usize = eval::MAX_DEPTH as usize;

/// What reading a certificate against a problem ends with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Checked {
    /// Every branch ends at a fact that cannot hold.
    Refuted,
    /// A step is not sound, or a branch does not end where it says.
    Wrong,
    /// The certificate nests deeper than the kernel reads.
    TooDeep,
}

/// Runs `certificate` on `problem`: every branch has to end at a fact that
/// cannot hold (`lang.md` 3.1). Each step makes a fact from facts in hand:
/// `Add` sums facts times natural numbers; `Divide` divides a fact by a
/// common factor of its coefficients and rounds the constant down; `Split`
/// cuts on `t <= at` or `t >= at + 1`; `Use` takes the facts of a guarded
/// fact whose guard is in hand; `End` closes a branch at a constant below
/// zero, or at a term a `differ` says is not zero and two facts pin to zero.
/// The walk keeps its own stack.
fn refutes(problem: &Problem, certificate: &Certificate) -> Checked {
    let mut stack: Vec<(&Certificate, Vec<Lin>, usize)> = vec![(certificate, Vec::new(), 0)];
    while let Some((step, mut derived, depth)) = stack.pop() {
        if depth > MAX_CERTIFICATE_DEPTH {
            return Checked::TooDeep;
        }
        let fact = |derived: &[Lin], reference: &FactRef| -> Option<Lin> {
            match reference {
                FactRef::Problem(index) => problem.facts.get(*index as usize).cloned(),
                FactRef::NonNegative(unknown) => {
                    (unknown.0 < problem.unknowns).then(|| Lin::unknown(unknown.0))
                }
                FactRef::Derived(index) => derived.get(*index as usize).cloned(),
            }
        };
        match step {
            Certificate::Add { parts, then } => {
                let mut sum = Lin::default();
                for (reference, by) in parts {
                    let Some(part) = fact(&derived, reference) else {
                        return Checked::Wrong;
                    };
                    sum = sum.plus(&part.times(&BigInt::from(by.clone())));
                }
                derived.push(sum);
                stack.push((then, derived, depth + 1));
            }
            Certificate::Divide {
                fact: reference,
                by,
                then,
            } => {
                let Some(part) = fact(&derived, reference) else {
                    return Checked::Wrong;
                };
                let Some(divided) = divide(&part, by) else {
                    return Checked::Wrong;
                };
                derived.push(divided);
                stack.push((then, derived, depth + 1));
            }
            Certificate::Split {
                term,
                at,
                low,
                high,
            } => {
                let Some(term) = Lin::of(term, problem.unknowns) else {
                    return Checked::Wrong;
                };
                let at = Lin::constant(at.clone());
                let mut below = derived.clone();
                below.push(at.minus(&term));
                let mut above = derived;
                above.push(term.minus(&at).shifted(-1));
                stack.push((high, above, depth + 1));
                stack.push((low, below, depth + 1));
            }
            Certificate::Use {
                guarded,
                guard,
                then,
            } => {
                let Some(statement) = problem.guarded.get(*guarded as usize) else {
                    return Checked::Wrong;
                };
                let Some(in_hand) = fact(&derived, guard) else {
                    return Checked::Wrong;
                };
                if in_hand != statement.guard {
                    return Checked::Wrong;
                }
                derived.extend(statement.then.iter().cloned());
                stack.push((then, derived, depth + 1));
            }
            Certificate::End(EndAt::Negative(reference)) => {
                let Some(last) = fact(&derived, reference) else {
                    return Checked::Wrong;
                };
                if !last.terms.is_empty() || last.constant >= BigInt::ZERO {
                    return Checked::Wrong;
                }
            }
            Certificate::End(EndAt::Differ { differ, up, down }) => {
                let Some(term) = problem.differ.get(*differ as usize) else {
                    return Checked::Wrong;
                };
                let (Some(up), Some(down)) = (fact(&derived, up), fact(&derived, down)) else {
                    return Checked::Wrong;
                };
                let negated = Lin::default().minus(term);
                if up != *term || down != negated {
                    return Checked::Wrong;
                }
            }
        }
    }
    Checked::Refuted
}

/// `fact` divided by `by`, when `by` is above zero and divides every
/// coefficient; the constant is divided and rounded down, since the sum of
/// the divided terms is a whole number.
fn divide(fact: &Lin, by: &BigUint) -> Option<Lin> {
    if *by == BigUint::ZERO {
        return None;
    }
    let by = BigInt::from(by.clone());
    let mut terms = BTreeMap::new();
    for (unknown, coefficient) in &fact.terms {
        if coefficient % &by != BigInt::ZERO {
            return None;
        }
        terms.insert(*unknown, coefficient / &by);
    }
    Some(Lin {
        constant: floor_div(&fact.constant, &by),
        terms,
    })
}

/// `value / by` rounded toward minus infinity, for `by` above zero.
fn floor_div(value: &BigInt, by: &BigInt) -> BigInt {
    let quotient = value / by;
    if value % by < BigInt::ZERO {
        quotient - 1u32
    } else {
        quotient
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_core::arith::linear::Unknown;

    fn lin(constant: i64, terms: &[(u32, i64)]) -> Lin {
        Lin {
            constant: BigInt::from(constant),
            terms: terms
                .iter()
                .map(|&(unknown, coefficient)| (unknown, BigInt::from(coefficient)))
                .collect(),
        }
    }

    fn linear(constant: i64, terms: &[(u32, i64)]) -> Linear {
        Linear {
            constant: BigInt::from(constant),
            terms: terms
                .iter()
                .map(|&(unknown, coefficient)| (Unknown(unknown), BigInt::from(coefficient)))
                .collect(),
        }
    }

    fn one() -> BigUint {
        BigUint::from(1u32)
    }

    #[test]
    fn a_chain_of_two_facts_refutes_its_negation() {
        // a <= b, b <= c, and the negation of a <= c: a - c - 1 >= 0.
        let problem = Problem {
            unknowns: 3,
            facts: vec![
                lin(0, &[(0, -1), (1, 1)]),
                lin(0, &[(1, -1), (2, 1)]),
                lin(-1, &[(0, 1), (2, -1)]),
            ],
            ..Problem::default()
        };
        let certificate = Certificate::Add {
            parts: vec![
                (FactRef::Problem(0), one()),
                (FactRef::Problem(1), one()),
                (FactRef::Problem(2), one()),
            ],
            then: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
        };
        assert_eq!(refutes(&problem, &certificate), Checked::Refuted);
        let short = Certificate::Add {
            parts: vec![(FactRef::Problem(0), one()), (FactRef::Problem(2), one())],
            then: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
        };
        assert_eq!(refutes(&problem, &short), Checked::Wrong);
    }

    #[test]
    fn an_odd_number_is_not_twice_another() {
        // 2x = 2y + 1: 2x - 2y - 1 >= 0 and 2y + 1 - 2x >= 0.
        let problem = Problem {
            unknowns: 2,
            facts: vec![lin(-1, &[(0, 2), (1, -2)]), lin(1, &[(0, -2), (1, 2)])],
            ..Problem::default()
        };
        // Dividing the first by 2 gives x - y - 1 >= 0, the second y - x >= 0.
        let certificate = Certificate::Divide {
            fact: FactRef::Problem(0),
            by: BigUint::from(2u32),
            then: Box::new(Certificate::Divide {
                fact: FactRef::Problem(1),
                by: BigUint::from(2u32),
                then: Box::new(Certificate::Add {
                    parts: vec![(FactRef::Derived(0), one()), (FactRef::Derived(1), one())],
                    then: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(2)))),
                }),
            }),
        };
        assert_eq!(refutes(&problem, &certificate), Checked::Refuted);
        let not_a_factor = Certificate::Divide {
            fact: FactRef::Problem(0),
            by: BigUint::from(3u32),
            then: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
        };
        assert_eq!(refutes(&problem, &not_a_factor), Checked::Wrong);
    }

    #[test]
    fn a_split_needs_both_sides_to_end() {
        // x >= 0 only: splitting at 0 ends neither side.
        let problem = Problem {
            unknowns: 1,
            facts: vec![lin(-1, &[])],
            ..Problem::default()
        };
        let ends = Certificate::Split {
            term: linear(0, &[(0, 1)]),
            at: BigInt::ZERO,
            low: Box::new(Certificate::End(EndAt::Negative(FactRef::Problem(0)))),
            high: Box::new(Certificate::End(EndAt::Negative(FactRef::Problem(0)))),
        };
        assert_eq!(refutes(&problem, &ends), Checked::Refuted);
        let empty = Problem {
            unknowns: 1,
            ..Problem::default()
        };
        let open = Certificate::Split {
            term: linear(0, &[(0, 1)]),
            at: BigInt::ZERO,
            low: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
            high: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
        };
        assert_eq!(refutes(&empty, &open), Checked::Wrong);
        let unsorted = Certificate::Split {
            term: linear(0, &[(0, 1), (0, 1)]),
            at: BigInt::ZERO,
            low: Box::new(Certificate::End(EndAt::Negative(FactRef::Problem(0)))),
            high: Box::new(Certificate::End(EndAt::Negative(FactRef::Problem(0)))),
        };
        assert_eq!(refutes(&problem, &unsorted), Checked::Wrong);
    }

    #[test]
    fn a_guarded_fact_is_used_only_with_its_guard() {
        let problem = Problem {
            unknowns: 1,
            facts: vec![lin(0, &[(0, 1)]), lin(-1, &[])],
            differ: Vec::new(),
            guarded: vec![Guarded {
                guard: lin(0, &[(0, 1)]),
                then: vec![lin(-1, &[])],
            }],
        };
        let right = Certificate::Use {
            guarded: 0,
            guard: FactRef::Problem(0),
            then: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
        };
        assert_eq!(refutes(&problem, &right), Checked::Refuted);
        let wrong = Certificate::Use {
            guarded: 0,
            guard: FactRef::Problem(1),
            then: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
        };
        assert_eq!(refutes(&problem, &wrong), Checked::Wrong);
    }

    #[test]
    fn a_difference_ends_where_two_facts_pin_it_to_zero() {
        // x != y, x <= y, y <= x.
        let problem = Problem {
            unknowns: 2,
            facts: vec![lin(0, &[(0, 1), (1, -1)]), lin(0, &[(0, -1), (1, 1)])],
            differ: vec![lin(0, &[(0, 1), (1, -1)])],
            guarded: Vec::new(),
        };
        let right = Certificate::End(EndAt::Differ {
            differ: 0,
            up: FactRef::Problem(0),
            down: FactRef::Problem(1),
        });
        assert_eq!(refutes(&problem, &right), Checked::Refuted);
        let swapped = Certificate::End(EndAt::Differ {
            differ: 0,
            up: FactRef::Problem(1),
            down: FactRef::Problem(0),
        });
        assert_eq!(refutes(&problem, &swapped), Checked::Wrong);
    }

    #[test]
    fn a_constant_divided_rounds_down() {
        assert_eq!(
            floor_div(&BigInt::from(-3), &BigInt::from(2)),
            BigInt::from(-2)
        );
        assert_eq!(
            floor_div(&BigInt::from(3), &BigInt::from(2)),
            BigInt::from(1)
        );
        assert_eq!(
            floor_div(&BigInt::from(-4), &BigInt::from(2)),
            BigInt::from(-2)
        );
    }
}
