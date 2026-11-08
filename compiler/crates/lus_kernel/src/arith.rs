//! The evidence of a decided hole (`lang.md` section 3). An arithmetic goal
//! is translated into a problem of 3.1 by the kernel's own translation, and
//! its certificate is run on the negation of the goal by the kernel's own
//! checker of certificates; the goal `Empty` has no negation, and its
//! certificate is run on the hypotheses alone. A `NoSize` goal holds by the judgment of 3.3, a `Splits`
//! goal by the judgment of 3.7 and an `Objective` goal by the judgment of
//! 3.8, and a goal on `depth` is one goal for each bound its type reaches
//! (3.6).
//!
//! The checker of certificates reads both sorts of unknown (3.1). Over
//! rationals it multiplies and adds exact fractions of its own, and never
//! rounds.

use lus_core::store::Terms;
use std::collections::{BTreeMap, BTreeSet};

use lus_core::arith::certificate::{Certificate, EndAt, FactRef};
use lus_core::arith::linear::{Linear, Unknown};
use lus_core::arith::problem;
use lus_core::arith::rational::Rational;
use lus_core::ids::{DecidedId, GlobalId, Lvl, Origin, TermId};
use lus_core::integer::Sign;
use lus_core::library::Known;
use lus_core::store::Evidence;

use crate::reading::{Differs, From, Statement};
use crate::value::few;
use lus_decide::omega::{Decision, decide};
use num_bigint::{BigInt, BigUint};

use crate::eval::{self, binder_type, binders, closed_number, enter, eval, fresh, leave, open};
use crate::eval::{unfold_once_to, whnf, whnf_to};
use crate::typing::{self, Context, Local};
use crate::value::{Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, depth, formation, forms, integers, objective, size};

/// Checks the evidence of the decided hole `id` against its goal, closed:
/// none is `Why::Unproved`, and evidence that does not prove the goal is
/// `Why::Evidence`. Both stand at `at`, the place of the hole.
///
/// The goal is closed, `function (locals) -> G` or `G`, and the hypotheses
/// are terms under the locals; `G` is what the evidence proves.
///
/// # Cost
///
/// One [`check_evidence_at`] with no argument and the empty context.
///
/// # Called by
///
/// [`check_once`].
pub fn check_evidence<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: DecidedId,
    at: Origin,
) -> Result<(), Refusal> {
    check_evidence_at(kernel, &Context::new(), id, &[], at)
}

/// Checks the evidence of the decided hole `id` against its closed goal,
/// once: the hole is checked over the binders of its own goal, and wherever
/// it stands applied, to the locals of its site or to the arguments a
/// substitution gave them, it proves its goal at those (`lang.md` 3, "Who
/// checks it").
///
/// # Cost
///
/// A lookup in the set of holes checked. The first time, one [`check_evidence`]
/// and an insertion. Only a success is kept: a hole whose check refuses is
/// checked again, in full, each time it is asked.
///
/// # Invariants
///
/// A hole is in `kernel.decided` only when its evidence proved its goal over
/// its own binders.
///
/// # Called by
///
/// `crate::typing::decided_type`, `crate::typing::app_type`.
pub fn check_once<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: DecidedId,
    at: Origin,
) -> Result<(), Refusal> {
    if kernel
        .decided
        .get(&id)
        .is_some_and(lus_core::read_set::replay)
    {
        return Ok(());
    }
    let (checked, reads) = lus_core::read_set::capture(|| check_evidence(kernel, id, at));
    checked?;
    kernel.decided.insert(id, reads);
    Ok(())
}

/// Whether the evidence of the decided hole `id` is a certificate of 3.1,
/// which is checked once over the binders of its goal ([`check_once`]). A
/// judgment read off the goal, of a type or of a value in hand, is decided
/// again where the hole stands, at its arguments (`lang.md` 3).
///
/// # Cost
///
/// Constant: three lookups in the store.
///
/// # Called by
///
/// `crate::typing::app_type`.
pub fn is_certificate<S: Terms>(kernel: &Kernel<'_, S>, id: DecidedId) -> bool {
    let store = kernel.store;
    store
        .decided(id)
        .and_then(|data| data.certificate)
        .and_then(|certificate| store.evidence(certificate))
        .is_some_and(|evidence| matches!(evidence, Evidence::Refuted(_)))
}

/// Checks the evidence of the decided hole `id` where it stands: applied to
/// `arguments` in `cx`. The first binders of the goal are the arguments, so the
/// goal and the hypotheses are read at the values of the site, and the
/// locals the site defines (what a `match` refined) are seen by `whnf`.
/// With no argument it is the check of the closed goal.
///
/// # Cost
///
/// Clones the whole evidence of the hole, a certificate tree, on every call.
/// Then [`opened_scope`]: one [`crate::eval::eval`] of the goal, one
/// [`open_goal`], which costs a [`whnf_to`], the types of the binders and one
/// [`size::is_erased`] for each list of binders, and one
/// [`crate::typing::type_of`] of each hypothesis term. Then one [`prove`],
/// which for a certificate costs one [`translate`] of the goal under every
/// hypothesis of the scope, and one [`refutes`].
///
/// A hole that stands applied at `k` sites, and whose closed check is not kept
/// by [`check_once`], pays all of this at each of the `k`.
///
/// # Invariants
///
/// Counts `kernel.in_evidence` up around each hypothesis term and back down, on
/// a refusal as well.
///
/// # Called by
///
/// [`check_evidence`], `crate::typing::app_type`.
pub fn check_evidence_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
    let hypotheses = store.terms(data.hypotheses).to_vec();
    let (scope, conclusion) = opened_scope(kernel, cx, data.goal, &hypotheses, args, at)?;
    prove(kernel, &scope, &conclusion, &evidence)
}

/// `evidence` for a hole of the closed `goal` that read `hypotheses`, with
/// each certificate in it given the problem the kernel reads where that
/// certificate is checked: the goal itself, or what a case of a depth owes
/// (`lang.md` 3.1). The checker writes its own reading beside
/// each certificate; a test that builds evidence by hand writes this one.
/// A certificate that came with a problem keeps it, and so does one the
/// walk does not reach, past a refusal.
///
/// # Cost
///
/// One [`opened_scope`] and one [`prove`] of the evidence in which no
/// certificate is run: each certificate costs one [`translate`] of its goal
/// under every hypothesis. Then [`filled`] walks the evidence once.
///
/// # Invariants
///
/// Puts `kernel.readings` back as it was, on a refusal as well, which it
/// ignores.
pub fn read<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    goal: TermId,
    hypotheses: &[TermId],
    evidence: Evidence,
) -> Evidence {
    let outer = kernel.readings.replace(Vec::new());
    let walked = opened_scope(
        kernel,
        &Context::new(),
        goal,
        hypotheses,
        &[],
        Origin::CHECKER,
    )
    .and_then(|(scope, conclusion)| prove(kernel, &scope, &conclusion, &evidence));
    let readings = std::mem::replace(&mut kernel.readings, outer).unwrap_or_default();
    let _ = walked;
    let mut readings = readings.into_iter();
    filled(evidence, &mut readings)
}

/// The problem the kernel reads for each certificate of `global`, in the
/// order it checks them, where each hole stands: at a hole applied in a
/// branch, with what the branch refined (`lang.md` 3.1). No certificate is
/// run. A test that builds a hole by hand for such a place writes this
/// problem beside its certificate.
///
/// # Cost
///
/// One [`crate::typing::check_global`]: the whole global is typed again, and
/// every decided hole in it is read with [`translate`], none run.
///
/// # Invariants
///
/// Puts `kernel.readings` back as it was. A refusal of typing is dropped, and
/// what was read before it is given.
pub fn readings_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    global: GlobalId,
) -> Vec<Option<problem::Problem>> {
    let outer = kernel.readings.replace(Vec::new());
    let _ = crate::typing::check_global(kernel, global);
    std::mem::replace(&mut kernel.readings, outer).unwrap_or_default()
}

/// `evidence` with the problem of each certificate taken from `readings`,
/// in the order [`prove`] walks them.
fn filled(
    evidence: Evidence,
    readings: &mut impl Iterator<Item = Option<problem::Problem>>,
) -> Evidence {
    match evidence {
        Evidence::Refuted(mut found) => {
            if let Some(read) = readings.next()
                && found.problem == problem::Problem::default()
            {
                found.problem = read.unwrap_or_default();
            }
            Evidence::Refuted(found)
        }
        Evidence::Depth(cases) => Evidence::Depth(
            cases
                .into_iter()
                .map(|case| filled(case, readings))
                .collect(),
        ),
        other => other,
    }
}

/// The scope a decided hole is checked in, and what its evidence proves:
/// the goal opened at `arguments` in `cx`, and the types of the hypotheses.
fn opened_scope<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    goal: TermId,
    hypothesis_terms: &[TermId],
    args: &[Value],
    at: Origin,
) -> Result<(Scope, Value), Refusal> {
    let goal = eval(kernel, &Env::new(), goal)?;
    let opened = open_goal(kernel, cx, &goal, args, at)?;
    // The hypotheses are terms under the locals of the site alone. Values
    // name variables by level, so a type read under those locals stands as
    // it is under the parameters opened after them: that is the weakening
    // past the parameters of a hole of function type (`lang.md` section 3).
    let mut hypotheses = Vec::new();
    // A hypothesis term is the checker's: a lambda in it captures nothing
    // of the program (`lang.md` 2.5).
    for &term in hypothesis_terms {
        kernel.in_evidence = kernel.in_evidence.saturating_add(1);
        let typed = typing::type_of(kernel, &opened.locals, term);
        kernel.in_evidence = kernel.in_evidence.saturating_sub(1);
        hypotheses.push(typed?);
    }
    // The facts a `NoSize` goal may read: the hypotheses, and the erased
    // locals of the goal (`lang.md` 3.3).
    let mut known = hypotheses.clone();
    known.extend(opened.erased);
    // The parameters of a goal of function type are hypotheses like the
    // rest of the scope (`lang.md` section 3), and they stand after it.
    hypotheses.extend(opened.parameters);
    let scope = Scope {
        depth: opened.cx.depth(),
        cx: opened.cx.clone(),
        hypotheses,
        known,
        at,
    };
    Ok((scope, opened.conclusion))
}

/// The problem the kernel reads `goal` as in `cx` under `hypotheses`, the
/// types of the facts in scope there, written as the data a certificate is
/// found for (`lang.md` 3.1): the unknowns, the facts, the differences and
/// the guarded facts, numbered as a certificate of a hole of that goal names
/// them. `None` when the goal is not of the fragment.
///
/// # Cost
///
/// One [`translate`]: every hypothesis and the goal are read, and the problem
/// is copied once more by `stated`. Linear in the facts it states, each read at
/// the cost of its own [`whnf`] and conversion.
///
/// # Mirrors
///
/// [`lus_core::arith::translate::translate`], the problem a goal is read as
/// under the facts in scope (`lang.md` 3.1). The core can go on from the
/// reading of the first hypotheses that it kept; this one reads every
/// hypothesis each time.
pub fn problem_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    goal: &Value,
    hypotheses: &[Value],
) -> Result<Option<problem::Problem>, Refusal> {
    let scope = Scope {
        depth: cx.depth(),
        cx: cx.clone(),
        hypotheses: hypotheses.to_vec(),
        known: hypotheses.to_vec(),
        at: Origin::CHECKER,
    };
    Ok(translate(kernel, &scope, goal)?.map(|problem| problem.stated()))
}

/// True when the arithmetic of 3.1 decides `goal` in `cx`, under the facts
/// in scope there: the types of its locals, and of the fields of the records
/// among them (`lang.md` 3.1). No hole stands
/// for such a goal, so no certificate was written for it. The decision
/// procedure proposes one for the problem the kernel reads the goal as, and
/// the kernel's own checker runs it: a goal is decided only by a
/// certificate that refutes its negation here. A goal that is not of the
/// fragment, a counterexample and a search that fails all decide nothing.
///
/// # Cost
///
/// One [`decides_under`] with no facts of its own.
///
/// # Called by
///
/// [`crate::cells::array_content`].
pub(crate) fn decides<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    goal: &Value,
) -> Result<bool, Refusal> {
    decides_under(kernel, cx, &[], goal)
}

/// As `decides`, with the types of `facts` read as hypotheses too: those a
/// decided hole holds, for a goal its rule owes before anything else
/// (`lang.md` 3.5, "The length").
///
/// # Cost
///
/// Collects the type of every local of `cx`, then one [`field_facts`] for each
/// local: it goes into the records among them to `FIELD_DEPTH`, 8, and stops at
/// `FIELD_FACTS`, 4096, facts in all, with one binder type and one projection
/// for each field. Then one [`translate`] of all of them, one
/// [`lus_decide::omega::decide`] and one [`refutes`].
///
/// Nothing is kept between calls. The caller asks it for each list typed
/// against an array, so the facts of the whole context are read again for each.
///
/// # Called by
///
/// [`decides`].
pub(crate) fn decides_under<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    facts: &[Value],
    goal: &Value,
) -> Result<bool, Refusal> {
    let mut hypotheses: Vec<Value> = cx.locals().map(|local| local.ty.clone()).collect();
    hypotheses.extend(facts.iter().cloned());
    let records: Vec<(Value, Value)> = (0u32..)
        .zip(cx.locals())
        .map(|(number, local)| {
            let value = match &local.definition {
                Some(value) => value.clone(),
                None => Value::var(Lvl(number)),
            };
            (value, local.ty.clone())
        })
        .collect();
    for (value, ty) in &records {
        field_facts(kernel, value, ty, FIELD_DEPTH, &mut hypotheses)?;
    }
    let scope = Scope {
        depth: cx.depth(),
        cx: cx.clone(),
        known: hypotheses.clone(),
        hypotheses,
        at: Origin::CHECKER,
    };
    let Some(problem) = translate(kernel, &scope, goal)? else {
        return Ok(false);
    };
    Ok(match decide(&problem.stated(), &[]) {
        Decision::Proved(certificate) => refutes(&problem, &certificate) == Checked::Refuted,
        Decision::Counterexample(_) | Decision::Fault(_) => false,
    })
}

/// How deep a path goes into the records in scope for the facts they hold.
const FIELD_DEPTH: u32 = 8;

/// How many facts the records in scope may give one goal.
const FIELD_FACTS: usize = 4096;

/// The types of the fields of the record `value`, of type `ty`, each at the
/// fields before it, and of the records among those fields, down to
/// `depth` paths: the erased fields of a record in scope are hypotheses
/// (`lang.md` 3.1). A record is a tuple, or a value of a type with one
/// constructor, but a quotient, whatever index that constructor refines,
/// and its field is the projection of it: the type of a field stands under
/// the parameters and the fields before it, never an index (`lang.md`
/// 2.10). A field whose type is no goal form states nothing, as a local of
/// that type does.
fn field_facts<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    ty: &Value,
    depth: u32,
    facts: &mut Vec<Value>,
) -> Result<(), Refusal> {
    if depth == 0 || facts.len() >= FIELD_FACTS {
        return Ok(());
    }
    let at = Origin::CHECKER;
    let ty = whnf(kernel, ty)?;
    let telescope = match ty.kind() {
        ValueKind::TupleTy(telescope, _) => telescope.clone(),
        ValueKind::TypeCon(type_con, args, ..) => {
            let store = kernel.store;
            // The value of a class is read by a `match` alone (`lang.md` 2.6).
            let quotient =
                kernel.signature.builtins().type_con(Known::PreludeQuotient) == Some(*type_con);
            let found = kernel.signature.type_con(*type_con).and_then(|decl| {
                let [ctor] = decl.ctors.as_slice() else {
                    return None;
                };
                let params = store.telescope(decl.own_params)?.len();
                let indices = store.telescope(decl.own_indices)?.len();
                let fields = kernel.signature.ctor(*ctor)?.own_fields;
                let whole = args.len() == params.saturating_add(indices);
                (whole && !quotient).then_some((fields, args.get(..params)?))
            });
            let Some((fields, given)) = found else {
                return Ok(());
            };
            Telescope::of_term(Env::new().extend(given), fields)
        }
        _ => return Ok(()),
    };
    let binders = eval::binders(kernel, &telescope, at)?;
    let mut fields: Vec<Value> = Vec::with_capacity(binders.len());
    for (number, binder) in (0u32..).zip(&binders) {
        let field_ty = eval::binder_type(kernel, &telescope, binder, &fields)?;
        let field = eval::project(kernel, value, number, at)?;
        facts.push(field_ty.clone());
        field_facts(kernel, &field, &field_ty, depth - 1, facts)?;
        fields.push(field);
    }
    Ok(())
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
    /// The types of the parameters of a goal of function type, in order:
    /// the binders opened after the locals.
    parameters: Vec<Value>,
    /// What the evidence proves.
    conclusion: Value,
}

/// The locals of a goal and the proposition under them. A hole whose type is
/// a function type to a goal form is decided under its parameters too
/// (`lang.md` section 3), so every function type is opened, but a `Not`,
/// which is a function type to a type with no constructor, stays whole. The
/// first binders are defined to `arguments`, the values the site gives them; the
/// others are variables.
fn open_goal<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    site: &Context,
    goal: &Value,
    args: &[Value],
    at: Origin,
) -> Result<Opened, Refusal> {
    let mut inner = site.erased();
    let mut locals: Option<Context> = None;
    let mut erased = Vec::new();
    let mut parameters = Vec::new();
    let mut conclusion = goal.clone();
    let mut given = Some(args).filter(|args| !args.is_empty());
    let orders = orders(kernel);
    loop {
        if given.is_none() && is_not(kernel, &conclusion) {
            break;
        }
        // An order of `Natural`, of `Integer` or of `Part` is a function with
        // a body, and it is a goal where its call stands (`lang.md` 3.1): it
        // is not unfolded.
        let normal = whnf_to(kernel, &conclusion, &orders)?;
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
            if locals.is_some() {
                parameters.push(ty.clone());
            }
            let definition = defining.then(|| vars.get(number).cloned()).flatten();
            // A goal is erased, so each of its binders is held at `ghost`,
            // whatever mark it carries: a local of the hole stands for the
            // value of the site, and is in hand where that value is
            // (`lang.md` 2.10).
            inner = inner.push(Local { ty, definition }).last_held_at_zero();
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
        parameters,
        conclusion,
    })
}

/// The premise `P` when `ty` is a function type from `P` to a type with no
/// constructor, which is what `Not(P)` computes to.
fn negation<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<Option<Value>, Refusal> {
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
fn is_empty<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<bool, Refusal> {
    let normal = whnf(kernel, ty)?;
    let ValueKind::TypeCon(id, args, ..) = normal.kind() else {
        return Ok(false);
    };
    if !args.is_empty() {
        return Ok(false);
    }
    let id = *id;
    Ok(kernel.signature.builtins().type_con(Known::PreludeEmpty) == Some(id))
}

/// True when the goal is `Empty` as 3.1 reads it: computed one call at a
/// time, no order or `Not` met on the way, and `Empty` at the end. A goal
/// that computes to `Empty` through an order of two closed numbers is that
/// order, read where its call stands (`lang.md` 3.1).
fn is_empty_goal<S: Terms>(kernel: &mut Kernel<'_, S>, goal: &Value) -> Result<bool, Refusal> {
    let mut stops = orders(kernel).to_vec();
    stops.push(kernel.signature.builtins().global(Known::PreludeNot));
    let normal = whnf_to(kernel, goal, &stops)?;
    if let ValueKind::Global(id, ..) = normal.kind()
        && stops.contains(&Some(*id))
    {
        return Ok(false);
    }
    is_empty(kernel, &normal)
}

/// The `P` of a goal `Not(P)`: of a call of `Not` as it is written, and of
/// what computes to a function type from `P` to a type with no constructor.
/// An order of `Integer` or of `Part` is a goal where its call stands and is not
/// computed (`lang.md` 3.1).
fn premise<S: Terms>(kernel: &mut Kernel<'_, S>, goal: &Value) -> Result<Option<Value>, Refusal> {
    if is_not(kernel, goal)
        && let ValueKind::Global(_, spine, ..) = goal.kind()
        && let [Elim::App(args)] = spine.as_slice()
        && let [inner] = args.as_slice()
    {
        return Ok(Some(inner.clone()));
    }
    let orders = orders(kernel);
    let normal = whnf_to(kernel, goal, &orders)?;
    negation(kernel, &normal)
}

/// The orders that are read where their call stands, before they unfold:
/// `NaturalLessOrEqual`, which the prelude defines by recursion on its two
/// numbers, `NaturalLess`, and the orders of `Integer` and of `Part`,
/// functions with a body (`lang.md` 3.1). `NaturalLess` is read at its call
/// as `NaturalLessOrEqual` of the successor: at two closed numbers the step
/// that unfolds it computes the order to `Unit` or `Empty` (`lang.md` 2.11),
/// which says nothing a reader could read.
///
/// # Cost
///
/// Six lookups in the table of known names.
///
/// # Called by
///
/// [`open_goal`], [`premise`], [`read_proposition`].
pub(crate) fn orders<S: Terms>(kernel: &Kernel<'_, S>) -> [Option<GlobalId>; 6] {
    let builtins = kernel.signature.builtins();
    [
        builtins.global(Known::PreludeNaturalLessOrEqual),
        builtins.global(Known::PreludeNaturalLess),
        builtins.global(Known::PreludeIntegerLessOrEqual),
        builtins.global(Known::PreludeIntegerLess),
        builtins.global(Known::MemoryPartLessOrEqual),
        builtins.global(Known::MemoryPartLess),
    ]
}

/// The two numbers of `value` when it is a call of `NaturalLessOrEqual`, read
/// at its head before it unfolds (`lang.md` 1.3, 3.1), or of `NaturalLess`,
/// read as `NaturalLessOrEqual(.Successor(a), b)`. The prelude defines it
/// by recursion, and what it computes to at a constructor, `Unit`, `Empty` or
/// the order of the predecessors, is no longer the order: a reader that asks
/// for the order asks for the call.
///
/// # Cost
///
/// One [`whnf_to`] that stops at the call, and two clones.
///
/// # Called by
///
/// [`crate::depth::goal_on_depth`], `crate::formation::depth_at_most`.
pub(crate) fn natural_at_most<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<(Value, Value)>, Refusal> {
    let builtins = kernel.signature.builtins();
    let (Some(le), lt, succ) = (
        builtins.global(Known::PreludeNaturalLessOrEqual),
        builtins.global(Known::PreludeNaturalLess),
        builtins.ctor(Known::PreludeNaturalSuccessor),
    ) else {
        return Ok(None);
    };
    let normal = whnf_to(kernel, value, &[Some(le), lt])?;
    let ValueKind::Global(id, spine, ..) = normal.kind() else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    let [a, b] = args.as_slice() else {
        return Ok(None);
    };
    Ok(if *id == le {
        Some((a.clone(), b.clone()))
    } else if Some(*id) == lt
        && let Some(succ) = succ
    {
        // `NaturalLess(a, b)` is `NaturalLessOrEqual(.Successor(a), b)`.
        let above = Value::new(ValueKind::ctor(succ, few![a.clone()]));
        Some((above, b.clone()))
    } else {
        None
    })
}

/// The call `NaturalLessOrEqual(a, b)`, or `None` where the prelude does not
/// define it.
///
/// # Cost
///
/// Builds one value.
///
/// # Called by
///
/// [`crate::depth::below`].
pub(crate) fn natural_at_most_call<S: Terms>(
    kernel: &Kernel<'_, S>,
    a: Value,
    b: Value,
) -> Option<Value> {
    let le = kernel
        .signature
        .builtins()
        .global(Known::PreludeNaturalLessOrEqual)?;
    Some(Value::new(ValueKind::Global(
        le,
        few![Elim::App(few![a, b])],
        None,
    )))
}

/// True when `value` is a call of `Not` of the prelude.
fn is_not<S: Terms>(kernel: &Kernel<'_, S>, value: &Value) -> bool {
    let not = kernel.signature.builtins().global(Known::PreludeNot);
    matches!(value.kind(), ValueKind::Global(id, spine, ..) if Some(*id) == not && spine.len() == 1)
}

/// Checks that `evidence` proves `goal`.
fn prove<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    scope: &Scope,
    goal: &Value,
    evidence: &Evidence,
) -> Result<(), Refusal> {
    enter(kernel, scope.at)?;
    let proved = prove_goal(kernel, scope, goal, evidence);
    leave(kernel);
    proved
}

fn prove_goal<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    scope: &Scope,
    goal: &Value,
    evidence: &Evidence,
) -> Result<(), Refusal> {
    let refused = kernel.refuse(scope.at, Why::Evidence);
    match evidence {
        Evidence::Refuted(found) => {
            let read = translate(kernel, scope, goal)?;
            if let Some(readings) = kernel.readings.as_mut() {
                readings.push(read.map(|problem| problem.stated()));
                return Ok(());
            }
            let Some(problem) = read else {
                return Err(refused);
            };
            // The problem is read here from the goal and the hypotheses, and
            // the certificate runs on that reading alone. The one the
            // certificate came with is only compared: a reader that numbered
            // the unknowns apart is told so where the two first differ
            // (`lang.md` 3.1).
            if let Some(differs) = problem.differs_from(&found.problem) {
                return Err(kernel.refuse(scope.at, Why::Reading(differs)));
            }
            match refutes(&problem, &found.certificate) {
                Checked::Refuted => Ok(()),
                Checked::Wrong | Checked::Unfit => Err(refused),
                Checked::TooDeep => Err(kernel.refuse(scope.at, Why::Limit)),
            }
        }
        Evidence::Splits => {
            let Some(of) = forms::splits_of(kernel, goal)? else {
                return Err(refused);
            };
            if forms::splits(kernel, &scope.cx, &of, &scope.known)? {
                Ok(())
            } else {
                Err(refused)
            }
        }
        // The facts an `Objective` goal reads are the stored hypotheses. A
        // goal `Capturable(P)` reads `P` held at `ghost` (2.5, 3.8).
        Evidence::Objective => {
            let holds = match objective::objective_of(kernel, goal)? {
                Some(of) => objective::objective(kernel, &scope.cx, &of, &scope.hypotheses)?,
                None => {
                    let Some(of) = objective::captured_of(kernel, goal)? else {
                        return Err(refused);
                    };
                    objective::captured(kernel, &scope.cx, &of, &scope.hypotheses)?
                }
            };
            if holds { Ok(()) } else { Err(refused) }
        }
        // The facts a `NoMask` goal reads are the stored hypotheses
        // (`lang.md` 4.8).
        Evidence::NoMask => {
            let Some(of) = formation::no_mask_of(kernel, goal)? else {
                return Err(refused);
            };
            if formation::no_mask(kernel, &scope.cx, &of, &scope.hypotheses)? {
                Ok(())
            } else {
                Err(refused)
            }
        }
        Evidence::Depth(cases) => prove_depth(kernel, scope, goal, cases),
        // A term is typed against the goal, under the binders the goal
        // stands under (`lang.md` section 3).
        Evidence::Term(term) => typing::check(kernel, &scope.cx, *term, goal),
    }
}

/// A goal `NaturalLess(depth(P), level)`: case `i` owes `NaturalLess(bound, level)` of the
/// bound of that number among those `P` reaches, and with no bound the one
/// case owes `NaturalLess(0, level)` (`lang.md` 3.6). A bound under binders of `P` is
/// proved under them, and every case numbers the hypotheses of the hole.
fn prove_depth<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    scope: &Scope,
    goal: &Value,
    cases: &[Evidence],
) -> Result<(), Refusal> {
    let refused = kernel.refuse(scope.at, Why::Evidence);
    let Some((content, level)) = depth::goal_on_depth(kernel, goal)? else {
        return Err(refused);
    };
    // The facts on a depth among those the hole holds bound what nothing
    // computes (`lang.md` 3.6).
    let mut bounds = depth::reaches(kernel, &scope.cx, &content, &scope.known)?;
    if bounds.is_empty() {
        let zero = Value::new(ValueKind::Nat(BigUint::ZERO));
        bounds.push((scope.cx.clone(), zero));
    }
    if bounds.len() != cases.len() {
        return Err(refused);
    }
    for ((cx, bound), case) in bounds.into_iter().zip(cases) {
        let Some(owed) = depth::below(kernel, bound, level.clone()) else {
            return Err(refused);
        };
        let under = Scope {
            depth: cx.depth(),
            cx,
            hypotheses: scope.hypotheses.clone(),
            known: scope.known.clone(),
            at: scope.at,
        };
        prove(kernel, &under, &owed, case)?;
    }
    Ok(())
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

// ---- exact fractions ------------------------------------------------------------

/// A whole number over a whole number above zero, in lowest terms, so that
/// two fractions that are the same number are the same value. It is what a
/// step over rationals multiplies and adds (`lang.md` 3.1): nothing rounds.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Ratio {
    top: BigInt,
    bottom: BigInt,
}

impl Ratio {
    /// `top / bottom`, or `None` when `bottom` is zero.
    fn new(top: BigInt, bottom: BigInt) -> Option<Ratio> {
        if bottom == BigInt::ZERO {
            return None;
        }
        if bottom < BigInt::ZERO {
            return Some(Ratio::lowest(-top, -bottom));
        }
        Some(Ratio::lowest(top, bottom))
    }

    /// `top / bottom` with the common factor taken out, for `bottom` above
    /// zero. The factor is then at least one, and zero comes out as `0/1`.
    fn lowest(top: BigInt, bottom: BigInt) -> Ratio {
        let factor = BigInt::from(common_factor(top.magnitude(), bottom.magnitude()));
        Ratio {
            top: top / &factor,
            bottom: bottom / &factor,
        }
    }

    fn whole(value: BigInt) -> Ratio {
        Ratio {
            top: value,
            bottom: BigInt::from(1u32),
        }
    }

    /// The number a certificate writes, read by its two whole numbers.
    fn of(written: &Rational) -> Option<Ratio> {
        Ratio::new(
            written.numerator().clone(),
            BigInt::from(written.denominator().clone()),
        )
    }

    fn plus(&self, other: &Ratio) -> Ratio {
        Ratio::lowest(
            &self.top * &other.bottom + &other.top * &self.bottom,
            &self.bottom * &other.bottom,
        )
    }

    fn times(&self, other: &Ratio) -> Ratio {
        Ratio::lowest(&self.top * &other.top, &self.bottom * &other.bottom)
    }

    fn is_zero(&self) -> bool {
        self.top == BigInt::ZERO
    }

    fn is_positive(&self) -> bool {
        self.top > BigInt::ZERO
    }

    fn is_negative(&self) -> bool {
        self.top < BigInt::ZERO
    }
}

/// The greatest number that divides both, which is the other one when one
/// is zero.
fn common_factor(left: &BigUint, right: &BigUint) -> BigUint {
    let mut factor = left.clone();
    let mut rest = right.clone();
    while rest != BigUint::ZERO {
        let next = &factor % &rest;
        factor = rest;
        rest = next;
    }
    factor
}

/// A term whose constant and coefficients are exact fractions, with no zero
/// coefficient: the term of a fact of the rational sort (`lang.md` 3.1).
#[derive(Clone, PartialEq, Eq, Debug)]
struct Frac {
    constant: Ratio,
    terms: BTreeMap<u32, Ratio>,
}

impl Frac {
    fn constant(value: Ratio) -> Frac {
        Frac {
            constant: value,
            terms: BTreeMap::new(),
        }
    }

    fn zero() -> Frac {
        Frac::constant(Ratio::whole(BigInt::ZERO))
    }

    fn unknown(unknown: u32) -> Frac {
        Frac {
            constant: Ratio::whole(BigInt::ZERO),
            terms: BTreeMap::from([(unknown, Ratio::whole(BigInt::from(1u32)))]),
        }
    }

    /// The term brought to whole numbers: multiplied by the least common
    /// multiple of the denominators of its constant and its coefficients,
    /// and by nothing else (`lang.md` 3.1).
    fn whole(&self) -> Lin {
        let mut multiple = BigInt::from(1u32);
        for ratio in std::iter::once(&self.constant).chain(self.terms.values()) {
            let shared = common_factor(multiple.magnitude(), ratio.bottom.magnitude());
            multiple = &multiple * &ratio.bottom / BigInt::from(shared);
        }
        let scaled = |ratio: &Ratio| &ratio.top * &multiple / &ratio.bottom;
        Lin {
            constant: scaled(&self.constant),
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, scaled(coefficient)))
                .collect(),
        }
    }

    /// A term of whole numbers, as the same term of fractions.
    fn of(term: &Lin) -> Frac {
        Frac {
            constant: Ratio::whole(term.constant.clone()),
            terms: term
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, Ratio::whole(coefficient.clone())))
                .collect(),
        }
    }

    fn plus(&self, other: &Frac) -> Frac {
        let mut sum = self.clone();
        sum.constant = sum.constant.plus(&other.constant);
        for (unknown, coefficient) in &other.terms {
            let total = match sum.terms.get(unknown) {
                Some(earlier) => earlier.plus(coefficient),
                None => coefficient.clone(),
            };
            if total.is_zero() {
                sum.terms.remove(unknown);
            } else {
                sum.terms.insert(*unknown, total);
            }
        }
        sum
    }

    fn times(&self, by: &Ratio) -> Frac {
        if by.is_zero() {
            return Frac::zero();
        }
        Frac {
            constant: self.constant.times(by),
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, coefficient.times(by)))
                .collect(),
        }
    }

    fn minus(&self, other: &Frac) -> Frac {
        self.plus(&other.times(&Ratio::whole(BigInt::from(-1))))
    }
}

// ---- problems -----------------------------------------------------------------

/// Facts that hold only when a guard does.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Guarded {
    guard: Lin,
    then: Vec<Lin>,
}

/// The hypotheses of a hole and the negation of its goal, over unknowns of
/// two sorts (`lang.md` 3.1). An unknown of the integer sort stands for a
/// natural number and carries `x >= 0`; one of the rational sort stands for a
/// rational and carries nothing.
#[derive(Clone, Debug, Default)]
struct Problem {
    unknowns: u32,
    /// The unknowns of the rational sort. Every other one is of the integer
    /// sort.
    rational: BTreeSet<u32>,
    /// Each means `t >= 0`, or `t > 0` when `strict` names it.
    facts: Vec<Lin>,
    /// The facts that are strict, each by its number.
    strict: BTreeSet<u32>,
    /// Each means `t != 0`.
    differ: Vec<Lin>,
    guarded: Vec<Guarded>,
    /// How much of the problem stood after each thing it was read from, in
    /// the order of the reading: each hypothesis, then the goal. Only a
    /// problem the kernel read has them.
    read: Vec<Mark>,
}

/// How many statements a problem had at one point of its reading.
#[derive(Clone, Copy, Debug)]
struct Mark {
    from: From,
    facts: usize,
    differ: usize,
    guarded: usize,
}

impl Problem {
    /// Where this problem, read here, first differs from `stated`, the
    /// problem a certificate came with (`lang.md` 3.1). The statements are
    /// compared one list at a time, and the difference named is the one that
    /// was read first here. Two problems with the same statements differ in
    /// their unknowns alone.
    fn differs_from(&self, stated: &problem::Problem) -> Option<Differs> {
        let differs = |statement: Statement, number: usize, from: From| Differs {
            statement,
            number: unknown_number(number),
            from,
            stated: stated.unknowns,
            read: self.unknowns,
        };
        let Some(other) = Problem::of(stated) else {
            return Some(differs(Statement::Written, 0, From::Bounds));
        };
        let first = |here: usize, there: usize, same: &dyn Fn(usize) -> bool| {
            (0..here.max(there)).find(|&at| at >= here || at >= there || !same(at))
        };
        let fact = first(self.facts.len(), other.facts.len(), &|at| {
            self.facts.get(at) == other.facts.get(at)
                && self.strict.contains(&unknown_number(at))
                    == other.strict.contains(&unknown_number(at))
        });
        let differ = first(self.differ.len(), other.differ.len(), &|at| {
            self.differ.get(at) == other.differ.get(at)
        });
        let guarded = first(self.guarded.len(), other.guarded.len(), &|at| {
            self.guarded.get(at) == other.guarded.get(at)
        });
        let found = [
            fact.map(|at| (self.step_of(at, |mark| mark.facts), Statement::Fact, at)),
            differ.map(|at| {
                (
                    self.step_of(at, |mark| mark.differ),
                    Statement::Difference,
                    at,
                )
            }),
            guarded.map(|at| {
                (
                    self.step_of(at, |mark| mark.guarded),
                    Statement::Guarded,
                    at,
                )
            }),
        ];
        if let Some((step, statement, at)) = found.into_iter().flatten().min_by_key(|found| found.0)
        {
            let from = self.read.get(step).map_or(From::Bounds, |mark| mark.from);
            return Some(differs(statement, at, from));
        }
        if self.unknowns != other.unknowns {
            let at = self.unknowns.min(other.unknowns);
            return Some(differs(Statement::Unknown, at as usize, From::Bounds));
        }
        let sort = (0..self.unknowns)
            .find(|unknown| self.rational.contains(unknown) != other.rational.contains(unknown));
        sort.map(|unknown| differs(Statement::Unknown, unknown as usize, From::Bounds))
    }

    /// Which step of the reading stated the statement `at` of one list:
    /// the first whose mark is past it. A statement no step stated is past
    /// every one, where the bounds are.
    fn step_of(&self, at: usize, count: impl Fn(&Mark) -> usize) -> usize {
        self.read
            .iter()
            .position(|mark| count(mark) > at)
            .unwrap_or(self.read.len())
    }

    fn mark(&mut self, from: From) {
        self.read.push(Mark {
            from,
            facts: self.facts.len(),
            differ: self.differ.len(),
            guarded: self.guarded.len(),
        });
    }

    /// A problem `lus_core` states, read as data: every term in normal form
    /// over the unknowns the problem has, or `None`.
    fn of(stated: &problem::Problem) -> Option<Problem> {
        let unknowns = stated.unknowns;
        let read = |terms: &[Linear]| -> Option<Vec<Lin>> {
            terms.iter().map(|term| Lin::of(term, unknowns)).collect()
        };
        let mut guarded = Vec::new();
        for statement in &stated.guarded {
            guarded.push(Guarded {
                guard: Lin::of(&statement.guard, unknowns)?,
                then: read(&statement.then)?,
            });
        }
        Some(Problem {
            unknowns,
            rational: stated.rational.iter().map(|unknown| unknown.0).collect(),
            facts: read(&stated.facts)?,
            strict: stated.strict.clone(),
            differ: read(&stated.differ)?,
            guarded,
            read: Vec::new(),
        })
    }

    /// The problem as the data `lus_core` writes one in.
    fn stated(&self) -> problem::Problem {
        let written = |term: &Lin| Linear {
            constant: term.constant.clone(),
            terms: term
                .terms
                .iter()
                .map(|(unknown, coefficient)| (Unknown(*unknown), coefficient.clone()))
                .collect(),
        };
        problem::Problem {
            unknowns: self.unknowns,
            rational: self
                .rational
                .iter()
                .map(|unknown| Unknown(*unknown))
                .collect(),
            facts: self.facts.iter().map(written).collect(),
            strict: self.strict.clone(),
            differ: self.differ.iter().map(written).collect(),
            guarded: self
                .guarded
                .iter()
                .map(|statement| problem::Guarded {
                    guard: written(&statement.guard),
                    then: statement.then.iter().map(written).collect(),
                })
                .collect(),
        }
    }

    fn names_rational(&self, term: &Lin) -> bool {
        term.terms
            .keys()
            .any(|unknown| self.rational.contains(unknown))
    }

    fn names_integer(&self, term: &Lin) -> bool {
        term.terms
            .keys()
            .any(|unknown| !self.rational.contains(unknown))
    }

    /// True when the problem is one a certificate may be run on
    /// (`lang.md` 3.1). Every term names unknowns the problem has. A fact
    /// and a difference name unknowns of one sort. A strict fact names no
    /// unknown of the integer sort: over integers `a < b` is
    /// `b - a - 1 >= 0`. A guarded fact names no unknown of the rational
    /// sort. A sort given to an unknown the problem does not have, and a
    /// strictness given to a fact it does not have, do not fit either.
    fn fits(&self) -> bool {
        let known = |term: &Lin| term.terms.keys().all(|unknown| *unknown < self.unknowns);
        let one_sort = |term: &Lin| !(self.names_integer(term) && self.names_rational(term));
        let integer = |term: &Lin| known(term) && !self.names_rational(term);
        self.rational.iter().all(|unknown| *unknown < self.unknowns)
            && self
                .strict
                .iter()
                .all(|fact| (*fact as usize) < self.facts.len())
            && self
                .facts
                .iter()
                .chain(&self.differ)
                .all(|term| known(term) && one_sort(term))
            && self
                .strict
                .iter()
                .filter_map(|fact| self.facts.get(*fact as usize))
                .all(|term| !self.names_integer(term))
            && self
                .guarded
                .iter()
                .all(|statement| integer(&statement.guard) && statement.then.iter().all(integer))
    }

    /// The fact `reference` names, when it is in scope (`lang.md` 3.1). A
    /// fact of the problem is of the rational sort when it is strict or
    /// names an unknown of that sort, and of the integer sort otherwise.
    /// Only an unknown of the integer sort has an `x >= 0`.
    fn held(&self, derived: &[Held], reference: &FactRef) -> Option<Held> {
        match reference {
            FactRef::Problem(index) => {
                let term = self.facts.get(*index as usize)?;
                let strict = self.strict.contains(index);
                if strict || self.names_rational(term) {
                    Some(Held::Rational {
                        term: Frac::of(term),
                        strict,
                    })
                } else {
                    Some(Held::Integer(term.clone()))
                }
            }
            FactRef::NonNegative(unknown) => {
                let integer = unknown.0 < self.unknowns && !self.rational.contains(&unknown.0);
                integer.then(|| Held::Integer(Lin::unknown(unknown.0)))
            }
            FactRef::Derived(index) => derived.get(*index as usize).cloned(),
        }
    }

    /// What a step over integers reads: a fact of the integer sort and no
    /// other.
    fn whole(&self, derived: &[Held], reference: &FactRef) -> Option<Lin> {
        match self.held(derived, reference)? {
            Held::Integer(term) => Some(term),
            Held::Rational { .. } => None,
        }
    }

    /// What a step over rationals reads, with its strictness: a fact of the
    /// rational sort, and a fact of the problem that has no unknown. A
    /// derived fact of the integer sort is not read, even with no unknown.
    fn exact(&self, derived: &[Held], reference: &FactRef) -> Option<(Frac, bool)> {
        match self.held(derived, reference)? {
            Held::Rational { term, strict } => Some((term, strict)),
            Held::Integer(term)
                if matches!(reference, FactRef::Problem(_)) && term.terms.is_empty() =>
            {
                Some((Frac::of(&term), false))
            }
            Held::Integer(_) => None,
        }
    }
}

/// The sort of a fact in hand, with its term (`lang.md` 3.1).
#[derive(Clone, Debug)]
enum Held {
    /// Of the integer sort: whole numbers, and never strict.
    Integer(Lin),
    /// Of the rational sort: it may be strict, and a derived one may have
    /// fractions.
    Rational { term: Frac, strict: bool },
}

impl Held {
    /// The term and the strictness, whatever the sort: what an end reads.
    fn read(self) -> (Frac, bool) {
        match self {
            Held::Integer(term) => (Frac::of(&term), false),
            Held::Rational { term, strict } => (term, strict),
        }
    }
}

/// A proposition of the fragment, over values of type `Natural`, over values of
/// type `Integer` or over values of type `Part`.
enum Prop {
    /// `NaturalLessOrEqual(a, b)`: `b - a >= 0`.
    Le(Value, Value),
    /// `Equal(Natural, a, b)`.
    Eq(Value, Value),
    /// `IntegerLessOrEqual(x, y)`: `y - x >= 0`.
    IntLe(Value, Value),
    /// `IntegerLess(x, y)`: `y - x - 1 >= 0`.
    IntLt(Value, Value),
    /// `Equal(Integer, x, y)`.
    IntEq(Value, Value),
    /// `PartLessOrEqual(p, q)`: `q - p >= 0`.
    PartLe(Value, Value),
    /// `PartLess(p, q)`: `q - p > 0`.
    PartLt(Value, Value),
    /// `Equal(Part, p, q)`.
    PartEq(Value, Value),
    /// `Not` of one of those.
    Not(Box<Prop>),
}

/// What each unknown of a problem stands for.
#[derive(Clone)]
enum Kind {
    /// A value of type `Natural` the fragment does not interpret, compared by
    /// conversion.
    Atom(Value),
    /// `truncated_difference(a, b)`, truncated.
    Sub(Value, Value),
    /// `half(t)`.
    Half(Value),
    /// The larger of the terms of its arguments, which two guarded facts tie
    /// to the larger of all but the last and to the last: the larger of the
    /// first bounds of a `depth`, and `natural_maximum(a, b)`. A call of
    /// either is named by its arguments, compared by conversion, so the two
    /// share an unknown where their arguments convert (`lang.md` 3.1, 3.6).
    Max(Vec<Value>),
    /// `natural_minimum(a, b)`: the smaller of `a` and `b`, with its two
    /// arguments, compared by conversion.
    Min(Vec<Value>),
    /// A value of type `Part` the fragment does not interpret, compared by
    /// conversion.
    Part(Value),
    /// `part_product(outer, inner)` of two parts that are not literals: the
    /// product, which the problem says nothing more of.
    Product(Value, Value),
    /// The first unknown, `u`, of a value of type `Integer` the fragment does
    /// not interpret, compared by conversion. The unknown after it is its
    /// `v`.
    Int(Value),
    /// The second unknown, `v`, of an integer of either sign: the one
    /// before it is its `u`, and no other term names it.
    Minus,
    /// `integer(x)` of an `x` of a signed type whose width is closed: the call,
    /// compared by conversion. The unknown is `integer(x)` plus `power_of_two` of the
    /// bits below the top one.
    Signed(Value),
    /// A quotient of what is divided, compared by conversion, by a number
    /// above zero. Of a `natural_total_quotient` it is the one unknown `q`. Of the two others
    /// it is the `u` of `q`, and the unknown after it is the `v`.
    Quotient(Rounding, Value, BigInt),
}

/// How a quotient by a literal rounds, which is the kind it is of: a
/// quotient of one kind is never the unknown of another (`lang.md` 3.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rounding {
    /// `natural_total_quotient` and `natural_total_remainder`, of a `Natural`.
    Nat,
    /// `floored_quotient` and `modulo`: down.
    Down,
    /// `integer_total_quotient` and `integer_total_remainder`: towards zero.
    Zero,
}

/// Which of the two calls that share one quotient a call is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Share {
    /// `natural_total_quotient`, `floored_quotient`, `integer_total_quotient`.
    Quotient,
    /// `natural_total_remainder`, `modulo`, `integer_total_remainder`.
    Remainder,
}

/// The problem of a goal under the hypotheses of a hole, as the translation
/// builds it.
///
/// A certificate names facts and unknowns by number, so the order is part
/// of what it means. The hypotheses come first, in order, each as the facts
/// it states, and the negated goal after them. An unknown is numbered when it
/// is first met, reading left to right; the two facts of a `half` are stated
/// when it is met, before the fact that met it, and the two guarded facts of
/// a `truncated_difference` go to `guarded` then. The bound of each atom whose normal form is
/// `natural(x)` comes after every other fact, in the order the atoms were met,
/// even when the bound was learned later, on a merge. `Equal(a, b)` is
/// `a - b >= 0` and then `b - a >= 0`.
///
/// A term of type `Integer` may be below zero and no unknown is. An atom of that
/// type is two unknowns numbered together, `u` and then `v`, and its term is
/// `u - v`. `integer(x)` of a signed type of `w` bits is one unknown less
/// `2^(w - 1)`, with the bound `2^w - 1 - u >= 0` stated in the last pass.
/// A quotient by a literal is numbered after the unknowns of what is
/// divided, and its facts, or its guarded facts, are stated when it is
/// numbered.
///
/// A part that is not read and a product of two parts are unknowns of the
/// rational sort, numbered as they are met like the others. Each has the
/// strict fact that it is above zero, stated in the same last pass as the
/// bounds: one walk over the unknowns in the order of their numbers, which
/// states for each the bound or the strict fact it has. A fact over parts is
/// stated in whole numbers. The unknown of `size(Array(T, n))` is numbered
/// after the unknowns of `size(T)` and then those of `n`, and its two
/// guarded facts go to `guarded` when it is numbered.
struct Translation {
    problem: Problem,
    kinds: Vec<Kind>,
    /// The unknowns that are atoms `natural(x)`, each with the highest value of
    /// the type of `x`, and the unknowns of an `integer(x)` of a signed type,
    /// each with `power_of_two` of the bits of its width, less one.
    bounded: BTreeMap<u32, BigInt>,
    depth: Lvl,
    /// The locals of the goal, which the layout of a type reads the classes
    /// of.
    cx: Context,
}

/// The problem of `goal` under the hypotheses of `scope`, or `None` when the
/// goal is not of the fragment. A hypothesis that is not of the fragment
/// states nothing. The goal `Empty` has nothing to negate: its problem is the
/// hypotheses alone, and a certificate of it refutes them (`lang.md` 3.1).
/// A goal `Not(P)` is a function type to `Empty`: its problem is the
/// hypotheses and then `P`, read as one more of them, and nothing after it.
fn translate<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    scope: &Scope,
    goal: &Value,
) -> Result<Option<Problem>, Refusal> {
    let mut work = Translation {
        problem: Problem::default(),
        kinds: Vec::new(),
        bounded: BTreeMap::new(),
        depth: scope.depth,
        cx: scope.cx.clone(),
    };
    for (number, hypothesis) in scope.hypotheses.iter().enumerate() {
        match proposition(kernel, hypothesis)? {
            Some(prop) => work.state(kernel, &prop)?,
            // A function type from an order to a fact form is a guarded
            // fact (`lang.md` 3.1).
            None => work.guarded_by(kernel, hypothesis)?,
        }
        work.problem.mark(From::Hypothesis(unknown_number(number)));
    }
    if let Some(premise) = premise(kernel, goal)? {
        // `Not(P)` is a function type from `P` to `Empty`: `P` is a
        // parameter, read as a hypothesis after the others, and `Empty` has
        // nothing to negate (`lang.md` 3.1, "Numbering").
        if let Some(prop) = proposition(kernel, &premise)? {
            work.state(kernel, &prop)?;
        }
    } else if !is_empty_goal(kernel, goal)? {
        let Some(prop) = proposition(kernel, goal)? else {
            return Ok(None);
        };
        work.state(kernel, &Prop::Not(Box::new(prop)))?;
    }
    work.problem.mark(From::Goal);
    // Unknowns are numbered as they are met, so their order is the order
    // they were met. The bound at a width that is not closed reads a term
    // that may be a new unknown, numbered after them, which has no bound.
    let met = work.kinds.len();
    for number in 0..met {
        let unknown = unknown_number(number);
        let Some(kind) = work.kinds.get(number).cloned() else {
            break;
        };
        match kind {
            Kind::Part(_) | Kind::Product(..) => {
                let fact = unknown_number(work.problem.facts.len());
                work.problem.strict.insert(fact);
                work.problem.facts.push(Lin::unknown(unknown));
            }
            Kind::Atom(value) => {
                if let Some(top) = work.bounded.get(&unknown) {
                    let bound = Lin::constant(top.clone()).minus(&Lin::unknown(unknown));
                    work.problem.facts.push(bound);
                } else if let Some(top) = work.open_top(kernel, &value, Sign::Unsigned)? {
                    let bound = top.shifted(-1).minus(&Lin::unknown(unknown));
                    work.problem.facts.push(bound);
                }
            }
            Kind::Signed(_) => {
                if let Some(top) = work.bounded.get(&unknown) {
                    let bound = Lin::constant(top.clone()).minus(&Lin::unknown(unknown));
                    work.problem.facts.push(bound);
                }
            }
            Kind::Int(value) => {
                if let Some(half) = work.open_top(kernel, &value, Sign::Signed)? {
                    let integer = either_sign(unknown);
                    work.problem.facts.push(integer.plus(&half));
                    work.problem.facts.push(half.shifted(-1).minus(&integer));
                }
            }
            Kind::Sub(..)
            | Kind::Half(_)
            | Kind::Max(_)
            | Kind::Min(_)
            | Kind::Minus
            | Kind::Quotient(..) => {}
        }
    }
    work.problem.unknowns = u32::try_from(work.kinds.len()).unwrap_or(u32::MAX);
    Ok(Some(work.problem))
}

/// Reads a type as a proposition of the fragment: `NaturalLessOrEqual`, `NaturalLess`, `Equal` at
/// `Natural`, `IntegerLessOrEqual`, `IntegerLess`, `Equal` at `Integer`, `PartLessOrEqual`, `PartLess`, `Equal` at
/// `Part`, and `Not` of one of those, written or computed to. The orders of `Integer` are functions
/// with a body, so each is read where its call stands, before it unfolds. An
/// `Equal` at another type, and its `Not`, state no fact. What they say of
/// numbers is stated by hypotheses the checker makes, each with its proof:
/// they are among the hypotheses the hole holds, after those of the scope,
/// and are read here as any other is (`lang.md` 3.1).
fn proposition<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<Option<Prop>, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = read_proposition(kernel, ty);
    leave(kernel);
    found
}

fn read_proposition<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<Prop>, Refusal> {
    let builtins = lus_core::signature::Signature::builtins(kernel.signature);
    // A head that is no goal form is computed one call at a time, and read
    // as soon as it is one: `Misses(.Sum, a, b)` on an unsigned type is
    // `Not(Fits(.Sum, a, b))`, and `Not` is read before it computes to a
    // function type (`lang.md` 3.1).
    let mut stops = orders(kernel).to_vec();
    stops.push(builtins.global(Known::PreludeNot));
    let normal = whnf_to(kernel, ty, &stops)?;
    if is_not(kernel, &normal)
        && let ValueKind::Global(_, spine, ..) = normal.kind()
        && let [Elim::App(args)] = spine.as_slice()
        && let [inner] = args.as_slice()
    {
        // `Not(Not(P))` is `P`: a proposition of the fragment is decidable,
        // so the two say the same (`lang.md` 3.1).
        let twice = whnf_to(kernel, inner, &stops)?;
        if is_not(kernel, &twice)
            && let ValueKind::Global(_, spine, ..) = twice.kind()
            && let [Elim::App(args)] = spine.as_slice()
            && let [claim] = args.as_slice()
        {
            return proposition(kernel, claim);
        }
        return Ok(match proposition(kernel, inner)? {
            Some(Prop::Not(_)) | None => None,
            Some(prop) => Some(Prop::Not(Box::new(prop))),
        });
    }
    let prop = match normal.kind() {
        ValueKind::Global(id, spine, ..)
            if Some(*id) == builtins.global(Known::PreludeIntegerLessOrEqual)
                || Some(*id) == builtins.global(Known::PreludeIntegerLess) =>
        {
            match spine.as_slice() {
                [Elim::App(args)] => match args.as_slice() {
                    [x, y] if Some(*id) == builtins.global(Known::PreludeIntegerLessOrEqual) => {
                        Some(Prop::IntLe(x.clone(), y.clone()))
                    }
                    [x, y] => Some(Prop::IntLt(x.clone(), y.clone())),
                    _ => None,
                },
                _ => None,
            }
        }
        // `NaturalLessOrEqual(a, b)` is read at its call, before it unfolds by
        // recursion, and `NaturalLess(a, b)` at its call as
        // `NaturalLessOrEqual(.Successor(a), b)`: at two closed numbers the step
        // that unfolds either is `Unit` or `Empty` (`lang.md` 2.11).
        ValueKind::Global(id, spine, ..)
            if Some(*id) == builtins.global(Known::PreludeNaturalLessOrEqual)
                || Some(*id) == builtins.global(Known::PreludeNaturalLess) =>
        {
            match (
                spine.as_slice(),
                builtins.ctor(Known::PreludeNaturalSuccessor),
            ) {
                ([Elim::App(args)], succ) => match args.as_slice() {
                    [a, b] if Some(*id) == builtins.global(Known::PreludeNaturalLessOrEqual) => {
                        Some(Prop::Le(a.clone(), b.clone()))
                    }
                    [a, b] => succ.map(|succ| {
                        let above = Value::new(ValueKind::ctor(succ, few![a.clone()]));
                        Prop::Le(above, b.clone())
                    }),
                    _ => None,
                },
                _ => None,
            }
        }
        ValueKind::TypeCon(id, args, ..) if Some(*id) == builtins.type_con(Known::PreludeEqual) => {
            match args.as_slice() {
                [of, a, b] => {
                    let of = whnf(kernel, of)?;
                    match of.kind() {
                        ValueKind::TypeCon(nat, _, ..)
                            if Some(*nat) == builtins.type_con(Known::PreludeNatural) =>
                        {
                            Some(Prop::Eq(a.clone(), b.clone()))
                        }
                        ValueKind::TypeCon(int, _, ..)
                            if Some(*int) == builtins.type_con(Known::PreludeInteger) =>
                        {
                            Some(Prop::IntEq(a.clone(), b.clone()))
                        }
                        ValueKind::TypeCon(part, args, ..)
                            if Some(*part) == builtins.type_con(Known::MemoryPart)
                                && args.is_empty() =>
                        {
                            Some(Prop::PartEq(a.clone(), b.clone()))
                        }
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        // The orders of parts are read where their call stands, before it
        // unfolds to its cross products (`lang.md` 3.1).
        ValueKind::Global(id, spine, ..)
            if Some(*id) == builtins.global(Known::MemoryPartLessOrEqual)
                || Some(*id) == builtins.global(Known::MemoryPartLess) =>
        {
            match spine.as_slice() {
                [Elim::App(args)] => match args.as_slice() {
                    [p, q] if Some(*id) == builtins.global(Known::MemoryPartLessOrEqual) => {
                        Some(Prop::PartLe(p.clone(), q.clone()))
                    }
                    [p, q] => Some(Prop::PartLt(p.clone(), q.clone())),
                    _ => None,
                },
                _ => None,
            }
        }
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
    /// Reads a hypothesis `function (g: G) -> R` as a guarded fact
    /// (`lang.md` 3.1). It has one parameter. `G` is `NaturalLess` or `NaturalLessOrEqual` over `Natural`
    /// or `Integer`, and the guard is `G` said as "at least zero". `R` is `NaturalLess`,
    /// `NaturalLessOrEqual` or `Equal` over `Natural` or `Integer` and says nothing of `g`, and its
    /// facts, none strict, are the terms. The two sides of `G` are read
    /// first, then those of `R`, and the guarded fact is stated after what
    /// they stated on the way. A type of any other form states nothing and
    /// makes no unknown.
    fn guarded_by<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        ty: &Value,
    ) -> Result<(), Refusal> {
        let normal = whnf(kernel, ty)?;
        let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
            return Ok(());
        };
        let list = binders(kernel, telescope, Origin::CHECKER)?;
        let [binder] = list.as_slice() else {
            return Ok(());
        };
        let premise = binder_type(kernel, telescope, binder, &[])?;
        // The result says nothing of the proof it is given when it is one
        // type under two proofs.
        let one = eval::placeholders(kernel, 1, Origin::CHECKER)?;
        let other = eval::placeholders(kernel, 1, Origin::CHECKER)?;
        let result = open(kernel, closure, &fresh(one, 1), Origin::CHECKER)?;
        let again = open(kernel, closure, &fresh(other, 1), Origin::CHECKER)?;
        if !crate::conv::conv(kernel, self.depth, &result, &again)? {
            return Ok(());
        }
        let (Some(when), Some(then)) = (
            proposition(kernel, &premise)?,
            proposition(kernel, &result)?,
        ) else {
            return Ok(());
        };
        if !matches!(when, Prop::Le(..) | Prop::IntLe(..) | Prop::IntLt(..))
            || !matches!(
                then,
                Prop::Le(..) | Prop::Eq(..) | Prop::IntLe(..) | Prop::IntLt(..) | Prop::IntEq(..)
            )
        {
            return Ok(());
        }
        let guard = match &when {
            Prop::Le(a, b) => {
                let (a, b) = (self.term(kernel, a)?, self.term(kernel, b)?);
                b.minus(&a)
            }
            Prop::IntLe(x, y) => {
                let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                y.minus(&x)
            }
            Prop::IntLt(x, y) => {
                let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                y.minus(&x).shifted(-1)
            }
            _ => return Ok(()),
        };
        let then = match &then {
            Prop::Le(c, d) => {
                let (c, d) = (self.term(kernel, c)?, self.term(kernel, d)?);
                vec![d.minus(&c)]
            }
            Prop::Eq(c, d) => {
                let (c, d) = (self.term(kernel, c)?, self.term(kernel, d)?);
                vec![c.minus(&d), d.minus(&c)]
            }
            Prop::IntLe(x, y) => {
                let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                vec![y.minus(&x)]
            }
            Prop::IntLt(x, y) => {
                let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                vec![y.minus(&x).shifted(-1)]
            }
            Prop::IntEq(x, y) => {
                let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                vec![x.minus(&y), y.minus(&x)]
            }
            _ => return Ok(()),
        };
        self.problem.guarded.push(Guarded { guard, then });
        Ok(())
    }

    /// States a proposition as facts: `NaturalLessOrEqual(a, b)` is `b - a >= 0`, `Equal` is
    /// two of those, `Not(NaturalLessOrEqual(a, b))` is `a - b - 1 >= 0`, and `Not(Equal(a, b))`
    /// is `a - b != 0`.
    ///
    /// Over parts nothing is added to make an order strict: `PartLess(p, q)`
    /// is the strict fact `q - p > 0`, `Not(PartLessOrEqual(p, q))` is `p - q > 0`,
    /// and `Not(PartLess(p, q))` is `p - q >= 0`. `Equal(p, q)` is `t >= 0` and
    /// then `-t >= 0`, with `t` the whole term of `p - q`. The two sides are
    /// read as they are written, `p` and then `q`, whichever is taken from
    /// the other.
    ///
    /// Over `Integer` the facts are those of `Natural`: `IntegerLessOrEqual(x, y)` is
    /// `y - x >= 0`, `IntegerLess(x, y)` is `y - x - 1 >= 0`, and their negations
    /// are `x - y - 1 >= 0` and `x - y >= 0`.
    fn state<S: Terms>(&mut self, kernel: &mut Kernel<'_, S>, prop: &Prop) -> Result<(), Refusal> {
        match prop {
            Prop::PartLe(p, q) => {
                let (p, q) = (self.part(kernel, p)?, self.part(kernel, q)?);
                self.problem.facts.push(q.minus(&p).whole());
            }
            Prop::PartLt(p, q) => {
                let (p, q) = (self.part(kernel, p)?, self.part(kernel, q)?);
                self.strict(q.minus(&p).whole());
            }
            Prop::PartEq(p, q) => {
                let (p, q) = (self.part(kernel, p)?, self.part(kernel, q)?);
                let fact = p.minus(&q).whole();
                self.problem.facts.push(fact.clone());
                self.problem.facts.push(Lin::default().minus(&fact));
            }
            Prop::Le(a, b) => {
                let (a, b) = (self.term(kernel, a)?, self.term(kernel, b)?);
                self.problem.facts.push(b.minus(&a));
            }
            Prop::Eq(a, b) => {
                let (a, b) = (self.term(kernel, a)?, self.term(kernel, b)?);
                self.problem.facts.push(a.minus(&b));
                self.problem.facts.push(b.minus(&a));
            }
            Prop::IntLe(x, y) => {
                let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                self.problem.facts.push(y.minus(&x));
            }
            Prop::IntLt(x, y) => {
                let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                self.problem.facts.push(y.minus(&x).shifted(-1));
            }
            Prop::IntEq(x, y) => {
                let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                self.problem.facts.push(x.minus(&y));
                self.problem.facts.push(y.minus(&x));
            }
            Prop::Not(inner) => match inner.as_ref() {
                Prop::IntLe(x, y) => {
                    let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                    self.problem.facts.push(x.minus(&y).shifted(-1));
                }
                Prop::IntLt(x, y) => {
                    let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                    self.problem.facts.push(x.minus(&y));
                }
                Prop::IntEq(x, y) => {
                    let (x, y) = (self.int(kernel, x)?, self.int(kernel, y)?);
                    self.problem.differ.push(x.minus(&y));
                }
                Prop::Le(a, b) => {
                    let (a, b) = (self.term(kernel, a)?, self.term(kernel, b)?);
                    self.problem.facts.push(a.minus(&b).shifted(-1));
                }
                Prop::Eq(a, b) => {
                    let (a, b) = (self.term(kernel, a)?, self.term(kernel, b)?);
                    self.problem.differ.push(a.minus(&b));
                }
                Prop::PartLe(p, q) => {
                    let (p, q) = (self.part(kernel, p)?, self.part(kernel, q)?);
                    self.strict(p.minus(&q).whole());
                }
                Prop::PartLt(p, q) => {
                    let (p, q) = (self.part(kernel, p)?, self.part(kernel, q)?);
                    self.problem.facts.push(p.minus(&q).whole());
                }
                Prop::PartEq(p, q) => {
                    let (p, q) = (self.part(kernel, p)?, self.part(kernel, q)?);
                    self.problem.differ.push(p.minus(&q).whole());
                }
                Prop::Not(_) => {}
            },
        }
        Ok(())
    }

    /// States `fact` as a strict fact.
    fn strict(&mut self, fact: Lin) {
        let number = unknown_number(self.problem.facts.len());
        self.problem.strict.insert(number);
        self.problem.facts.push(fact);
    }

    /// A value of type `Part` as a term over rationals: a literal is its
    /// fraction, `part_sum` the sum, `part_half` the half, and `part_product`
    /// with a literal on one side the multiple of the other side. A
    /// `part_product` of two parts that are not literals is one unknown, and
    /// anything else is an atom (`lang.md` 3.1).
    fn part<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Result<Frac, Refusal> {
        enter(kernel, Origin::CHECKER)?;
        let found = self.read_part(kernel, value);
        leave(kernel);
        found
    }

    fn read_part<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Result<Frac, Refusal> {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        // A part that computes to a spelling over closed numbers is that
        // fraction (`lang.md` 2.10).
        if let Some((top, bottom)) = crate::forms::part_fraction(kernel, value)?
            && let Some(literal) = literal(&top, &bottom)
        {
            return Ok(Frac::constant(literal));
        }
        // The functions over parts are read where their call stands, before
        // they unfold.
        let normal = whnf_to(
            kernel,
            value,
            &[
                builtins.global(Known::MemoryPartSum),
                builtins.global(Known::MemoryPartHalf),
                builtins.global(Known::MemoryPartProduct),
            ],
        )?;
        if let ValueKind::Global(id, spine, ..) = normal.kind()
            && let [Elim::App(args)] = spine.as_slice()
        {
            let id = Some(*id);
            match args.as_slice() {
                [p, q] if id == builtins.global(Known::MemoryPartSum) => {
                    let p = self.part(kernel, p)?;
                    let q = self.part(kernel, q)?;
                    return Ok(p.plus(&q));
                }
                [of] if id == builtins.global(Known::MemoryPartHalf) => {
                    let of = self.part(kernel, of)?;
                    let half = Ratio::lowest(BigInt::from(1u32), BigInt::from(2u32));
                    return Ok(of.times(&half));
                }
                [outer, inner] if id == builtins.global(Known::MemoryPartProduct) => {
                    return self.product(kernel, outer, inner);
                }
                _ => {}
            }
        }
        for (number, kind) in self.kinds.iter().enumerate() {
            if let Kind::Part(earlier) = kind
                && crate::conv::conv(kernel, self.depth, earlier, &normal)?
            {
                return Ok(Frac::unknown(unknown_number(number)));
            }
        }
        Ok(Frac::unknown(self.fresh_part(Kind::Part(normal))))
    }

    /// `part_product(outer, inner)`: with a literal on one side, the other side
    /// times it. Otherwise one unknown, the one of an earlier product of
    /// arguments convertible with these, in either order, since a product
    /// does not depend on the order of its parts, or a new one. The
    /// arguments of a product that is an unknown are not read: the problem
    /// says nothing of what it is a product of (`lang.md` 3.1).
    fn product<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        outer: &Value,
        inner: &Value,
    ) -> Result<Frac, Refusal> {
        if let Some((top, bottom)) = crate::forms::part_fraction(kernel, outer)?
            && let Some(by) = literal(&top, &bottom)
        {
            return Ok(self.part(kernel, inner)?.times(&by));
        }
        if let Some((top, bottom)) = crate::forms::part_fraction(kernel, inner)?
            && let Some(by) = literal(&top, &bottom)
        {
            return Ok(self.part(kernel, outer)?.times(&by));
        }
        let left = whnf(kernel, outer)?;
        let right = whnf(kernel, inner)?;
        for (number, kind) in self.kinds.iter().enumerate() {
            let Kind::Product(first, second) = kind else {
                continue;
            };
            let same = crate::conv::conv(kernel, self.depth, first, &left)?
                && crate::conv::conv(kernel, self.depth, second, &right)?;
            let swapped = !same
                && crate::conv::conv(kernel, self.depth, first, &right)?
                && crate::conv::conv(kernel, self.depth, second, &left)?;
            if same || swapped {
                return Ok(Frac::unknown(unknown_number(number)));
            }
        }
        Ok(Frac::unknown(self.fresh_part(Kind::Product(left, right))))
    }

    /// A new unknown of the rational sort.
    fn fresh_part(&mut self, kind: Kind) -> u32 {
        let unknown = self.fresh(kind);
        self.problem.rational.insert(unknown);
        unknown
    }

    /// A value of type `Natural` as a linear term: literals, `zero`, `successor`,
    /// `natural_sum`, `truncated_difference`, `half`, `natural_minimum`, `natural_maximum`, `natural` of a literal, and `natural_product`, `natural_total_quotient`, `natural_total_remainder`
    /// and `modulo` by a literal are read, and `power_of_two` at a closed `w` is a
    /// number. Anything else is read through its definition where
    /// conversion reduces it, and is an atom where it is stuck
    /// (`lang.md` 3.1).
    fn term<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Result<Lin, Refusal> {
        enter(kernel, Origin::CHECKER)?;
        let found = self.read_term(kernel, value);
        leave(kernel);
        found
    }

    fn read_term<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Result<Lin, Refusal> {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        // A number first: a call all of whose arguments compute to closed
        // numbers is the number it computes to, before any other rule.
        if closed_call(kernel, &self.cx, value)?
            && let Some(number) = number(kernel, &self.cx, value)?
        {
            return Ok(Lin::constant(BigInt::from(number)));
        }
        match value.kind() {
            ValueKind::Nat(number) => return Ok(Lin::constant(BigInt::from(number.clone()))),
            // A chain of `.Successor` is one number added, read in a loop: the
            // closed length of a long list is a chain as long as the list.
            ValueKind::Ctor(id, args, ..)
                if Some(*id) == builtins.ctor(Known::PreludeNaturalSuccessor) =>
            {
                if let [pred] = args.as_slice() {
                    let mut count = 1i64;
                    let mut pred = pred.clone();
                    let heads = rule_heads(builtins);
                    loop {
                        // What a rule reads as it is written is read so, as
                        // `read_term` would, and only a computed `.Successor` is
                        // peeled here.
                        if matches!(pred.kind(), ValueKind::Nat(_))
                            || is_call_of(&pred, &heads)
                            || (closed_call(kernel, &self.cx, &pred)?
                                && number(kernel, &self.cx, &pred)?.is_some())
                        {
                            break;
                        }
                        crate::eval::step(kernel, Origin::CHECKER)?;
                        let next = whnf_to(kernel, &pred, &heads)?;
                        match next.kind() {
                            ValueKind::Ctor(id, args, ..)
                                if Some(*id) == builtins.ctor(Known::PreludeNaturalSuccessor) =>
                            {
                                match args.as_slice() {
                                    [inner] => {
                                        count = count.saturating_add(1);
                                        pred = inner.clone();
                                    }
                                    _ => break,
                                }
                            }
                            _ => break,
                        }
                    }
                    return Ok(self.term(kernel, &pred)?.shifted(count));
                }
            }
            ValueKind::Ctor(id, args, ..)
                if Some(*id) == builtins.ctor(Known::PreludeNaturalZero) && args.is_empty() =>
            {
                return Ok(Lin::default());
            }
            ValueKind::Global(id, spine, ..) => {
                if let [Elim::App(args)] = spine.as_slice() {
                    let id = Some(*id);
                    match args.as_slice() {
                        [a, b] if id == builtins.global(Known::PreludeNaturalSum) => {
                            let a = self.term(kernel, a)?;
                            let b = self.term(kernel, b)?;
                            return Ok(a.plus(&b));
                        }
                        [a, b] if id == builtins.global(Known::PreludeTruncatedDifference) => {
                            return self.sub(kernel, a, b);
                        }
                        // `natural_difference(a, b, fits)` is `a - b`, and
                        // `fits` says `b <= a`: one fact of what is being
                        // read, stated where it is met (`lang.md` 3.1).
                        [a, b, _] if id == builtins.global(Known::PreludeNaturalDifference) => {
                            // Of two closed numbers it is the number it
                            // computes to, and states nothing.
                            if let (Some(a), Some(b)) =
                                (number(kernel, &self.cx, a)?, number(kernel, &self.cx, b)?)
                            {
                                let difference = BigInt::from(a) - BigInt::from(b);
                                return Ok(Lin::constant(difference.max(BigInt::from(0u8))));
                            }
                            let a = self.term(kernel, a)?;
                            let b = self.term(kernel, b)?;
                            let difference = a.minus(&b);
                            self.problem.facts.push(difference.clone());
                            return Ok(difference);
                        }
                        [of] if id == builtins.global(Known::PreludeHalf) => {
                            return self.half(kernel, of);
                        }
                        [a, b] if id == builtins.global(Known::PreludeNaturalMinimum) => {
                            return self.extreme(kernel, a, b, false);
                        }
                        [a, b] if id == builtins.global(Known::PreludeNaturalMaximum) => {
                            return self.extreme(kernel, a, b, true);
                        }
                        [a, b] if id == builtins.global(Known::PreludeNaturalProduct) => {
                            return self.times(kernel, value, a, b);
                        }
                        [a, k] if id == builtins.global(Known::PreludeNaturalTotalQuotient) => {
                            return self.divided(kernel, value, a, k, Share::Quotient);
                        }
                        [a, k] if id == builtins.global(Known::PreludeNaturalTotalRemainder) => {
                            return self.divided(kernel, value, a, k, Share::Remainder);
                        }
                        [x, m] if id == builtins.global(Known::PreludeModulo) => {
                            return self.floored(kernel, value, x, m, Share::Remainder);
                        }
                        [of] if id == builtins.global(Known::MemorySize) => {
                            return self.size(kernel, value, of);
                        }
                        [of] if id == builtins.global(Known::PreludeDepth) => {
                            return self.depth(kernel, value, of);
                        }
                        [_] if id == builtins.global(Known::MemoryAlign) => {
                            return self.align(kernel, value);
                        }
                        // `natural` of a literal is that literal, and of anything
                        // else an atom with the bound of its type.
                        [.., machine] if id == builtins.global(Known::FixedIntegersNatural) => {
                            if let Some((ty, bits)) = integers::literal(kernel, machine)?
                                && ty.sign == Sign::Unsigned
                            {
                                return Ok(Lin::constant(BigInt::from(bits)));
                            }
                            return self.atom(kernel, value);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        // A call of a function a rule reads that the rule did not read is
        // read through its definition.
        if is_call_of(value, &rule_heads(builtins)) {
            return self.through_definition(kernel, value);
        }
        // Any other term is computed as conversion computes it, as far as
        // a call of a function a rule reads.
        let normal = whnf_to(kernel, value, &rule_heads(builtins))?;
        self.computed(kernel, value, &normal)
    }

    /// A call of a function the table of 3.1 names, written as `value`, of
    /// type `Natural`, that no rule of the table read. It is read through its
    /// definition where conversion reduces it: one step of computation,
    /// read again by its head. A `bitwise` takes no step: it is an atom
    /// wherever it is not closed (`lang.md` 3.1).
    fn through_definition<S: Terms>(&mut self, kernel: &mut Kernel<'_, S>, value: &Value) -> Read {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        if is_call_of(value, &[builtins.global(Known::PreludeBitwise)]) {
            return self.atom(kernel, value);
        }
        match unfold_once_to(kernel, value, &rule_heads(builtins))? {
            Some(normal) => self.computed(kernel, value, &normal),
            None => self.atom(kernel, value),
        }
    }

    /// `normal`, which `value` of type `Natural` computes to as far as a call of
    /// a function a rule reads, read by its head: a literal, a `.Successor`, a
    /// `.Zero` or such a call. Conversion computes nothing else further: a
    /// `match` that waits on what is no constructor, or a variable or a
    /// declared function at the head. Then the call is stuck, and is the
    /// atom it was written as (`lang.md` 3.1).
    fn computed<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        normal: &Value,
    ) -> Read {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        match normal.kind() {
            ValueKind::Nat(_) => self.term(kernel, normal),
            ValueKind::Ctor(id, args, ..)
                if (Some(*id) == builtins.ctor(Known::PreludeNaturalSuccessor)
                    && args.len() == 1)
                    || (Some(*id) == builtins.ctor(Known::PreludeNaturalZero)
                        && args.is_empty()) =>
            {
                self.term(kernel, normal)
            }
            _ if is_call_of(normal, &rule_heads(builtins)) => self.term(kernel, normal),
            _ => self.atom(kernel, value),
        }
    }

    /// `natural_product(a, b)`, written as `value`: with a literal on one side, the
    /// term of the other side times it. With none it is read through its
    /// definition, and is an atom where `a` is no constructor
    /// (`lang.md` 3.1).
    fn times<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        a: &Value,
        b: &Value,
    ) -> Read {
        if let Some(by) = number(kernel, &self.cx, a)? {
            return Ok(self.term(kernel, b)?.times(&BigInt::from(by)));
        }
        if let Some(by) = number(kernel, &self.cx, b)? {
            return Ok(self.term(kernel, a)?.times(&BigInt::from(by)));
        }
        self.through_definition(kernel, value)
    }

    /// `natural_total_quotient(a, k)` or `natural_total_remainder(a, k)`, written as `value`. By a literal above
    /// zero the two share one unknown `q` with `a - k*q >= 0` and
    /// `k*q - a + k - 1 >= 0`: the quotient is `q` and the remainder
    /// `a - k*q`. By zero the quotient is `0`, and `a` is not read, and the
    /// remainder is the term of `a`. By what is no literal the call is read
    /// through its definition, and is an atom where that is stuck
    /// (`lang.md` 3.1).
    fn divided<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        a: &Value,
        k: &Value,
        share: Share,
    ) -> Read {
        let Some(by) = number(kernel, &self.cx, k)? else {
            return self.through_definition(kernel, value);
        };
        if by == BigUint::ZERO {
            return match share {
                Share::Quotient => Ok(Lin::default()),
                Share::Remainder => self.term(kernel, a),
            };
        }
        // A call on two closed numbers computes to one: it is a literal.
        if let Some(whole) = number(kernel, &self.cx, a)? {
            return Ok(Lin::constant(BigInt::from(match share {
                Share::Quotient => whole / by,
                Share::Remainder => whole % by,
            })));
        }
        let by = BigInt::from(by);
        let whole = self.term(kernel, a)?;
        let (q, made) = self.quotient(kernel, Rounding::Nat, a, &by)?;
        if made {
            self.between(&whole, &q, &by);
        }
        Ok(match share {
            Share::Quotient => q,
            Share::Remainder => whole.minus(&q.times(&by)),
        })
    }

    /// States that `q` is `whole` divided by `by` and rounded down:
    /// `whole - by*q >= 0`, then `by*q - whole + by - 1 >= 0`.
    fn between(&mut self, whole: &Lin, q: &Lin, by: &BigInt) {
        let multiple = q.times(by);
        self.problem.facts.push(whole.minus(&multiple));
        let room = Lin::constant(by - 1u32);
        self.problem.facts.push(multiple.minus(whole).plus(&room));
    }

    /// The quotient of `of` by `by`, which is above zero, of the kind
    /// `rounding`: the one of an earlier division of that kind, of what
    /// converts with `of`, by the same number, or a new one. True when it is
    /// new, and then its facts are still to state. What is divided was read
    /// before, so its unknowns have lower numbers. A quotient of a `Natural` is
    /// one unknown, and one of an `Integer` is the difference of two, numbered
    /// together (`lang.md` 3.1).
    fn quotient<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        rounding: Rounding,
        of: &Value,
        by: &BigInt,
    ) -> Result<(Lin, bool), Refusal> {
        let signed = rounding != Rounding::Nat;
        let mut found = None;
        for (number, kind) in self.kinds.iter().enumerate() {
            if let Kind::Quotient(earlier, divided, divisor) = kind
                && *earlier == rounding
                && divisor == by
                && crate::conv::conv(kernel, self.depth, divided, of)?
            {
                found = Some(unknown_number(number));
                break;
            }
        }
        let made = found.is_none();
        let first = match found {
            Some(first) => first,
            None => {
                let first = self.fresh(Kind::Quotient(rounding, of.clone(), by.clone()));
                if signed {
                    self.fresh(Kind::Minus);
                }
                first
            }
        };
        let q = if signed {
            either_sign(first)
        } else {
            Lin::unknown(first)
        };
        Ok((q, made))
    }

    /// `floored_quotient(x, m)` or `modulo(x, m)`, written as `value`. By a
    /// literal above zero the two share one quotient `q`, of either sign,
    /// with the two facts of a `natural_total_quotient`: the first is `q` and the second, a
    /// `Natural`, is `x - m*q`. By zero, and by what is no literal, no rule
    /// reads either: each is read through its definition, and is an atom of
    /// its type where `x` is no constructor (`lang.md` 3.1).
    fn floored<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        x: &Value,
        m: &Value,
        share: Share,
    ) -> Read {
        let by = match number(kernel, &self.cx, m)? {
            Some(by) if by != BigUint::ZERO => BigInt::from(by),
            _ => {
                return match share {
                    Share::Quotient => self.int_through_definition(kernel, value),
                    Share::Remainder => self.through_definition(kernel, value),
                };
            }
        };
        // A call on two closed numbers computes to one: it is a literal.
        if let Some(whole) = closed_int(kernel, &self.cx, x)? {
            let down = floor_div(&whole, &by);
            return Ok(Lin::constant(match share {
                Share::Quotient => down,
                Share::Remainder => whole - down * by,
            }));
        }
        let whole = self.int(kernel, x)?;
        let (q, made) = self.quotient(kernel, Rounding::Down, x, &by)?;
        if made {
            self.between(&whole, &q, &by);
        }
        Ok(match share {
            Share::Quotient => q,
            Share::Remainder => whole.minus(&q.times(&by)),
        })
    }

    /// `integer_total_quotient(x, k)` or `integer_total_remainder(x, k)`, written as `value`. By a literal
    /// that is not zero, `n` from zero, the two share one quotient `q` of
    /// `x` by `n`, of either sign, with two guarded facts: when `x >= 0`,
    /// `x - n*q >= 0` and `n*q - x + n - 1 >= 0`, and when `-x - 1 >= 0`,
    /// `n*q - x >= 0` and `x - n*q + n - 1 >= 0`. The quotient is `q` by a
    /// literal above zero and `-q` by one below, and the remainder is
    /// `x - n*q`. By zero the quotient is `0`, and `x` is not read, and the
    /// remainder is the term of `x`. By what is no literal the call is read
    /// through its definition, and is an atom where that is stuck
    /// (`lang.md` 3.1).
    fn towards_zero<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        x: &Value,
        k: &Value,
        share: Share,
    ) -> Read {
        let Some(by) = closed_int(kernel, &self.cx, k)? else {
            return self.int_through_definition(kernel, value);
        };
        if by == BigInt::ZERO {
            return match share {
                Share::Quotient => Ok(Lin::default()),
                Share::Remainder => self.int(kernel, x),
            };
        }
        // A call on two closed numbers computes to one: it is a literal.
        // The division of whole numbers here rounds towards zero, and its
        // remainder has the sign of what is divided.
        if let Some(whole) = closed_int(kernel, &self.cx, x)? {
            return Ok(Lin::constant(match share {
                Share::Quotient => whole / by,
                Share::Remainder => whole % by,
            }));
        }
        let distance = BigInt::from(by.magnitude().clone());
        let whole = self.int(kernel, x)?;
        let (q, made) = self.quotient(kernel, Rounding::Zero, x, &distance)?;
        let multiple = q.times(&distance);
        if made {
            let room = Lin::constant(&distance - 1u32);
            self.problem.guarded.push(Guarded {
                guard: whole.clone(),
                then: vec![whole.minus(&multiple), multiple.minus(&whole).plus(&room)],
            });
            self.problem.guarded.push(Guarded {
                guard: Lin::default().minus(&whole).shifted(-1),
                then: vec![multiple.minus(&whole), whole.minus(&multiple).plus(&room)],
            });
        }
        Ok(match share {
            Share::Quotient if by < BigInt::ZERO => Lin::default().minus(&q),
            Share::Quotient => q,
            Share::Remainder => whole.minus(&multiple),
        })
    }

    /// `integer_product(x, y)`, written as `value`: with a literal on one side, of
    /// either sign, the term of the other side times it. With none it is
    /// read through its definition, and is an atom where that is stuck
    /// (`lang.md` 3.1).
    fn int_times<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        x: &Value,
        y: &Value,
    ) -> Read {
        if let Some(by) = closed_int(kernel, &self.cx, x)? {
            return Ok(self.int(kernel, y)?.times(&by));
        }
        if let Some(by) = closed_int(kernel, &self.cx, y)? {
            return Ok(self.int(kernel, x)?.times(&by));
        }
        self.int_through_definition(kernel, value)
    }

    /// A value of type `Integer` as a linear term, which may be below zero: the
    /// literals, `.NonNegative(n)`, `signed_difference`, `integer_negation`, `integer_sum`, `integer_difference`,
    /// `integer_product`, `integer_total_quotient`, `integer_total_remainder` and `floored_quotient` by a literal, an
    /// `integer_operation` at a closed `operation` and `integer(x)` at a closed sign and width
    /// are read. Anything else is read through its definition where
    /// conversion reduces it, and is an atom where it is stuck
    /// (`lang.md` 3.1).
    fn int<S: Terms>(&mut self, kernel: &mut Kernel<'_, S>, value: &Value) -> Read {
        enter(kernel, Origin::CHECKER)?;
        let found = self.read_int(kernel, value);
        leave(kernel);
        found
    }

    fn read_int<S: Terms>(&mut self, kernel: &mut Kernel<'_, S>, value: &Value) -> Read {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        // A number first, as for a `Natural`: `floored_quotient(5, 0)` is the number
        // the function gives.
        if closed_call(kernel, &self.cx, value)?
            && let Some(number) = closed_int(kernel, &self.cx, value)?
        {
            return Ok(Lin::constant(number));
        }
        if let Some(read) = self.int_ctor(kernel, value)? {
            return Ok(read);
        }
        if let ValueKind::Global(id, spine, ..) = value.kind()
            && let [Elim::App(args)] = spine.as_slice()
        {
            let id = Some(*id);
            match args.as_slice() {
                [a, b] if id == builtins.global(Known::PreludeSignedDifference) => {
                    let a = self.term(kernel, a)?;
                    let b = self.term(kernel, b)?;
                    return Ok(a.minus(&b));
                }
                [x] if id == builtins.global(Known::PreludeIntegerNegation) => {
                    return Ok(Lin::default().minus(&self.int(kernel, x)?));
                }
                [x, y] if id == builtins.global(Known::PreludeIntegerSum) => {
                    let x = self.int(kernel, x)?;
                    let y = self.int(kernel, y)?;
                    return Ok(x.plus(&y));
                }
                // `integer_difference(x, y)` is read by its rule, `x - y`, and not
                // through its body (`lang.md` 3.1).
                [x, y] if id == builtins.global(Known::PreludeIntegerDifference) => {
                    let x = self.int(kernel, x)?;
                    let y = self.int(kernel, y)?;
                    return Ok(x.minus(&y));
                }
                [x, y] if id == builtins.global(Known::PreludeIntegerProduct) => {
                    return self.int_times(kernel, value, x, y);
                }
                [x, k] if id == builtins.global(Known::PreludeIntegerTotalQuotient) => {
                    return self.towards_zero(kernel, value, x, k, Share::Quotient);
                }
                [x, k] if id == builtins.global(Known::PreludeIntegerTotalRemainder) => {
                    return self.towards_zero(kernel, value, x, k, Share::Remainder);
                }
                [x, m] if id == builtins.global(Known::PreludeFlooredQuotient) => {
                    return self.floored(kernel, value, x, m, Share::Quotient);
                }
                [sign, width, x] if id == builtins.global(Known::FixedIntegersInteger) => {
                    return self.machine_int(kernel, value, sign, width, x);
                }
                _ => {}
            }
        }
        // A call of a function a rule reads that the rule did not read is
        // read through its definition.
        if is_call_of(value, &int_rule_heads(builtins)) {
            return self.int_through_definition(kernel, value);
        }
        // Any other term is computed as conversion computes it, as far as
        // a call of a function a rule reads.
        let normal = whnf_to(kernel, value, &int_rule_heads(builtins))?;
        self.int_computed(kernel, value, &normal)
    }

    /// A call of a function the table of 3.1 names, written as `value`, of
    /// type `Integer`, that no rule of the table read: read through its
    /// definition where conversion reduces it, as one of type `Natural` is
    /// (`lang.md` 3.1).
    fn int_through_definition<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Read {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        match unfold_once_to(kernel, value, &int_rule_heads(builtins))? {
            Some(normal) => self.int_computed(kernel, value, &normal),
            None => self.int_atom(kernel, value),
        }
    }

    /// `normal`, which `value` of type `Integer` computes to as far as a call
    /// of a function a rule reads, read by its head: a constructor of `Integer`
    /// or such a call. Anything else is stuck, and the call is the atom it
    /// was written as (`lang.md` 3.1).
    fn int_computed<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        normal: &Value,
    ) -> Read {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        if let Some(read) = self.int_ctor(kernel, normal)? {
            return Ok(read);
        }
        if is_call_of(normal, &int_rule_heads(builtins)) {
            return self.int(kernel, normal);
        }
        self.int_atom(kernel, value)
    }

    /// The term of a constructor of `Integer`: `.NonNegative(n)` is the term of `n`,
    /// and `.Negative(p)` is `-(p + 1)` over the term of `p`, whether or not
    /// `n` and `p` are closed. Neither makes an unknown of its own
    /// (`lang.md` 3.1). `None` for anything else.
    fn int_ctor<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Result<Option<Lin>, Refusal> {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        let ValueKind::Ctor(id, args, ..) = value.kind() else {
            return Ok(None);
        };
        let [field] = args.as_slice() else {
            return Ok(None);
        };
        if Some(*id) == builtins.ctor(Known::PreludeIntegerNonNegative) {
            return self.term(kernel, field).map(Some);
        }
        if Some(*id) == builtins.ctor(Known::PreludeIntegerNegative) {
            let pred = self.term(kernel, field)?;
            return Ok(Some(Lin::default().minus(&pred).shifted(-1)));
        }
        Ok(None)
    }

    /// `integer(x)` at `sign` and `width`, written as `value`. Of a literal it
    /// is that literal. Of a signed type of `w` bits it is one unknown `u`
    /// less `2^(w - 1)`, and `u` has the bound `2^w - 1 - u >= 0`. Of an
    /// unsigned type it is the term of `natural(x)`, the same unknown with the
    /// same bound: at a width that is not closed it is that unknown still,
    /// with no bound. Where the sign is not closed, and of a signed type
    /// whose width is not closed, it is an atom (`lang.md` 3.1).
    fn machine_int<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        sign: &Value,
        width: &Value,
        x: &Value,
    ) -> Read {
        if let Some((ty, bits)) = integers::literal(kernel, x)? {
            return Ok(Lin::constant(integers::number(ty, bits)));
        }
        let Some(sign) = integers::sign_of(kernel, sign)? else {
            return self.int_atom(kernel, value);
        };
        if sign == Sign::Unsigned {
            let Some(nat) = kernel
                .signature
                .builtins()
                .global(Known::FixedIntegersNatural)
            else {
                return self.int_atom(kernel, value);
            };
            return self.term(kernel, &call(nat, width, x));
        }
        let Some(bits) = integers::width_of(kernel, width)? else {
            return self.int_atom(kernel, value);
        };
        let mut found = None;
        for (number, kind) in self.kinds.iter().enumerate() {
            if let Kind::Signed(earlier) = kind
                && crate::conv::conv(kernel, self.depth, earlier, value)?
            {
                found = Some(unknown_number(number));
                break;
            }
        }
        let highest = BigInt::from(integers::highest(bits));
        let unknown = match found {
            Some(unknown) => unknown,
            None => self.fresh(Kind::Signed(value.clone())),
        };
        // `power_of_two` of the bits below the top one: half of one past the highest
        // pattern of the width.
        let half = (&highest + 1u32) / 2u32;
        self.bounded.entry(unknown).or_insert(highest);
        Ok(Lin::unknown(unknown).minus(&Lin::constant(half)))
    }

    /// The term of an atom of type `Integer`: `u - v`, of the two unknowns of an
    /// earlier atom it converts with, or of two new ones, numbered together.
    /// The problem states no fact of the two, so the term is any integer
    /// (`lang.md` 3.1).
    fn int_atom<S: Terms>(&mut self, kernel: &mut Kernel<'_, S>, value: &Value) -> Read {
        for (number, kind) in self.kinds.iter().enumerate() {
            if let Kind::Int(earlier) = kind
                && crate::conv::conv(kernel, self.depth, earlier, value)?
            {
                return Ok(either_sign(unknown_number(number)));
            }
        }
        let first = self.fresh(Kind::Int(value.clone()));
        self.fresh(Kind::Minus);
        Ok(either_sign(first))
    }

    /// `align(of)`, written as `value`: the number it computes to, where the
    /// layout of `of` computes, and an atom otherwise (`lang.md` 2.10, 3.1).
    fn align<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Result<Lin, Refusal> {
        match crate::eval::closed_number(kernel, value)? {
            Some(number) => Ok(Lin::constant(BigInt::from(number))),
            None => self.atom(kernel, value),
        }
    }

    /// `size(of)`, written as `value`: the size the layout of section 5
    /// gives a closed type, a closed number, and an atom for any other type
    /// (`lang.md` 2.10, 3.1). The size of an array whose element has a closed
    /// size `k` is `k` times its length. The size of any other array is
    /// above zero exactly when its length and the size of its element are
    /// (`lang.md` 2.10, 3.1). So with `e` the term of `size(T)`, the unknown
    /// `s` of `size(Array(T, n))` has two guarded facts: `s - 1 >= 0` gives
    /// `n - 1 >= 0` and `e - 1 >= 0`, and then `n - 1 >= 0` gives
    /// `s - e >= 0`.
    ///
    /// `size(T)` is read first and `n` after it, so their unknowns are
    /// numbered before `s`, even when `s` is an earlier atom.
    fn size<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        of: &Value,
    ) -> Result<Lin, Refusal> {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        let Some(size) = builtins.global(Known::MemorySize) else {
            return self.atom(kernel, value);
        };
        if let Some(number) = crate::eval::closed_number(kernel, value)? {
            return Ok(Lin::constant(BigInt::from(number)));
        }
        let measured = whnf(kernel, of)?;
        let (elem, len) = match measured.kind() {
            ValueKind::Array(elem, len) => (elem.clone(), len.clone()),
            ValueKind::Global(id, spine, ..)
                if Some(*id) == builtins.global(Known::PreludeArray) =>
            {
                match spine.as_slice() {
                    [Elim::App(args)] => match args.as_slice() {
                        [elem, len] => (elem.clone(), len.clone()),
                        _ => return self.atom(kernel, value),
                    },
                    _ => return self.atom(kernel, value),
                }
            }
            _ => return self.atom(kernel, value),
        };
        // An element of a closed size `k` makes the size of the array `k`
        // times its length (section 5).
        if let Some(laid) = size::closed_laid(kernel, &elem)? {
            let n = self.term(kernel, &len)?;
            return Ok(n.times(&BigInt::from(laid.numbers().size)));
        }
        let of_elem = Value::new(ValueKind::Global(size, few![Elim::App(few![elem])], None));
        let e = self.term(kernel, &of_elem)?;
        let n = self.term(kernel, &len)?;
        let before = self.kinds.len();
        let s = self.atom(kernel, value)?;
        if self.kinds.len() > before {
            self.problem.guarded.push(Guarded {
                guard: s.shifted(-1),
                then: vec![n.shifted(-1), e.shifted(-1)],
            });
            self.problem.guarded.push(Guarded {
                guard: n.shifted(-1),
                then: vec![s.minus(&e)],
            });
        }
        Ok(s)
    }

    /// The unknown of an atom: the one of an earlier atom it converts with, or
    /// a new one. An atom whose normal form is `natural(x)` has the bound of the
    /// type of `x`, `power_of_two(w) - 1 - natural(x) >= 0` at a width of `w` bits
    /// (`lang.md` 3.1, "Built in"), whatever spelling it was met under
    /// first: `len_nat(x)`, whose body is `natural(x)`, is bounded when it is
    /// created, and an atom met first under a spelling not seen to be
    /// `natural(..)` is bounded when a `natural(x)` merges into it.
    fn atom<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Result<Lin, Refusal> {
        // A call a rule of computation reads is read as what the rule
        // gives, and read again (`lang.md` 1.5, 3.1).
        if let Some(read) = crate::rewrite::read_by_rule(kernel, self.depth, value)? {
            return self.term(kernel, &read);
        }
        let bound = self.machine_bound(kernel, value)?;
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
        if let Some(bound) = bound {
            self.bounded.entry(unknown).or_insert(bound);
        }
        Ok(Lin::unknown(unknown))
    }

    /// The highest value of the type of `x` when `value` computes to
    /// `natural(x)` of `fixed_integers.lus`: `power_of_two` of the bits of its width, less
    /// one. A width that is not closed gives no number, and no bound.
    ///
    /// The atom is computed as a term of 3.1 is, as far as a function the
    /// table names and no further: an atom `natural_product(a, b)` or `bitwise(..)` is
    /// that call, and no `natural(x)` its body might reach (`lang.md` 3.1).
    fn machine_bound<S: Terms>(
        &self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Result<Option<BigInt>, Refusal> {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        let Some(nat_of) = builtins.global(Known::FixedIntegersNatural) else {
            return Ok(None);
        };
        let normal = whnf_to(kernel, value, &rule_heads(builtins))?;
        let ValueKind::Global(id, spine, ..) = normal.kind() else {
            return Ok(None);
        };
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(None);
        };
        if *id != nat_of {
            return Ok(None);
        }
        let width = match args.as_slice() {
            [width, _] => integers::width_of(kernel, width)?,
            _ => None,
        };
        Ok(width.map(|width| BigInt::from(integers::highest(width))))
    }

    /// The term of one past the highest value of the type of `x` where
    /// `value` computes to `natural(x)`, of an unsigned type, or to
    /// `integer(x)` of a type whose sign is `sign`, signed, and the width of
    /// that type is not closed: `power_of_two(bits(width))` of an unsigned
    /// type and `power_of_two(truncated_difference(bits(width), 1))` of a
    /// signed one, which `range_high` of `fixed_integers.lus` gives. The term is read
    /// as any term, so it is the unknown of an earlier atom it converts with,
    /// or a new one (`lang.md` 3.1, "Built in"). `None` for any other value.
    fn open_top<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        sign: Sign,
    ) -> Result<Option<Lin>, Refusal> {
        let builtins = lus_core::signature::Signature::builtins(kernel.signature);
        let (Some(power), Some(bits), Some(difference)) = (
            builtins.global(Known::PreludePowerOfTwo),
            builtins.global(Known::FixedIntegersBits),
            builtins.global(Known::PreludeTruncatedDifference),
        ) else {
            return Ok(None);
        };
        let head = match sign {
            Sign::Unsigned => builtins.global(Known::FixedIntegersNatural),
            Sign::Signed => builtins.global(Known::FixedIntegersInteger),
        };
        let normal = whnf_to(kernel, value, &rule_heads(builtins))?;
        let ValueKind::Global(id, spine, ..) = normal.kind() else {
            return Ok(None);
        };
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(None);
        };
        if Some(*id) != head {
            return Ok(None);
        }
        let width = match (sign, args.as_slice()) {
            (Sign::Unsigned, [width, _]) => width.clone(),
            (Sign::Signed, [of, width, _]) => {
                if integers::sign_of(kernel, of)? != Some(Sign::Signed) {
                    return Ok(None);
                }
                width.clone()
            }
            _ => return Ok(None),
        };
        if integers::width_of(kernel, &width)?.is_some() {
            return Ok(None);
        }
        let mut count = Value::new(ValueKind::Global(
            bits,
            few![Elim::App(vec![width].into())],
            None,
        ));
        if sign == Sign::Signed {
            let one = Value::new(ValueKind::Nat(BigUint::from(1u32)));
            count = call(difference, &count, &one);
        }
        let top = Value::new(ValueKind::Global(
            power,
            few![Elim::App(vec![count].into())],
            None,
        ));
        self.term(kernel, &top).map(Some)
    }

    /// `truncated_difference(a, b)`: an unknown `d` with `d = a - b` when `a - b >= 0`, and
    /// `d = 0` when `b - a - 1 >= 0`. A `truncated_difference` of arguments convertible with an
    /// earlier one is that one's unknown.
    ///
    /// The arguments are read first, so the unknowns they hold are numbered
    /// even when the `truncated_difference` is an earlier one.
    fn sub<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        a: &Value,
        b: &Value,
    ) -> Result<Lin, Refusal> {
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

    /// `depth(P)`, where it stands in a goal and is no goal form of its own
    /// (`lang.md` 3.6): `ghost` when `P` reaches no bound, that bound when it
    /// reaches one, and the larger of the bounds when it reaches several.
    /// The bounds are read in order, and folded from the first: each next
    /// one makes an unknown `m` of the larger so far `a` and it, `b`, with
    /// `m = a` when `a - b >= 0` and `m = b` when `b - a - 1 >= 0`, as a
    /// truncated `truncated_difference` is read. A part of `P` that nothing computes is one
    /// more bound, `depth` of that part, an atom; where that part is `P`
    /// itself, `depth(P)` is that atom. A bound that is a binder inside `P`
    /// leaves `depth(P)` an atom. A `depth` of a type convertible with an
    /// earlier one is that one's unknown, and its bounds are still read.
    fn depth<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
        of: &Value,
    ) -> Result<Lin, Refusal> {
        let Some(depth) = kernel.signature.builtins().global(Known::PreludeDepth) else {
            return self.atom(kernel, value);
        };
        // Where `depth(P)` stands in a goal it is computed from `P` alone, as
        // the core reads it.
        let reached = depth::reaches(kernel, &self.cx, of, &[])?;
        let mut bounds = Vec::with_capacity(reached.len());
        for (cx, bound) in reached {
            let normal = whnf(kernel, &bound)?;
            // A bound under binders of `P` that names one of them.
            let inside = cx.depth() != self.cx.depth() && !normal.reach().within(self.cx.depth());
            // `depth` of a part that nothing computes is read as an atom of
            // its own, unless that part is `P`: it would be read again.
            let itself = match normal.kind() {
                ValueKind::Global(id, spine, ..) if *id == depth => match spine.as_slice() {
                    [Elim::App(args)] => match args.as_slice() {
                        [part] => crate::conv::conv(kernel, self.depth, part, of)?,
                        _ => true,
                    },
                    _ => true,
                },
                _ => false,
            };
            if inside || itself {
                return self.atom(kernel, value);
            }
            bounds.push(bound);
        }
        let mut terms = Vec::with_capacity(bounds.len());
        for bound in &bounds {
            terms.push(self.term(kernel, bound)?);
        }
        let mut terms = terms.into_iter();
        let Some(mut larger) = terms.next() else {
            return Ok(Lin::default());
        };
        // The larger of the first `k` bounds is one unknown, named by those
        // bounds, so that two calls of `depth` that reach the same bounds,
        // and a `natural_maximum` of the same two, read as one.
        for (k, next) in (2..).zip(terms) {
            let Some(args) = bounds.get(..k) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let (unknown, fresh) = self.named_by(kernel, true, args)?;
            let m = Lin::unknown(unknown);
            if fresh {
                self.larger(&m, &larger, &next);
            }
            larger = m;
        }
        Ok(larger)
    }

    /// That `m` is the larger of `a` and `b`: `a` where `a - b >= 0`, and `b`
    /// where `b - a - 1 >= 0`, two guarded facts.
    ///
    /// # Cost
    ///
    /// Two guarded facts built.
    fn larger(&mut self, m: &Lin, a: &Lin, b: &Lin) {
        self.problem.guarded.push(Guarded {
            guard: a.minus(b),
            then: vec![m.minus(a), a.minus(m)],
        });
        self.problem.guarded.push(Guarded {
            guard: b.minus(a).shifted(-1),
            then: vec![m.minus(b), b.minus(m)],
        });
    }

    /// The unknown of the larger, with `larger`, or of the smaller of
    /// `args`: an earlier one of that kind whose arguments convert one by one
    /// with `args`, with false, or a new one, with true.
    ///
    /// # Cost
    ///
    /// A conversion for each argument of each earlier unknown of the kind,
    /// until one differs.
    fn named_by<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        larger: bool,
        args: &[Value],
    ) -> Result<(u32, bool), Refusal> {
        for (number, kind) in self.kinds.iter().enumerate() {
            let earlier = match (kind, larger) {
                (Kind::Max(earlier), true) | (Kind::Min(earlier), false) => earlier,
                _ => continue,
            };
            if earlier.len() != args.len() {
                continue;
            }
            let mut same = true;
            for (one, other) in earlier.iter().zip(args) {
                if !crate::conv::conv(kernel, self.depth, one, other)? {
                    same = false;
                    break;
                }
            }
            if same {
                return Ok((unknown_number(number), false));
            }
        }
        let kind = match larger {
            true => Kind::Max(args.to_vec()),
            false => Kind::Min(args.to_vec()),
        };
        Ok((self.fresh(kind), true))
    }

    /// `half(t)`: an unknown `h` with `t - 2h >= 0` and `2h + 1 - t >= 0`. A
    /// `half` of an argument convertible with an earlier one is that one's
    /// unknown, and the argument is read first, as for `truncated_difference`.
    fn half<S: Terms>(&mut self, kernel: &mut Kernel<'_, S>, of: &Value) -> Result<Lin, Refusal> {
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

    /// `natural_minimum(a, b)`, or `natural_maximum(a, b)` with `larger`: an
    /// unknown `m` read where its call stands, since each is a definition by
    /// cases (`lang.md` 3.1). `a` is read, then `b`, then `m` is named, with
    /// two guarded facts: for the smaller, `m` is `a` where `b - a >= 0` and
    /// `b` where `a - b - 1 >= 0`; for the larger, `m` is `a` where `a - b >=
    /// 0` and `b` where `b - a - 1 >= 0`. A call whose two arguments convert
    /// with those of an earlier one of the same kind is that one's unknown,
    /// and the larger of the first two bounds of a `depth` is of the kind of
    /// `natural_maximum` ([`Translation::named_by`]).
    ///
    /// # Cost
    ///
    /// The two arguments read, then as [`Translation::named_by`].
    fn extreme<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        a: &Value,
        b: &Value,
        larger: bool,
    ) -> Result<Lin, Refusal> {
        let left = self.term(kernel, a)?;
        let right = self.term(kernel, b)?;
        let (unknown, fresh) = self.named_by(kernel, larger, &[a.clone(), b.clone()])?;
        let named = Lin::unknown(unknown);
        if !fresh {
            return Ok(named);
        }
        match larger {
            true => self.larger(&named, &left, &right),
            false => {
                self.problem.guarded.push(Guarded {
                    guard: right.minus(&left),
                    then: vec![named.minus(&left), left.minus(&named)],
                });
                self.problem.guarded.push(Guarded {
                    guard: left.minus(&right).shifted(-1),
                    then: vec![named.minus(&right), right.minus(&named)],
                });
            }
        }
        Ok(named)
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

/// What reading a value as a term gives.
type Read = Result<Lin, Refusal>;

/// The term of an integer of either sign whose first unknown is `first`:
/// `u - v`, with `v` the unknown after `u` (`lang.md` 3.1).
fn either_sign(first: u32) -> Lin {
    Lin::unknown(first).minus(&Lin::unknown(first.saturating_add(1)))
}

/// The call of `function` on two arguments.
fn call(function: GlobalId, first: &Value, second: &Value) -> Value {
    let args = vec![first.clone(), second.clone()];
    Value::new(ValueKind::Global(
        function,
        few![Elim::App(args.into())],
        None,
    ))
}

/// True when `value` is a call of one of `heads`.
fn is_call_of(value: &Value, heads: &[Option<GlobalId>]) -> bool {
    matches!(
        value.kind(),
        ValueKind::Global(id, spine, ..)
            if heads.contains(&Some(*id)) && matches!(spine.as_slice(), [Elim::App(_)])
    )
}

/// The closed number `value` is to whoever reads a problem under the locals
/// of `cx`: a term that computes to a closed number, where `size(T)` and
/// `align(T)` at a closed `T` are the numbers the layouts of section 5 give
/// (`lang.md` 3.1). So `align(u64)` is the literal `8` wherever a rule asks
/// for a literal, and so is a sum or a product of such numbers. `None` for
/// any other term.
///
/// The answer reads the value alone, so it is kept for the check of the
/// global. Each level of a call read through its definition asks it of the
/// operands of the step, and a stuck operand `n` calls deep would be read
/// again at each of the `n` levels above it.
fn number<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<Option<BigUint>, Refusal> {
    if let Some((_, known)) = kernel.cache.numbers.get(&value.address()) {
        return Ok(known.clone());
    }
    enter(kernel, Origin::CHECKER)?;
    let found = read_number(kernel, cx, value);
    leave(kernel);
    let found = found?;
    kernel
        .cache
        .numbers
        .insert(value.address(), (value.clone(), found.clone()));
    Ok(found)
}

fn read_number<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<Option<BigUint>, Refusal> {
    if let Some(number) = closed_number(kernel, value)? {
        return Ok(Some(number));
    }
    let builtins = lus_core::signature::Signature::builtins(kernel.signature);
    let layouts = [
        builtins.global(Known::MemorySize),
        builtins.global(Known::MemoryAlign),
    ];
    // The functions of `Natural` that compute on closed numbers. Each is kept
    // as a call, so that an argument of it that is a size is read as one.
    let heads = [
        builtins.global(Known::MemorySize),
        builtins.global(Known::MemoryAlign),
        builtins.global(Known::PreludeNaturalSum),
        builtins.global(Known::PreludeTruncatedDifference),
        builtins.global(Known::PreludeNaturalProduct),
        builtins.global(Known::PreludeNaturalTotalQuotient),
        builtins.global(Known::PreludeNaturalTotalRemainder),
        builtins.global(Known::PreludeHalf),
        builtins.global(Known::PreludePowerOfTwo),
    ];
    let normal = if is_call_of(value, &heads) {
        value.clone()
    } else {
        whnf_to(kernel, value, &heads)?
    };
    match normal.kind() {
        ValueKind::Ctor(id, args, ..)
            if Some(*id) == builtins.ctor(Known::PreludeNaturalSuccessor) =>
        {
            match args.as_slice() {
                [pred] => Ok(number(kernel, cx, pred)?.map(|pred| pred + 1u32)),
                _ => Ok(None),
            }
        }
        ValueKind::Global(id, spine, ..) if is_call_of(&normal, &heads) => {
            let [Elim::App(args)] = spine.as_slice() else {
                return Ok(None);
            };
            if layouts.contains(&Some(*id)) {
                return closed_number(kernel, &normal);
            }
            let mut closed = Vec::with_capacity(args.len());
            for arg in args {
                let Some(arg) = number(kernel, cx, arg)? else {
                    return Ok(None);
                };
                closed.push(Value::new(ValueKind::Nat(arg)));
            }
            let call = Value::new(ValueKind::Global(*id, few![Elim::App(closed.into())], None));
            closed_number(kernel, &call)
        }
        _ => Ok(None),
    }
}

/// True when `value` is a call all of whose arguments compute to closed
/// numbers, of type `Natural` or of type `Integer`: such a call is read as the
/// number it computes to (`lang.md` 3.1).
fn closed_call<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<bool, Refusal> {
    let ValueKind::Global(_, spine, ..) = value.kind() else {
        return Ok(false);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    for arg in args {
        if number(kernel, cx, arg)?.is_none() && closed_int(kernel, cx, arg)?.is_none() {
            return Ok(false);
        }
    }
    Ok(!args.is_empty())
}

/// The number `value` stands for when it computes to a literal of `Integer`:
/// `.NonNegative` of a closed number, or `.Negative` of one, which is the number
/// before how far below zero it is (`lang.md` 2.11).
fn closed_int<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<Option<BigInt>, Refusal> {
    let builtins = lus_core::signature::Signature::builtins(kernel.signature);
    let normal = whnf(kernel, value)?;
    let ValueKind::Ctor(id, args, ..) = normal.kind() else {
        return Ok(None);
    };
    let [field] = args.as_slice() else {
        return Ok(None);
    };
    let Some(number) = number(kernel, cx, field)? else {
        return Ok(None);
    };
    let number = BigInt::from(number);
    Ok(match Some(*id) {
        id if id == builtins.ctor(Known::PreludeIntegerNonNegative) => Some(number),
        id if id == builtins.ctor(Known::PreludeIntegerNegative) => Some(-number - 1u32),
        _ => None,
    })
}

/// The fraction of a `Part` literal, or `None` when its denominator is
/// zero, which no literal has (`lang.md` 2.11).
fn literal(top: &BigUint, bottom: &BigUint) -> Option<Ratio> {
    Ratio::new(BigInt::from(top.clone()), BigInt::from(bottom.clone()))
}

// ---- the certificate ------------------------------------------------------------

/// How deep a certificate may nest. It is the depth the core itself allows a
/// term.
const MAX_CERTIFICATE_DEPTH: usize = eval::MAX_DEPTH as usize;

/// What reading a certificate against a problem ends with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Checked {
    /// Every branch ends at a fact that cannot hold.
    Refuted,
    /// A step is not sound, or a branch does not end where it says.
    Wrong,
    /// The certificate nests deeper than the kernel reads.
    TooDeep,
    /// The problem is refused before any step: it has no proof and no
    /// counterexample (`lang.md` 3.1).
    Unfit,
}

/// Runs `certificate` on a problem `lus_core` states. The problem is read
/// as data, and what it has to be before any step is checked here.
///
/// # Cost
///
/// One [`Problem::of`], which copies the stated problem and checks that it
/// fits, and one [`refutes`].
///
/// [`refutes`] walks the certificate once, a step at a time, on a stack of its
/// own. Each step reads its facts with [`Problem::held`], which copies the fact
/// it names. An `Sum` step sums its parts, each a map over its unknowns. A
/// `Split` copies the whole list of facts derived so far for its low side, so a
/// certificate that splits `n` times in a row copies lists of up to `n` facts
/// `n` times: quadratic in its depth, which is at most `MAX_CERTIFICATE_DEPTH`.
/// The core checker keeps one list and cuts it back, and is linear.
///
/// # Mirrors
///
/// [`lus_core::arith::certificate::check`], the checker of certificates
/// (`lang.md` 3.1). It is written apart from the core's, as this one's cost
/// shows.
pub fn check_certificate(stated: &problem::Problem, certificate: &Certificate) -> Checked {
    match Problem::of(stated) {
        Some(problem) => refutes(&problem, certificate),
        None => Checked::Unfit,
    }
}

/// Runs `certificate` on `problem`: every branch has to end at a fact that
/// cannot hold (`lang.md` 3.1). Each step makes a fact from facts in hand,
/// and reads only facts of its own sort.
///
/// Over integers: `Sum` sums facts times natural numbers; `Divide` divides a
/// fact by a common factor of its coefficients and rounds the constant down;
/// `Split` cuts on `t <= at` or `t >= at + 1`; `Use` takes the facts of a
/// guarded fact whose guard is in hand. Over rationals: `AddRational` sums
/// facts times fractions that are not below zero, and the sum is strict when
/// a fact with a multiplier above zero is; `SplitRational` cuts on `t <= at`
/// or `t > at`. No step over rationals rounds.
///
/// `End` closes a branch at a constant below zero, at a strict fact whose
/// constant is not above zero, or at a term a `differ` says is not zero and
/// two facts pin to zero. The walk keeps its own stack.
fn refutes(problem: &Problem, certificate: &Certificate) -> Checked {
    if !problem.fits() {
        return Checked::Unfit;
    }
    let mut stack: Vec<(&Certificate, Vec<Held>, usize)> = vec![(certificate, Vec::new(), 0)];
    while let Some((step, mut derived, depth)) = stack.pop() {
        if depth > MAX_CERTIFICATE_DEPTH {
            return Checked::TooDeep;
        }
        match step {
            Certificate::Add { parts, then } => {
                let mut sum = Lin::default();
                for (reference, by) in parts {
                    let Some(part) = problem.whole(&derived, reference) else {
                        return Checked::Wrong;
                    };
                    sum = sum.plus(&part.times(&BigInt::from(by.clone())));
                }
                derived.push(Held::Integer(sum));
                stack.push((then, derived, depth + 1));
            }
            Certificate::Divide {
                fact: reference,
                by,
                then,
            } => {
                let Some(part) = problem.whole(&derived, reference) else {
                    return Checked::Wrong;
                };
                let Some(divided) = divide(&part, by) else {
                    return Checked::Wrong;
                };
                derived.push(Held::Integer(divided));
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
                if problem.names_rational(&term) {
                    return Checked::Wrong;
                }
                let at = Lin::constant(at.clone());
                let mut below = derived.clone();
                below.push(Held::Integer(at.minus(&term)));
                let mut above = derived;
                above.push(Held::Integer(term.minus(&at).shifted(-1)));
                stack.push((high, above, depth + 1));
                stack.push((low, below, depth + 1));
            }
            Certificate::AddRational { parts, then } => {
                let mut sum = Frac::zero();
                let mut strict = false;
                for (reference, by) in parts {
                    let Some(by) = Ratio::of(by) else {
                        return Checked::Wrong;
                    };
                    if by.is_negative() {
                        return Checked::Wrong;
                    }
                    let Some((part, part_strict)) = problem.exact(&derived, reference) else {
                        return Checked::Wrong;
                    };
                    // A fact times zero adds nothing, and no strictness.
                    if by.is_positive() {
                        sum = sum.plus(&part.times(&by));
                        strict |= part_strict;
                    }
                }
                derived.push(Held::Rational { term: sum, strict });
                stack.push((then, derived, depth + 1));
            }
            Certificate::SplitRational {
                term,
                at,
                low,
                high,
            } => {
                let Some(term) = Lin::of(term, problem.unknowns) else {
                    return Checked::Wrong;
                };
                if problem.names_integer(&term) {
                    return Checked::Wrong;
                }
                let Some(at) = Ratio::of(at) else {
                    return Checked::Wrong;
                };
                let term = Frac::of(&term);
                let at = Frac::constant(at);
                // Nothing is added to `at`: above it is `t - at > 0`.
                let mut below = derived.clone();
                below.push(Held::Rational {
                    term: at.minus(&term),
                    strict: false,
                });
                let mut above = derived;
                above.push(Held::Rational {
                    term: term.minus(&at),
                    strict: true,
                });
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
                let Some(in_hand) = problem.whole(&derived, guard) else {
                    return Checked::Wrong;
                };
                if in_hand != statement.guard {
                    return Checked::Wrong;
                }
                derived.extend(statement.then.iter().cloned().map(Held::Integer));
                stack.push((then, derived, depth + 1));
            }
            Certificate::End(EndAt::Negative(reference)) => {
                let Some(last) = problem.held(&derived, reference) else {
                    return Checked::Wrong;
                };
                let (last, _) = last.read();
                if !last.terms.is_empty() || !last.constant.is_negative() {
                    return Checked::Wrong;
                }
            }
            // `0 < 0`: only a strict fact cannot hold at zero, and only a
            // fact of the rational sort is strict.
            Certificate::End(EndAt::NotPositive(reference)) => {
                let Some(Held::Rational { term, strict }) = problem.held(&derived, reference)
                else {
                    return Checked::Wrong;
                };
                if !strict || !term.terms.is_empty() || term.constant.is_positive() {
                    return Checked::Wrong;
                }
            }
            Certificate::End(EndAt::Differ { differ, up, down }) => {
                let Some(term) = problem.differ.get(*differ as usize) else {
                    return Checked::Wrong;
                };
                let (Some(up), Some(down)) =
                    (problem.held(&derived, up), problem.held(&derived, down))
                else {
                    return Checked::Wrong;
                };
                let term = Frac::of(term);
                let negated = Frac::zero().minus(&term);
                if up.read().0 != term || down.read().0 != negated {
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

/// The heads of `Natural` that a rule of 3.1 reads, which a term is computed
/// as far as and no further (`lang.md` 3.1). A call of one of them is read
/// by its rule whatever body the function has. Where no rule fits it, it is
/// read through its body where that reduces, and is one atom where it is
/// stuck.
fn rule_heads(builtins: &lus_core::signature::Builtins) -> [Option<GlobalId>; 15] {
    [
        builtins.global(Known::PreludeNaturalSum),
        builtins.global(Known::PreludeTruncatedDifference),
        builtins.global(Known::PreludeNaturalDifference),
        builtins.global(Known::PreludeHalf),
        builtins.global(Known::PreludeNaturalProduct),
        builtins.global(Known::PreludeNaturalTotalQuotient),
        builtins.global(Known::PreludeNaturalTotalRemainder),
        builtins.global(Known::PreludeModulo),
        builtins.global(Known::MemorySize),
        builtins.global(Known::MemoryAlign),
        builtins.global(Known::FixedIntegersNatural),
        // `power_of_two(w)` is a closed number at a closed `w`. At any other it is
        // read through its body: `power_of_two(.Successor(k))` is the sum the body gives,
        // and `power_of_two(w)` of a variable is one atom.
        builtins.global(Known::PreludePowerOfTwo),
        // A `bitwise` that is not closed is an atom at any width (`lang.md`
        // 3.1): its body counts down a closed width and would be read as a
        // sum of bits, so the call is kept where it stands.
        builtins.global(Known::PreludeBitwise),
        // The smaller and the larger of two numbers are definitions by cases,
        // read where their call stands.
        builtins.global(Known::PreludeNaturalMinimum),
        builtins.global(Known::PreludeNaturalMaximum),
    ]
}

/// The heads of `Integer` that a rule of 3.1 reads, as [`rule_heads`] are of
/// `Natural`.
fn int_rule_heads(builtins: &lus_core::signature::Builtins) -> [Option<GlobalId>; 9] {
    [
        builtins.global(Known::PreludeSignedDifference),
        builtins.global(Known::PreludeIntegerNegation),
        builtins.global(Known::PreludeIntegerSum),
        builtins.global(Known::PreludeIntegerDifference),
        builtins.global(Known::PreludeIntegerProduct),
        builtins.global(Known::PreludeIntegerTotalQuotient),
        builtins.global(Known::PreludeIntegerTotalRemainder),
        builtins.global(Known::PreludeFlooredQuotient),
        builtins.global(Known::FixedIntegersInteger),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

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
            guarded: vec![Guarded {
                guard: lin(0, &[(0, 1)]),
                then: vec![lin(-1, &[])],
            }],
            ..Problem::default()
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
            ..Problem::default()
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

    fn ratio(top: i64, bottom: i64) -> Option<Ratio> {
        Ratio::new(BigInt::from(top), BigInt::from(bottom))
    }

    #[test]
    fn a_fraction_is_kept_in_lowest_terms_with_the_sign_on_top() {
        assert_eq!(ratio(2, 4), ratio(1, 2));
        assert_eq!(ratio(1, -2), ratio(-1, 2));
        assert_eq!(ratio(-3, -6), ratio(1, 2));
        assert_eq!(ratio(0, -5), Some(Ratio::whole(BigInt::ZERO)));
        assert_eq!(ratio(6, 3), Some(Ratio::whole(BigInt::from(2))));
        assert_eq!(ratio(1, 0), None);
    }
}
