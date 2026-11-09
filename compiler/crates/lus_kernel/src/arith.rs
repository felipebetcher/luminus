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

use lus_term::ids::{DecidedId, GlobalId, Lvl, Origin, TermId};
use lus_term::library::Known;
use lus_term::store::{Evidence, Terms};
use num_bigint::BigUint;

use crate::eval::{binder_type, binders, enter, eval, fresh, leave, open, whnf, whnf_to};
use crate::typing::{self, Context, Local};
use crate::value::{Elim, Env, Value, ValueKind, few};
use crate::{Kernel, Refusal, Why, depth, formation, forms, objective, size};

/// Checks the evidence of the decided hole `id` against its goal, closed:
/// none is `Why::Unproved`, and evidence that does not prove the goal is
/// `Why::Evidence`. Both stand at `at`, the place of the hole.
///
/// The goal is closed, `function (locals) -> G`, with no local where `G` is a
/// function type and the evidence a certificate, or `G`, and the hypotheses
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
        .is_some_and(lus_term::read_set::replay)
    {
        return Ok(());
    }
    let (checked, reads) = lus_term::read_set::capture(|| check_evidence(kernel, id, at));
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
        cx: opened.cx.clone(),
        opened: opened.cx.clone(),
        hypotheses,
        known,
        at,
    };
    Ok((scope, opened.conclusion))
}

/// What every goal of one hole is proved under.
struct Scope {
    /// Those locals, which the size judgment reads the classes of.
    cx: Context,
    /// The context the binders of the decided term were opened in: the
    /// terms of a certificate stand under those binders, where a case of a
    /// depth is proved under more.
    opened: Context,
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
/// (`lang.md` section 3), so every function type is opened, but a `Not(P)`,
/// which is a function type to a type with no constructor, stays whole: it
/// is a goal form. Where `P` is itself a `Not`, or `Empty`, it is no goal
/// form, and it is opened as any goal of function type is (3.1). The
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
        if given.is_none()
            && let Some(inner) = not_of(kernel, &conclusion)
            && kept_whole(kernel, &inner)?
        {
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
        if given.is_none()
            && let Some(premise) = negation(kernel, &normal)?
            && kept_whole(kernel, &premise)?
        {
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

/// Whether `normal`, already in weak head normal form, is `Empty` of the
/// prelude.
fn is_empty_as_it_stands<S: Terms>(kernel: &Kernel<'_, S>, normal: &Value) -> bool {
    matches!(normal.kind(), ValueKind::TypeCon(id, args, ..)
        if args.is_empty() && kernel.signature.builtins().type_con(Known::PreludeEmpty) == Some(*id))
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

/// The `P` of `value` when it is a call `Not(P)` of the prelude, as written.
fn not_of<S: Terms>(kernel: &Kernel<'_, S>, value: &Value) -> Option<Value> {
    let not = kernel.signature.builtins().global(Known::PreludeNot)?;
    match value.kind() {
        ValueKind::Global(id, spine, ..) if *id == not => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [inner] => Some(inner.clone()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Whether a negation of `premise` is a goal form, which stays whole: it is
/// unless `premise` is a `Not` as written or computes to `Empty`, as the
/// checker reads it (`lang.md` 3.1). An order is read at its call, before it
/// computes, so `Not(1 < 0)` is a goal form.
fn kept_whole<S: Terms>(kernel: &mut Kernel<'_, S>, premise: &Value) -> Result<bool, Refusal> {
    if not_of(kernel, premise).is_some() {
        return Ok(false);
    }
    let orders = orders(kernel);
    let normal = whnf_to(kernel, premise, &orders)?;
    // A `Not` that an instance of a signature wrote reaches here unfolded,
    // a function type to `Empty`, and is the `Not` it was.
    Ok(!is_empty_as_it_stands(kernel, &normal) && negation(kernel, &normal)?.is_none())
}

/// Checks a certificate of 3.1 against `goal` and `hypotheses`, the
/// types of the hypotheses a decided term holds and then the parameters of
/// its goal, in `cx` (`lang.md` 3.1, `compiler.md` 3.5). `opened` is the
/// context the binders of the decided term were opened in, which `cx`
/// extends where a case of a depth stands under more.
///
/// Each atom is given its value: a term is evaluated in `opened`, and a made
/// atom is the call of its rule's head on its arguments. Each source's
/// reading, with those values put in, converts with what it is read from:
/// its hypothesis, the binders and the result of its hypothesis of function
/// type, or the goal. The sources fold into a problem
/// ([`crate::read_form::fold`]), the `fits` of each made difference is typed
/// against what the rule reads of it, and the certificate runs on the
/// problem ([`crate::certificate::check`]). Nothing is read that the
/// certificate does not name, and nothing is searched.
///
/// # Cost
///
/// One fold, linear in the readings. One evaluation of each atom and of each
/// reading, and one conversion for each source, usually of terms that share
/// their atoms with what they are compared with. One typing of each made
/// difference's proof. Then one walk of the certificate.
///
/// # Called by
///
/// [`prove_goal`].
pub fn refutes_goal<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    (opened, cx): (&Context, &Context),
    goal: &Value,
    hypotheses: &[Value],
    found: &lus_term::arith::read::Refutation,
    at: Origin,
) -> Result<(), Refusal> {
    use crate::read_form::{fold, made_head};
    use lus_term::arith::read::{Atom, Made, Source};
    let builtins = *kernel.signature.builtins();
    let Ok(folded) = fold(kernel.store, &builtins, &found.atoms, &found.sources) else {
        return Err(kernel.refuse(at, Why::Evidence));
    };
    let mut values: Vec<Value> = Vec::with_capacity(found.atoms.len());
    for atom in &found.atoms {
        let value = match atom {
            Atom::Term { term, .. } => eval(kernel, opened.env(), *term)?,
            Atom::Made { rule, args, proof } => {
                let Some(head) = made_head(&builtins, *rule) else {
                    return Err(kernel.refuse(at, Why::Evidence));
                };
                let before = Env::new().extend(&values);
                let mut given = Vec::with_capacity(args.len() + 1);
                // `depth` takes its type alone: the arguments of the atom
                // are what it reaches, checked below.
                if *rule != Made::Depth {
                    for arg in args {
                        given.push(eval(kernel, &before, *arg)?);
                    }
                }
                if let Some(proof) = proof {
                    given.push(eval(kernel, opened.env(), *proof)?);
                }
                Value::new(ValueKind::Global(head, few![Elim::App(given.into())], None))
            }
            // A product has no term, and no reading names it as a variable.
            Atom::Product(_) => Value::new(ValueKind::Nat(BigUint::ZERO)),
        };
        values.push(value);
    }
    let atoms = Env::new().extend(&values);
    let depth = cx.depth();
    for source in &found.sources {
        let holds = match source {
            Source::Hypothesis { at: number, read } => {
                let Some(ty) = hypotheses.get(*number as usize).cloned() else {
                    return Err(kernel.refuse(at, Why::Evidence));
                };
                let said = eval(kernel, &atoms, *read)?;
                crate::conv::conv(kernel, depth, &said, &ty)?
            }
            Source::Goal { read } => {
                let said = eval(kernel, &atoms, *read)?;
                crate::conv::conv(kernel, depth, &said, goal)?
            }
            Source::Guarded {
                at: number,
                guards,
                result,
            } => {
                let Some(ty) = hypotheses.get(*number as usize).cloned() else {
                    return Err(kernel.refuse(at, Why::Evidence));
                };
                guarded_says(kernel, depth, &ty, (guards, *result), &atoms, at)?
            }
            Source::Defines { .. } => true,
        };
        if !holds {
            return Err(kernel.refuse(at, Why::Evidence));
        }
    }
    // A made difference states that its second argument is at most its
    // first: its proof says so. A depth names as its arguments, after the
    // first, the bounds its type reaches (`lang.md` 3.6).
    let at_most = builtins.global(Known::PreludeNaturalLessOrEqual);
    for atom in &folded.obligations {
        let index = *atom as usize;
        let Some(Atom::Made {
            rule,
            args,
            proof: Some(proof),
        }) = found.atoms.get(index)
        else {
            return Err(kernel.refuse(at, Why::Evidence));
        };
        let before = Env::new().extend(values.get(..index).unwrap_or(&[]));
        if *rule == Made::Depth {
            let content = eval(kernel, opened.env(), *proof)?;
            let bounds = depth::reaches(kernel, opened, &content, &[])?;
            let named = args.get(1..).unwrap_or(&[]);
            if bounds.len() != named.len() {
                return Err(kernel.refuse(at, Why::Evidence));
            }
            for ((under, bound), arg) in bounds.iter().zip(named) {
                // A bound under fields of `P` names none of them where it
                // converts with a reading over the atoms.
                let read = eval(kernel, &before, *arg)?;
                if !crate::conv::conv(kernel, under.depth(), &read, bound)? {
                    return Err(kernel.refuse(at, Why::Evidence));
                }
            }
            continue;
        }
        let (Made::Difference, [a, b], Some(at_most)) = (rule, args.as_slice(), at_most) else {
            return Err(kernel.refuse(at, Why::Evidence));
        };
        let a = eval(kernel, &before, *a)?;
        let b = eval(kernel, &before, *b)?;
        let owed = call(at_most, &b, &a);
        typing::check(kernel, opened, *proof, &owed)?;
    }
    match crate::certificate::check(&folded.problem, &found.certificate) {
        Ok(()) => Ok(()),
        Err(crate::certificate::CertificateError::TooDeep { .. }) => {
            Err(kernel.refuse(at, Why::Limit))
        }
        Err(_) => Err(kernel.refuse(at, Why::Evidence)),
    }
}

/// Whether the hypothesis type `ty`, at `depth`, is a function type whose
/// parameters are the `guards` and whose result is `result`, each a reading
/// over `atoms`.
fn guarded_says<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    ty: &Value,
    (guards, result): (&[TermId], TermId),
    atoms: &Env,
    at: Origin,
) -> Result<bool, Refusal> {
    let ty = whnf(kernel, ty)?;
    let ValueKind::Pi(telescope, closure, _) = ty.kind() else {
        return Ok(false);
    };
    let list = binders(kernel, telescope, at)?;
    if list.len() != guards.len() {
        return Ok(false);
    }
    let vars = fresh(depth, list.len());
    for (place, (binder, guard)) in list.iter().zip(guards).enumerate() {
        let earlier = vars.get(..place).unwrap_or(&[]);
        let declared = binder_type(kernel, telescope, binder, earlier)?;
        let said = eval(kernel, atoms, *guard)?;
        let here = Lvl(depth
            .0
            .saturating_add(u32::try_from(place).unwrap_or(u32::MAX)));
        if !crate::conv::conv(kernel, here, &said, &declared)? {
            return Ok(false);
        }
    }
    let gives = open(kernel, closure, &vars, at)?;
    let said = eval(kernel, atoms, result)?;
    let under = Lvl(depth
        .0
        .saturating_add(u32::try_from(list.len()).unwrap_or(u32::MAX)));
    crate::conv::conv(kernel, under, &said, &gives)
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
        Evidence::Refuted(found) => refutes_goal(
            kernel,
            (&scope.opened, &scope.cx),
            goal,
            &scope.hypotheses,
            found,
            scope.at,
        ),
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
            cx,
            opened: scope.opened.clone(),
            hypotheses: scope.hypotheses.clone(),
            known: scope.known.clone(),
            at: scope.at,
        };
        prove(kernel, &under, &owed, case)?;
    }
    Ok(())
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
