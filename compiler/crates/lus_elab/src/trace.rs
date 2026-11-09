//! The finder's step of the trace of the `Host` (`lang.md` 4.2).
//!
//! A result or a state of a loop asks `Host(append(did, done))`, with `did`
//! an erased field nobody wrote, and the token in scope is `Host(held)`.
//! `did` is what `held` has in front of `done`: each `.Prepend` peeled off, and
//! each `append` whose front is stuck, a callee's own `did`, kept whole.
//! Each step is a lemma of the prelude: `append_with_empty_left_is_itself` at the bottom,
//! `prepend_same` and `append_prepend_front` for an event, `equal_tails_give_equal_appends` and
//! `append_is_associative` for a stuck front, and the `match` a `match` left over the
//! same scrutinee. The proof goes into the cast of the token, which the
//! kernel checks as any `cast`: no step leans on `append` reducing over a
//! trace the program holds, which the kernel may not do where that trace
//! rests on a value read at run time (rule 6 of `lang.md` 1.3).
//!
//! The step is no inference across functions: the `did` it finds is a field
//! of the body's own value, never part of a function's type.

use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::value::{Elim, Env, Head, Spine, Value};
use lus_term::error::CoreError;
use lus_term::ids::{Lvl, Name, Origin, TermId};
use lus_term::library::Known;
use lus_term::term::{BranchData, MatchData, Term, Written};

use lus_syntax::ast::{Expr, ExprId};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

thread_local! {
    /// Whether the step gives no proof of what it finds, on this thread.
    static WITHOUT_PROOFS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `body` with the step giving no proof of what it finds, so that
/// each trace stands by conversion alone. The compiler never calls it: a
/// test of the kernel does, to check that the kernel computes what the
/// elaborator computes where the reading of a cell is its content
/// (`lang.md` 2.10, rule 6 of 1.3).
///
/// # Cost
///
/// That of `body`.
pub fn without_proofs<T>(body: impl FnOnce() -> T) -> T {
    let was = WITHOUT_PROOFS.with(|bare| bare.replace(true));
    let made = body();
    WITHOUT_PROOFS.with(|bare| bare.set(was));
    made
}

/// What the step found of a trace.
pub(crate) struct Did<'r> {
    /// The events in front of `done`, newest first, under the locals in
    /// scope.
    pub did: Value<'r>,
    /// The proof of `Equal(held, append(did, done))`.
    pub proof: Option<TermId>,
}

/// How many events, stuck fronts and `match`es the step reads of one
/// trace. A longer one is not found, and the request is asked as any other.
const MAX_STEPS: usize = 1 << 16;

/// How deep the step goes into the branches of `match`es inside one
/// another.
const MAX_CASES: u32 = 64;

/// A value as a term at `depth`, with each name in force written as the
/// name: a trace two names back is two variables, whatever it holds
/// (`lang.md` 4.2, 3.1).
///
/// # Cost
///
/// One [`quote`] that stops at each name.
///
/// # Called by
///
/// Every term the step writes.
fn named_term<'r>(
    ctx: &mut Ctx<'_, 'r>,
    depth: Lvl,
    value: &Value<'r>,
    mode: QuoteMode,
) -> Result<TermId, CoreError> {
    ctx.cx_mut().with_names(|cx| quote(cx, depth, value, mode))
}

/// Where an argument a request asks is `append(did, done)` with `did` an
/// unknown: the unknown as asked, the type of the events and `done`.
///
/// # Cost
///
/// Constant: it reads the head of the argument and of its front.
///
/// # Called by
///
/// `crate::tokens::same_argument`, `crate::tokens::stopped_trace`,
/// [`widen`].
pub(crate) fn asked_did<'r>(
    ctx: &Ctx<'_, 'r>,
    asked: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>, Value<'r>)>> {
    let Some((item, did, done)) = as_append(ctx, asked)? else {
        return Ok(None);
    };
    if !matches!(ctx.force(&did)?, Value::Flex(..)) {
        return Ok(None);
    }
    Ok(Some((did, item, done)))
}

/// A stuck value written again with other eliminations, its head kept.
type Rebuild<'r> = fn(&'r Region, Vec<Elim<'r>>, &Value<'r>) -> Value<'r>;

/// `append(front, rest)` as its type of items, `front` and `rest`: the call
/// as written, or the `match` it unfolds to where `front` is stuck. Neither
/// where `front` is a constructor: the call computes.
fn as_append<'r>(
    ctx: &Ctx<'_, 'r>,
    value: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>, Value<'r>)>> {
    let Some(append) = ctx.cx().signature().builtins().global(Known::PreludeAppend) else {
        return Ok(None);
    };
    if let Some((global, [item, front, rest])) = value.call()
        && global == append
    {
        if matches!(ctx.force(front)?, Value::Ctor(..)) {
            return Ok(None);
        }
        return Ok(Some((*item, *front, *rest)));
    }
    // The body of `append` is one `match` on its front, under its three
    // binders: a stuck one is that `match` at the end of a spine.
    let value = &ctx.force(value)?;
    let (spine, rebuild): (&[Elim], Rebuild) = match value {
        Value::Rigid(_, spine) => (spine.as_slice(), |region, elims, value| match value {
            Value::Rigid(head, _) => Value::Rigid(*head, Spine::of(region, &elims)),
            other => *other,
        }),
        Value::Flex(_, spine) => (spine.as_slice(), |region, elims, value| match value {
            Value::Flex(meta, _) => Value::Flex(*meta, Spine::of(region, &elims)),
            other => *other,
        }),
        _ => return Ok(None),
    };
    let Some((Elim::Match(id, env), before)) = spine.split_last() else {
        return Ok(None);
    };
    if Some(*id) != body_match(ctx, append) || env.len() != 3 {
        return Ok(None);
    }
    let (Some(item), Some(rest)) = (
        env.lookup(lus_term::ids::Ix(2)),
        env.lookup(lus_term::ids::Ix(0)),
    ) else {
        return Ok(None);
    };
    let front = rebuild(ctx.cx().region(), before.to_vec(), value);
    Ok(Some((*item, front, *rest)))
}

/// The `match` a global's body is, under its binders.
fn body_match<'r>(
    ctx: &Ctx<'_, 'r>,
    global: lus_term::ids::GlobalId,
) -> Option<lus_term::ids::MatchId> {
    let store = ctx.cx().store();
    lus_term::read_set::body(global);
    let body = ctx.cx().signature().global(global)?.body()?;
    let Some(Term::Lam(_, inner)) = store.term(body) else {
        return None;
    };
    match store.term(inner)? {
        Term::Match(id) => Some(id),
        _ => None,
    }
}

/// Whether a tuple type under `depth` locals has a field that only the
/// trace of a `Host` field after it names, `append(did, done)`: the `did` a
/// body finds, which is no part of the function's type (`lang.md` 4.2).
///
/// # Cost
///
/// One evaluation of the type of each field of the tuple.
///
/// # Called by
///
/// The message of LUS2001 in `crate::error`, [`widen`].
pub(crate) fn hides_trace<'r>(ctx: &Ctx<'_, 'r>, tuple: &Value<'r>, depth: Lvl) -> Elab<'r, bool> {
    let Some(host) = ctx.cx().signature().builtins().global(Known::EffectsHost) else {
        return Ok(false);
    };
    let Value::TupleTy(closure, _) = ctx.force(tuple)? else {
        return Ok(false);
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = closure.env;
    for (at, binder) in (0u32..).zip(&binders) {
        let ty = ctx.force(&ctx.eval_in(&env, binder.ty)?)?;
        if let Some((global, [trace])) = ty.call()
            && global == host
            && let Some((_, front, _)) = as_append(ctx, trace)?
            && let Value::Rigid(Head::Var(level), spine) = ctx.force(&front)?
            && spine.is_empty()
            && level >= depth
            && level.0 < depth.0.saturating_add(at)
        {
            return Ok(true);
        }
        env = env.push(
            ctx.cx().region(),
            Value::var(Lvl(depth.0.saturating_add(at))),
        );
    }
    Ok(false)
}

/// The events `held` has in front of `done`, with the proof that `held` is
/// `append` of them and `done`. `None` where `held` is not `done` behind
/// events: another trace, or one that names what the step does not read.
///
/// # Cost
///
/// Linear in the layers of `held` in front of `done`, which a name stops:
/// a body that names its trace at each statement has one layer there. The
/// proof holds one lemma per stuck front and one `match` per `match`, each
/// over the lists of its layer.
///
/// # Called by
///
/// `crate::tokens::same_argument`, [`widen`], [`fit_written`].
pub(crate) fn find<'r>(
    ctx: &mut Ctx<'_, 'r>,
    held: &Value<'r>,
    done: &Value<'r>,
    item: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Did<'r>>> {
    let at = At {
        depth: ctx.depth(),
        env: *ctx.env(),
        origin,
    };
    let mut budget = MAX_STEPS;
    let found = step(ctx, &at, held, done, item, &mut budget, 0)?;
    let bare = WITHOUT_PROOFS.with(std::cell::Cell::get);
    Ok(found.map(|(did, proof)| Did {
        did,
        proof: proof.filter(|_| !bare),
    }))
}

/// Where a part of the proof is made: under how many locals, the values
/// they stand for, and the origin of what is made.
struct At<'r> {
    depth: Lvl,
    env: Env<'r>,
    origin: Origin,
}

/// One layer of a trace, outermost first.
enum Layer<'r> {
    /// `.Prepend(head, tail)`.
    Cons { head: Value<'r>, tail: Value<'r> },
    /// `append(front, rest)` with `front` stuck: `whole` as it was read.
    Append {
        front: Value<'r>,
        rest: Value<'r>,
        whole: Value<'r>,
    },
}

/// The step at one depth: the layers in front of `done`, or of a `match`
/// at the bottom, then the list and the proof built back out of them.
fn step<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &At<'r>,
    held: &Value<'r>,
    done: &Value<'r>,
    item: &Value<'r>,
    budget: &mut usize,
    rec: u32,
) -> Elab<'r, Option<(Value<'r>, Option<TermId>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(append), Some(cons)) = (
        builtins.global(Known::PreludeAppend),
        builtins.ctor(Known::PreludeListPrepend),
    ) else {
        return Ok(None);
    };
    let mut layers = Vec::new();
    let mut now = *held;
    let bottom = loop {
        if *budget == 0 {
            return Ok(None);
        }
        *budget -= 1;
        if same(ctx, at.depth, &now, done)? {
            // `append(.Nil, done)` is `done` by the lemma that says so, and
            // never by a reduction of `append` over a trace the program
            // holds, which the kernel may not make (`lang.md` 4.2).
            let proof = lemma(
                ctx,
                at,
                Known::PreludeAppendWithEmptyLeftIsItself,
                &[*item, *done],
                &[],
            )?;
            break (nil(ctx, item)?, Some((proof, true)));
        }
        // An `append` whose front is a constructor unfolds; one whose front
        // is stuck is a layer of its own.
        if let Some((_, front, rest)) = as_append(ctx, &now)? {
            layers.push(Layer::Append {
                front,
                rest,
                whole: now,
            });
            now = rest;
            continue;
        }
        match ctx.force(&now)? {
            Value::Ctor(id, args, ..) if id == cons => {
                let [_, head, tail] = &*args else {
                    return Ok(None);
                };
                layers.push(Layer::Cons {
                    head: *head,
                    tail: *tail,
                });
                now = *tail;
            }
            forced @ Value::Rigid(Head::Var(_), _) => {
                match cases(ctx, at, &forced, done, item, budget, rec)? {
                    Some((did, proof)) => break (did, proof.map(|proof| (proof, false))),
                    None => return Ok(None),
                }
            }
            _ => return Ok(None),
        }
    };
    // `bare` says the proof is still the one of the bottom where it is
    // `done` itself, with nothing in front.
    let (mut did, bottom_proof) = bottom;
    let mut bare = bottom_proof.is_some_and(|(_, bare)| bare);
    let mut proof = bottom_proof.map(|(proof, _)| proof);
    // Each layer's proof and the list in front so far are bound in turn,
    // and the list is a name while the layers after it are written: the
    // proof of a trace of many layers is one binding of each, not each
    // list written out again at every layer (`lang.md` 4.2, 3.1).
    let mut here = At {
        depth: at.depth,
        env: at.env,
        origin: at.origin,
    };
    let mut chain: Vec<(Name, TermId, TermId)> = Vec::new();
    let made = layers_out(
        ctx,
        &mut here,
        &mut chain,
        (append, cons),
        (done, item),
        layers,
        (&mut did, &mut proof, &mut bare),
    );
    ctx.cx_mut().drop_names_from(at.depth);
    made?;
    let proof = proof.map(|mut proof| {
        for (name, ty, value) in chain.into_iter().rev() {
            proof = crate::memory::binding(ctx, name, ty, Written::Ghost, value, proof, at.origin);
        }
        proof
    });
    Ok(Some((did, proof)))
}

/// The list in front of `done` and its proof, built back out of the layers
/// read, innermost first, each bound where `chain` collects the bindings.
///
/// # Cost
///
/// For each layer a fixed number of lemmas and applications, each written
/// over the names of the lists before it.
///
/// # Called by
///
/// [`step`].
fn layers_out<'r>(
    ctx: &mut Ctx<'_, 'r>,
    here: &mut At<'r>,
    chain: &mut Vec<(Name, TermId, TermId)>,
    (append, cons): (lus_term::ids::GlobalId, lus_term::ids::CtorId),
    (done, item): (&Value<'r>, &Value<'r>),
    layers: Vec<Layer<'r>>,
    (did, proof, bare): (&mut Value<'r>, &mut Option<TermId>, &mut bool),
) -> Elab<'r, ()> {
    for layer in layers.into_iter().rev() {
        let whole = match &layer {
            Layer::Cons { head, tail } => lus_core::make::ctor_value(
                ctx.cx(),
                cons,
                ctx.cx().region().run(vec![*item, *head, *tail]),
            ),
            Layer::Append { whole, .. } => *whole,
        };
        let at = &*here;
        match layer {
            Layer::Cons { head, tail } => {
                let behind = applied(ctx, at, append, &[*item, (*did), *done])?;
                let front = lus_core::make::ctor_value(
                    ctx.cx(),
                    cons,
                    ctx.cx().region().run(vec![*item, head, (*did)]),
                );
                if let Some(inner) = *proof {
                    // prepend_same(head, tail, append(did, done), inner), then
                    // .Prepend(head, append(did, done)) = append(.Prepend(head, did), done)
                    let args = [*item, head, tail, behind];
                    let consed = lemma(ctx, at, Known::PreludePrependSame, &args, &[inner])?;
                    let args = [*item, head, (*did), *done];
                    let unfolds = lemma(ctx, at, Known::PreludeAppendPrependFront, &args, &[])?;
                    let list = list_of(ctx, item)?;
                    let whole = lus_core::make::ctor_value(
                        ctx.cx(),
                        cons,
                        ctx.cx().region().run(vec![*item, head, tail]),
                    );
                    let inside = lus_core::make::ctor_value(
                        ctx.cx(),
                        cons,
                        ctx.cx().region().run(vec![*item, head, behind]),
                    );
                    let after = applied(ctx, at, append, &[*item, front, *done])?;
                    *proof = Some(lemma(
                        ctx,
                        at,
                        Known::PreludeTransitivity,
                        &[list, whole, inside, after],
                        &[consed, unfolds],
                    )?);
                }
                *did = front;
                *bare = false;
            }
            Layer::Append { front, rest, .. } => {
                // `append(front, done)` is what the trace is where `done`
                // stands right behind the stuck front: the proof is that
                // `append` of the same list behind it.
                if *bare && is_nil(ctx, did)? {
                    let refl = refl_of(ctx, at, item, &rest)?;
                    let args = [*item, front, rest, *done];
                    *proof = Some(lemma(
                        ctx,
                        at,
                        Known::PreludeEqualTailsGiveEqualAppends,
                        &args,
                        &[refl],
                    )?);
                    *did = front;
                    *bare = false;
                    continue;
                }
                *bare = false;
                let behind = applied(ctx, at, append, &[*item, (*did), *done])?;
                let both = applied(ctx, at, append, &[*item, front, (*did)])?;
                // append(append(front, did), done) = append(front, append(did, done))
                let assoc = lemma(
                    ctx,
                    at,
                    Known::PreludeAppendIsAssociative,
                    &[*item, front, (*did), *done],
                    &[],
                )?;
                let joined = applied(ctx, at, append, &[*item, both, *done])?;
                let inner = applied(ctx, at, append, &[*item, front, behind])?;
                let back = lemma(
                    ctx,
                    at,
                    Known::PreludeSymmetry,
                    &[list_of(ctx, item)?, joined, inner],
                    &[assoc],
                )?;
                *proof = Some(match *proof {
                    None => back,
                    Some(step) => {
                        // append(front, rest) = append(front, append(did, done))
                        let same = lemma(
                            ctx,
                            at,
                            Known::PreludeEqualTailsGiveEqualAppends,
                            &[*item, front, rest, behind],
                            &[step],
                        )?;
                        let outer = applied(ctx, at, append, &[*item, front, rest])?;
                        lemma(
                            ctx,
                            at,
                            Known::PreludeTransitivity,
                            &[list_of(ctx, item)?, outer, inner, joined],
                            &[same, back],
                        )?
                    }
                });
                *did = both;
            }
        }
        bind_layer(ctx, here, chain, (did, proof), (&whole, done, item))?;
    }
    Ok(())
}

/// Binds the proof of a layer and the list in front after it, and names
/// the list, so the layers after it write it as one variable.
///
/// # Cost
///
/// One application and three terms, each written over the names before.
///
/// # Called by
///
/// [`layers_out`].
fn bind_layer<'r>(
    ctx: &mut Ctx<'_, 'r>,
    here: &mut At<'r>,
    chain: &mut Vec<(Name, TermId, TermId)>,
    (did, proof): (&Value<'r>, &mut Option<TermId>),
    (whole, done, item): (&Value<'r>, &Value<'r>, &Value<'r>),
) -> Elab<'r, ()> {
    let Some(made) = *proof else {
        return Ok(());
    };
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(append)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.global(Known::PreludeAppend),
    ) else {
        return Ok(());
    };
    let list = list_of(ctx, item)?;
    let behind = applied(ctx, here, append, &[*item, *did, *done])?;
    let said = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![list, *whole, behind]),
    );
    let said = named_term(ctx, here.depth, &said, QuoteMode::Folded)?;
    chain.push((ctx.made_name("proof"), said, made));
    here.depth = Lvl(here.depth.0 + 1);
    let list = named_term(ctx, here.depth, &list, QuoteMode::Folded)?;
    let front = named_term(ctx, here.depth, did, QuoteMode::Folded)?;
    chain.push((ctx.made_name("did"), list, front));
    ctx.cx_mut().set_name(here.depth, *did);
    here.depth = Lvl(here.depth.0 + 1);
    // The proof is the binding before the list.
    *proof = Some(ctx.add(Term::Var(lus_term::ids::Ix(1)), here.origin));
    Ok(())
}

/// A trace that a `match` on a variable left: the `match` of that variable
/// over what each branch has in front of `done`, and the proof by the same
/// `match`, each branch of it proved under what its branch knows of the
/// variable (`lang.md` 2.6).
fn cases<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &At<'r>,
    held: &Value<'r>,
    done: &Value<'r>,
    item: &Value<'r>,
    budget: &mut usize,
    rec: u32,
) -> Elab<'r, Option<(Value<'r>, Option<TermId>)>> {
    if rec >= MAX_CASES {
        return Ok(None);
    }
    let Value::Rigid(Head::Var(level), spine) = held else {
        return Ok(None);
    };
    let [Elim::Match(id, env)] = spine.as_slice() else {
        return Ok(None);
    };
    let Some(data) = ctx.cx().store().match_data(*id) else {
        return Ok(None);
    };
    let Some(ix) = level.to_index(at.depth) else {
        return Ok(None);
    };
    let branches = ctx.cx().store().branches(data.branches).to_vec();
    if data.default.is_some() {
        return Ok(None);
    }
    let mut lists = Vec::with_capacity(branches.len());
    let mut proofs = Vec::with_capacity(branches.len());
    for branch in &branches {
        let Some(ctor) = branch.ctor else {
            return Ok(None);
        };
        let fields = ctx
            .cx()
            .signature()
            .ctor(ctor)
            .map(|decl| ctx.cx().store().telescope_len(decl.own_fields))
            .ok_or(CoreError::BadId)?;
        let hypotheses = ctx
            .cx()
            .store()
            .telescope(branch.hypotheses)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let bound = fields.saturating_add(count(hypotheses.len()));
        // The branch's body under its fields and hypotheses, each a new
        // variable, in the environment of the `match` and in the one the
        // proof is made in. The hypotheses are written again at the depth
        // of the proof.
        let mut inside = *env;
        let mut under = at.env;
        let mut written = Vec::with_capacity(hypotheses.len());
        for more in 0..bound {
            let level = Lvl(at.depth.0.saturating_add(more));
            if let Some(hypothesis) = more
                .checked_sub(fields)
                .and_then(|k| hypotheses.get(k as usize))
            {
                let ty = ctx.eval_in(&inside, hypothesis.ty)?;
                let ty = named_term(ctx, level, &ty, QuoteMode::Folded)?;
                written.push(lus_term::term::Binder { ty, ..*hypothesis });
            }
            let var = Value::var(level);
            inside = inside.push(ctx.cx().region(), var);
            under = under.push(ctx.cx().region(), var);
        }
        let hypotheses = ctx.cx_mut().store_mut().add_telescope(&written);
        let deeper = At {
            depth: Lvl(at.depth.0.saturating_add(bound)),
            env: under,
            origin: at.origin,
        };
        let left = ctx.eval_in(&inside, branch.body)?;
        let Some((did, proof)) = step(ctx, &deeper, &left, done, item, budget, rec + 1)? else {
            return Ok(None);
        };
        let list = named_term(ctx, deeper.depth, &did, QuoteMode::Folded)?;
        lists.push((branch, hypotheses, list));
        proofs.push((branch, hypotheses, proof, deeper, did));
    }
    let scrutinee = ctx.add(Term::Var(ix), at.origin);
    let list_ty = list_of(ctx, item)?;
    let list_motive = quote(
        ctx.cx_mut(),
        Lvl(at.depth.0 + 1),
        &list_ty,
        QuoteMode::Folded,
    )?;
    let motive_name = ctx.no_name();
    let made: Vec<BranchData> = lists
        .iter()
        .map(|(branch, hypotheses, body)| BranchData {
            body: *body,
            hypotheses: *hypotheses,
            ..**branch
        })
        .collect();
    let range = ctx.cx_mut().store_mut().add_branches(&made);
    let list = ctx.cx_mut().store_mut().add_match(MatchData {
        omitted: data.omitted,
        scrutinee,
        type_con: data.type_con,
        motive_name,
        motive: list_motive,
        branches: range,
        default: None,
        place: None,
        of: data.of,
        respects: data.respects,
        invert: None,
    });
    let list = ctx.add(Term::Match(list), at.origin);
    let did = ctx.eval_in(&at.env, list)?;
    // `append` is stuck on the `match`, so even where each branch converts
    // the whole needs the proof by cases. Each branch proves `Equal(held,
    // append(did, done))` where the `match` refines the variable, so the
    // motive names no binder of its own (`lang.md` 2.6).
    let Some(eq) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
    else {
        return Ok(None);
    };
    let append = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeAppend)
        .ok_or(CoreError::BadId)?;
    let behind = applied(ctx, at, append, &[*item, did, *done])?;
    let goal = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![list_ty, *held, behind]),
    );
    let proof_motive = named_term(ctx, Lvl(at.depth.0 + 1), &goal, QuoteMode::Folded)?;
    let mut made = Vec::with_capacity(proofs.len());
    for (branch, hypotheses, proof, deeper, did) in proofs {
        let body = match proof {
            Some(proof) => proof,
            None => refl(ctx, &deeper, &list_ty, &did, done, item)?,
        };
        made.push(BranchData {
            body,
            hypotheses,
            ..*branch
        });
    }
    let range = ctx.cx_mut().store_mut().add_branches(&made);
    let proof = ctx.cx_mut().store_mut().add_match(MatchData {
        omitted: data.omitted,
        scrutinee,
        type_con: data.type_con,
        motive_name,
        motive: proof_motive,
        branches: range,
        default: None,
        place: None,
        of: data.of,
        respects: data.respects,
        invert: None,
    });
    let proof = ctx.add(Term::Match(proof), at.origin);
    Ok(Some((did, Some(proof))))
}

/// `.Reflexivity` at `value`, a list of `item`: the proof that a list is itself.
fn refl_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &At<'r>,
    item: &Value<'r>,
    value: &Value<'r>,
) -> Elab<'r, TermId> {
    let refl = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeEqualReflexivity)
        .ok_or(CoreError::BadId)?;
    let list = list_of(ctx, item)?;
    let made =
        lus_core::make::ctor_value(ctx.cx(), refl, ctx.cx().region().run(vec![list, *value]));
    Ok(named_term(ctx, at.depth, &made, QuoteMode::Folded)?)
}

/// A length as a count of binders.
fn count(len: usize) -> u32 {
    u32::try_from(len).unwrap_or(u32::MAX)
}

/// `.Reflexivity` at `append(did, done)`: the proof of a branch where conversion
/// alone says it.
fn refl<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &At<'r>,
    list_ty: &Value<'r>,
    did: &Value<'r>,
    done: &Value<'r>,
    item: &Value<'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(refl), Some(append)) = (
        builtins.ctor(Known::PreludeEqualReflexivity),
        builtins.global(Known::PreludeAppend),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let behind = applied(ctx, at, append, &[*item, *did, *done])?;
    let value = lus_core::make::ctor_value(
        ctx.cx(),
        refl,
        ctx.cx().region().run(vec![*list_ty, behind]),
    );
    Ok(named_term(ctx, at.depth, &value, QuoteMode::Folded)?)
}

/// Whether two values are one by conversion, under `depth` locals.
fn same<'r>(
    ctx: &mut Ctx<'_, 'r>,
    depth: Lvl,
    one: &Value<'r>,
    other: &Value<'r>,
) -> Elab<'r, bool> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let (cx, levels) = ctx.core_mut();
    Ok(convert(cx, levels, at, one, other, &mut NoSolving)?.is_equal())
}

/// A call in tail position whose result writes its trace, where the place
/// asks for one whose trace is found: `two()` at the end of a body that
/// wrote before it. Checked against the place, the call meets the trace
/// asked before its arguments, so it asks its `Host` at the trace the body
/// started from, which the effect before it took. Here it is called as it
/// stands and given back as a statement that binds it would be: each field
/// of its result by name, the `Host` behind the `did` the step finds
/// (`lang.md` 4.2). `None` where the place asks no such trace, the
/// expression is no call of a function, or the result has a named field
/// the place does not ask, which would be lost.
///
/// # Cost
///
/// One [`hides_trace`] of the place; where it hides one, one inference of
/// the call and one [`given_back`].
///
/// # Called by
///
/// `crate::block::tail_value`, after the call checked against the place
/// found no `Host`.
pub(crate) fn tail_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    tail: ExprId,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    if !is_tail_call(ctx, tail, expected)? {
        return Ok(None);
    }
    let (term, found) = crate::expr::infer(ctx, tail)?;
    let (Value::TupleTy(have, _), Value::TupleTy(want, _)) =
        (ctx.force(&found)?, ctx.force(expected)?)
    else {
        return Ok(None);
    };
    let store = ctx.cx().store();
    let (Some(have_fields), Some(want_fields)) = (
        store.telescope(have.telescope),
        store.telescope(want.telescope),
    ) else {
        return Ok(None);
    };
    let no_name = ctx.no_name();
    let lost = have_fields.iter().any(|field| {
        field.name != no_name && !want_fields.iter().any(|asked| asked.name == field.name)
    });
    if lost {
        return Ok(None);
    }
    given_back(ctx, term, &found, expected, origin)
}

/// Whether [`tail_call`] reads this expression: a call of a function, not
/// of a constructor, where the place hides its trace.
///
/// # Cost
///
/// One [`hides_trace`] of the place, for a call alone.
pub(crate) fn is_tail_call<'r>(
    ctx: &Ctx<'_, 'r>,
    tail: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, bool> {
    let Expr::Call { head, .. } = ctx.expr(tail) else {
        return Ok(false);
    };
    if matches!(ctx.expr(head), Expr::Ctor(_)) {
        return Ok(false);
    }
    hides_trace(ctx, expected, ctx.depth())
}

/// A call whose result writes its trace, given back as a tuple of the type
/// asked: the call is bound to a local, and each field asked is the field
/// of the local by that name, its `Host` cast where its trace is
/// `append(did, done)`, with `did` found as at an exit (`lang.md` 4.2). A
/// field asked that the result has not, or that has no name, is a `did`,
/// which the trace after it fixes. A field of the result the type does not
/// ask is left in the local. `None` where the two are no tuple types or a
/// trace is not found.
///
/// # Cost
///
/// One [`find`] per trace asked, and one quote of each type.
///
/// # Called by
///
/// [`widen`], [`tail_call`].
fn given_back<'r>(
    ctx: &mut Ctx<'_, 'r>,
    call: TermId,
    have_result: &Value<'r>,
    want_result: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let (Value::TupleTy(have_tuple, _), Value::TupleTy(want_tuple, _)) =
        (ctx.force(have_result)?, ctx.force(want_result)?)
    else {
        return Ok(None);
    };
    let here = ctx.locals_len();
    let made = (|ctx: &mut Ctx<'_, 'r>| -> Elab<'r, Option<TermId>> {
        let result_ty = ctx.quote(have_result)?;
        let name = ctx.made_name("result");
        let result = ctx.push_bound(None, name, *have_result, None);
        let have_fields = ctx
            .cx()
            .store()
            .telescope(have_tuple.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let want_fields = ctx
            .cx()
            .store()
            .telescope(want_tuple.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        // Each field of the result as found: its value, a field of the
        // local, and its type.
        let mut held = Vec::with_capacity(have_fields.len());
        let mut env = have_tuple.env;
        for (number, field) in (0u32..).zip(&have_fields) {
            let ty = ctx.eval_in(&env, field.ty)?;
            let value = Value::Rigid(
                Head::Var(result),
                lus_core::value::Spine::one(Elim::Proj(number, field.name)),
            );
            held.push((field.name, number, value, ty));
            env = env.push(ctx.cx().region(), value);
        }
        // The fields asked, in order: one the found result has by name is
        // that field, cast where its trace is `append(did, done)`; one it
        // has not, or one with no name, is a `did`, an unknown that the
        // trace after it fixes. The result's own `did` is no `did` of the
        // tuple asked: that one holds what came before the call too.
        let mut terms = Vec::with_capacity(want_fields.len());
        let mut env = want_tuple.env;
        let no_name = ctx.no_name();
        for field in &want_fields {
            let ty = ctx.eval_in(&env, field.ty)?;
            let Some((_, number, value, have_ty)) = held
                .iter()
                .find(|(name, ..)| *name == field.name && field.name != no_name)
                .cloned()
            else {
                let (term, value) = ctx.fresh_meta(&ty, origin)?;
                terms.push(term);
                env = env.push(ctx.cx().region(), value);
                continue;
            };
            let base = ctx.quote(&Value::var(result))?;
            let mut term = ctx.add(Term::Proj(base, number, field.name), origin);
            if let Some((host, [trace])) = ctx
                .force(&ty)?
                .call()
                .map(|(id, args)| (id, args.to_vec()))
                .as_ref()
                .map(|(id, args)| (*id, args.as_slice()))
                && Some(host) == ctx.cx().signature().builtins().global(Known::EffectsHost)
                && let Some((did, item, done)) = asked_did(ctx, trace)?
                && let Some((_, [had])) = ctx.force(&have_ty)?.call()
            {
                let had = *had;
                let Some(found) = find(ctx, &had, &done, &item, origin)? else {
                    return Ok(None);
                };
                ctx.unify(origin, &found.did, &did)?;
                if let Some(proof) = found.proof {
                    let Some((cast, _)) = crate::equal_types::cast_along(
                        ctx,
                        origin,
                        term,
                        &have_ty,
                        (0, trace),
                        proof,
                    )?
                    else {
                        return Ok(None);
                    };
                    term = cast;
                }
            } else {
                ctx.unify(origin, &have_ty, &ty)?;
            }
            terms.push(term);
            env = env.push(ctx.cx().region(), value);
        }
        let tuple_ty = ctx.quote(want_result)?;
        let range = ctx.cx_mut().store_mut().add_terms(&terms);
        let tuple = ctx.add(Term::Tuple(tuple_ty, range), origin);
        let bound = ctx.cx_mut().store_mut().add_let(lus_term::term::LetData {
            name,
            ty: result_ty,
            written: lus_term::term::Written::None,
            value: call,
            body: tuple,
        });
        Ok(Some(ctx.add(Term::Let(bound), origin)))
    })(ctx);
    ctx.truncate_locals(here);
    made
}

/// `.Nil` of the events.
fn nil<'r>(ctx: &Ctx<'_, 'r>, item: &Value<'r>) -> Elab<'r, Value<'r>> {
    let nil = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeListNil)
        .ok_or(CoreError::BadId)?;
    Ok(lus_core::make::ctor_value(
        ctx.cx(),
        nil,
        ctx.cx().region().run(vec![*item]),
    ))
}

/// Whether a list is `.Nil`.
fn is_nil<'r>(ctx: &Ctx<'_, 'r>, list: &Value<'r>) -> Elab<'r, bool> {
    let nil = ctx.cx().signature().builtins().ctor(Known::PreludeListNil);
    Ok(matches!(ctx.force(list)?, Value::Ctor(id, ..) if Some(id) == nil))
}

/// `List(item)`.
fn list_of<'r>(ctx: &Ctx<'_, 'r>, item: &Value<'r>) -> Elab<'r, Value<'r>> {
    let list = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeList)
        .ok_or(CoreError::BadId)?;
    Ok(lus_core::make::type_con_value(
        ctx.cx(),
        list,
        ctx.cx().region().run(vec![*item]),
    ))
}

/// A global applied to values, as a value at that depth. The values are
/// applied as they are: written out and read again, a `did` of many layers
/// would be computed again at each layer the step adds.
///
/// # Cost
///
/// One evaluation of the global and one application.
///
/// # Called by
///
/// [`layers_out`], [`bind_layer`].
fn applied<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &At<'r>,
    global: lus_term::ids::GlobalId,
    args: &[Value<'r>],
) -> Elab<'r, Value<'r>> {
    let head = ctx.add_mention(lus_core::make::Head::Global(global), at.origin);
    let fun = ctx.eval_in(&at.env, head)?;
    Ok(lus_core::eval::apply(
        ctx.cx(),
        fun,
        ctx.cx().region().run_of(args),
    )?)
}

/// A lemma of the prelude applied to values and then to proofs that are
/// terms already, as a term at that depth.
fn lemma<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &At<'r>,
    known: Known,
    args: &[Value<'r>],
    proofs: &[TermId],
) -> Elab<'r, TermId> {
    let global = ctx
        .cx()
        .signature()
        .builtins()
        .global(known)
        .ok_or(CoreError::BadId)?;
    call(ctx, at, global, args, proofs)
}

/// The term of a call of a global.
fn call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &At<'r>,
    global: lus_term::ids::GlobalId,
    args: &[Value<'r>],
    proofs: &[TermId],
) -> Elab<'r, TermId> {
    let mut terms = Vec::with_capacity(args.len() + proofs.len());
    for value in args {
        terms.push(named_term(ctx, at.depth, value, QuoteMode::Folded)?);
    }
    terms.extend_from_slice(proofs);
    let head = ctx.add_mention(lus_core::make::Head::Global(global), at.origin);
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    Ok(ctx.add(Term::App(head, range), at.origin))
}

/// A token written where one whose trace is asked as `append(did, done)`
/// is expected: `did` is found from the trace the token holds, as the
/// search finds it for a token it gives, and the token is cast along the
/// proof where conversion alone does not say it (`lang.md` 4.2). It gives
/// the term and its type; `None` where nothing is asked so, and the two
/// types are then unified as they are.
///
/// # Cost
///
/// One force of each type and one [`find`] for the one argument asked so.
///
/// # Called by
///
/// `crate::expr::check_against`, before the two types are unified.
pub(crate) fn fit_written<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    found: &Value<'r>,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let (have, want) = (ctx.force(found)?, ctx.force(expected)?);
    let (Some((have_former, held)), Some((want_former, asked))) = (
        lus_core::value::Former::of(&have),
        lus_core::value::Former::of(&want),
    ) else {
        return Ok(None);
    };
    if have_former != want_former || held.len() != asked.len() {
        return Ok(None);
    }
    for (place, (written, held)) in asked.iter().zip(held.iter()).enumerate() {
        let Some((did, item, done)) = asked_did(ctx, written)? else {
            continue;
        };
        if !crate::equal_types::is_known(ctx, held)? || !crate::equal_types::is_known(ctx, &done)? {
            continue;
        }
        let Some(fit) = find(ctx, held, &done, &item, origin)? else {
            return Ok(None);
        };
        ctx.unify(origin, &fit.did, &did)?;
        let Some(proof) = fit.proof else {
            return Ok(Some((term, *found)));
        };
        return crate::equal_types::cast_along(ctx, origin, term, found, (place, written), proof);
    }
    Ok(None)
}

/// A function whose type writes its trace, where one whose trace its body
/// finds is asked: `puts` where a function to `Host(append(_, done))` is.
/// It is the function called under the binders asked, its result given
/// back with each `did` found as at an exit (`lang.md` 4.2). `None` where
/// the two types differ in anything else.
///
/// # Cost
///
/// One comparison of each binder of the two function types, then one
/// [`find`] per trace of the result.
///
/// # Called by
///
/// `crate::expr::check_against`, before the two types are unified.
pub(crate) fn widen<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    found: &Value<'r>,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let (Value::Pi(have, have_class), Value::Pi(want, want_class)) =
        (ctx.force(found)?, ctx.force(expected)?)
    else {
        return Ok(None);
    };
    if have_class != want_class {
        return Ok(None);
    }
    let store = ctx.cx().store();
    let (Some(have_binders), Some(want_binders)) = (
        store.telescope(have.telescope),
        store.telescope(want.telescope),
    ) else {
        return Ok(None);
    };
    let (have_binders, want_binders) = (have_binders.to_vec(), want_binders.to_vec());
    if have_binders.len() != want_binders.len() {
        return Ok(None);
    }
    let checkpoint = ctx.checkpoint();
    let here = ctx.locals_len();
    let made = (|ctx: &mut Ctx<'_, 'r>| -> Elab<'r, Option<TermId>> {
        let fun = ctx.eval(term)?;
        // The binders asked, each a local, with the type asked; the found
        // function has to take each at its own type.
        let mut vars = Vec::with_capacity(want_binders.len());
        let mut binders = Vec::with_capacity(want_binders.len());
        for (have_binder, want_binder) in have_binders.iter().zip(&want_binders) {
            let want_ty = ctx.eval_in(
                &want.env.extend(ctx.cx().region(), vars.iter().cloned()),
                want_binder.ty,
            )?;
            let have_ty = ctx.eval_in(
                &have.env.extend(ctx.cx().region(), vars.iter().cloned()),
                have_binder.ty,
            )?;
            if !same(ctx, ctx.depth(), &have_ty, &want_ty)? {
                return Ok(None);
            }
            let ty = ctx.quote(&want_ty)?;
            binders.push(lus_term::term::Binder { ty, ..*want_binder });
            let level = ctx.push_bound(None, want_binder.name, want_ty, None);
            vars.push(Value::var(level));
        }
        let inner = ctx.depth();
        let have_result = ctx.close(&have, &vars)?;
        let want_result = ctx.close(&want, &vars)?;
        if !hides_trace(ctx, &want_result, inner)? || hides_trace(ctx, &have_result, inner)? {
            return Ok(None);
        }
        // The call, bound to a local whose fields are given back.
        let head = ctx.quote(&fun)?;
        let mut args = Vec::with_capacity(vars.len());
        for var in &vars {
            args.push(ctx.quote(var)?);
        }
        let range = ctx.cx_mut().store_mut().add_terms(&args);
        let call = ctx.add(Term::App(head, range), origin);
        let Some(body) = given_back(ctx, call, &have_result, &want_result, origin)? else {
            return Ok(None);
        };
        let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
        Ok(Some(ctx.add(Term::Lam(telescope, body), origin)))
    })(ctx);
    ctx.truncate_locals(here);
    match made {
        Ok(Some(term)) => Ok(Some(term)),
        Ok(None) | Err(ElabError::Mismatch(_)) => {
            ctx.rewind(checkpoint);
            Ok(None)
        }
        Err(other) => Err(other),
    }
}
