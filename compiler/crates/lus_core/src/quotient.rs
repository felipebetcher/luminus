//! Quotients (`lang.md` 1.5 and 2.6): `Quotient(T, Related)` of the prelude
//! is the values of `T`, where two related values are one value. Its third
//! parameter, `objective: Objective(T) = _`, is the fact that the values of
//! `T` are objective, which `Equivalent` needs of the values it holds.
//!
//! Its one constructor `.Class` is no record: eta does not read a quotient
//! as `.Class` of its field, no path reads the field, and two classes that
//! are equal say nothing of their values but that they are `Equivalent`.
//! So `Equal` of two classes computes to
//! `Equivalent(T, Related, objective, u, v)`, the
//! least equivalence that holds `Related`, and index unification does not
//! take two classes apart. A `match` on a quotient holds a proof that its
//! branch gives one value for two related values, [`obligation`].

use crate::eval::{Cx, eval_at};
use crate::value::{Env, Value};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, Lvl, Name, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::Signature;
use lus_term::term::{Binder, PiClass, Term, Written};

/// Whether `id` is the former `Quotient` of the prelude.
///
/// # Cost
///
/// One lookup in the table of the prelude.
pub fn is_quotient(signature: &Signature, id: TypeConId) -> bool {
    signature.builtins().type_con(Known::PreludeQuotient) == Some(id)
}

/// Whether `id` is `.Class`, the constructor of `Quotient`.
///
/// # Cost
///
/// One lookup in the table of the prelude.
pub fn is_class(signature: &Signature, id: CtorId) -> bool {
    signature.builtins().ctor(Known::PreludeQuotientClass) == Some(id)
}

/// The row of `Equal` at `Quotient(T, Related, objective)` between
/// `.Class(u)` and `.Class(v)`: the term
/// `Equivalent(T, Related, objective, u, v)`, its parts quoted at `depth`.
/// `None` where the prelude has no `Equivalent`.
///
/// # Cost
///
/// Five quotes, and one application written.
///
/// # Called by
///
/// `crate::equality::unfold_eq`.
pub(crate) fn equality<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    (carrier, related, objective): (&Value<'r>, &Value<'r>, &Value<'r>),
    (one, other): (&Value<'r>, &Value<'r>),
) -> Result<Option<TermId>, CoreError> {
    let Some(equivalent) = cx.signature().builtins().type_con(Known::PreludeEquivalent) else {
        return Ok(None);
    };
    let mode = crate::quote::QuoteMode::Folded;
    let parts = [
        crate::quote::quote(cx, depth, carrier, mode)?,
        crate::quote::quote(cx, depth, related, mode)?,
        crate::quote::quote(cx, depth, objective, mode)?,
        crate::quote::quote(cx, depth, one, mode)?,
        crate::quote::quote(cx, depth, other, mode)?,
    ];
    let head = crate::make::add_type_con(cx, equivalent, lus_term::ids::Origin::CHECKER);
    let args = cx.store_mut().add_terms(&parts);
    Ok(Some(cx.store_mut().add(
        Term::App(head, args),
        lus_term::ids::Origin::CHECKER,
    )))
}

/// What a `match` on `Quotient(T, Related, objective)` owes, at `depth`, the
/// scope of
/// the `match`: `function (a: T, b: T, related: Related(a, b)) ->
/// Equal(motive, branch(a), branch(b))`, with `branch` the body of its one
/// branch, which stands under its field and then its `hypotheses`, and
/// `motive` the type of the `match` at the class of `b`; `names` names the
/// three parameters, for the errors that print them. Each hypothesis of
/// the branch is a proof, which no rule reads (`lang.md` 1.5), so `related`
/// stands for it. `None` where that type is a claim, whose two values are
/// one. Where it differs at the class of `a` and at the class of `b`,
/// `branch(a)` is cast to the type at `b`, as Lean's `Quot.rec` owes.
///
/// # Cost
///
/// Evaluates the motive twice and the branch twice under three fresh
/// variables, compares the two motives, and quotes the parts of the
/// function type it writes.
///
/// # Mirrors
///
/// `lus_kernel::quotient::respected` asks the same of each match on a
/// quotient, from `lang.md` 2.6.
///
/// # Called by
///
/// The typing of a match on a quotient, and `lus_elab::quotient::respects`.
pub fn obligation<'r>(
    cx: &mut Cx<'r>,
    levels: &mut crate::level::LevelGraph,
    depth: Lvl,
    env: &Env<'r>,
    (carrier, related, objective): (&Value<'r>, &Value<'r>, &Value<'r>),
    (motive, branch, hypotheses): (TermId, TermId, u32),
    names: [Name; 3],
) -> Result<Obligation<'r>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(eq), Some(class)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.ctor(Known::PreludeQuotientClass),
    ) else {
        return Err(CoreError::Malformed);
    };
    let region = cx.region();
    let a = Value::var(depth);
    let b = Value::var(Lvl(depth.0.saturating_add(1)));
    let inner = Lvl(depth.0.saturating_add(3));
    // The class of each, at one mention of `.Class` each.
    let [class_a, class_b] = [a, b].map(|value| {
        crate::make::ctor_value(
            cx,
            class,
            region.run(vec![*carrier, *related, *objective, value]),
        )
    });
    let at_a = eval_at(cx, &env.push(region, class_a), motive, 0)?;
    let at_b = eval_at(cx, &env.push(region, class_b), motive, 0)?;
    let shared: &Cx<'r> = cx;
    let lookup = |level: Lvl| match level.0.checked_sub(depth.0) {
        None => shared.local_type(level),
        Some(0 | 1) => Some(*carrier),
        Some(_) => None,
    };
    if crate::class::is_claim(shared, crate::class::Locals::Lookup(inner, &lookup), &at_b)? {
        return Ok(Obligation::None);
    }
    let depends = !crate::conv::converts_unsolved(cx, levels, inner, &at_a, &at_b)?;
    let proof = Value::var(Lvl(depth.0.saturating_add(2)));
    let under = |value: Value<'r>| {
        let held = env.push(region, value);
        held.extend(region, (0..hypotheses).map(|_| proof))
    };
    let one = eval_at(cx, &under(a), branch, 0)?;
    let other = eval_at(cx, &under(b), branch, 0)?;
    let mode = crate::quote::QuoteMode::Folded;
    // A type that depends on the class is two types at two related values:
    // the branch at `a` is cast to the type at `b`, along `ap` of the type
    // over the quotient, between the two classes, which `Step` of `related`
    // proves equal (`lang.md` 1.5, 2.6).
    let one = match depends {
        false => crate::quote::quote(cx, inner, &one, mode)?,
        true => {
            let step = builtins
                .ctor(Known::PreludeEquivalentStep)
                .ok_or(CoreError::Malformed)?;
            let quotient = crate::make::type_con_value(
                cx,
                builtins
                    .type_con(Known::PreludeQuotient)
                    .ok_or(CoreError::Malformed)?,
                region.run(vec![*carrier, *related, *objective]),
            );
            let quotient = crate::quote::quote(cx, inner, &quotient, mode)?;
            let classes = Value::var(inner);
            let body = eval_at(cx, &env.push(region, classes), motive, 0)?;
            let body = crate::quote::quote(cx, Lvl(inner.0.saturating_add(1)), &body, mode)?;
            let stepped = crate::make::ctor_value(
                cx,
                step,
                region.run(vec![*carrier, *related, *objective, a, b, proof]),
            );
            let parts = [
                crate::quote::quote(cx, inner, &at_a, mode)?,
                crate::quote::quote(cx, inner, &at_b, mode)?,
                crate::quote::quote(cx, inner, &one, mode)?,
                crate::quote::quote(cx, inner, &class_a, mode)?,
                crate::quote::quote(cx, inner, &class_b, mode)?,
                crate::quote::quote(cx, inner, &stepped, mode)?,
            ];
            let [from, to, value, left, right, along] = parts;
            let origin = lus_term::ids::Origin::CHECKER;
            let store = cx.store_mut();
            let blank = names[0];
            let parameter =
                store.add_telescope(&[Binder::new(blank, quotient, Written::None, false)]);
            let family = store.add(Term::Lam(parameter, body), origin);
            let eq = store.add_ap(
                lus_term::term::ApData {
                    family,
                    left,
                    right,
                    eq: along,
                },
                origin,
            );
            store.add_cast(
                lus_term::term::CastData {
                    from,
                    to,
                    eq,
                    value,
                },
                origin,
            )
        }
    };
    let carrier_outer = crate::quote::quote(cx, depth, carrier, mode)?;
    let carrier_inner = crate::quote::quote(cx, Lvl(depth.0.saturating_add(1)), carrier, mode)?;
    let related_term = crate::quote::quote(cx, Lvl(depth.0.saturating_add(2)), related, mode)?;
    let parts = [
        crate::quote::quote(cx, inner, &at_b, mode)?,
        one,
        crate::quote::quote(cx, inner, &other, mode)?,
    ];
    let origin = lus_term::ids::Origin::CHECKER;
    let head = crate::make::add_type_con(cx, eq, origin);
    let store = cx.store_mut();
    let var = |store: &mut lus_term::store::TermStore, ix: u32| {
        store.add(Term::Var(lus_term::ids::Ix(ix)), origin)
    };
    let (a_in, b_in) = (var(store, 1), var(store, 0));
    let pair = store.add_terms(&[a_in, b_in]);
    let related_ty = store.add(Term::App(related_term, pair), origin);
    let telescope = store.add_telescope(&[
        // `a` and `b` are named in the type of `related`, so they are
        // implicit, as in a lemma the program writes (`lang.md` 2.3).
        Binder::new(names[0], carrier_outer, Written::None, true),
        Binder::new(names[1], carrier_inner, Written::None, true),
        Binder::new(names[2], related_ty, Written::None, false),
    ]);
    let args = store.add_terms(&parts);
    let equal = store.add(Term::App(head, args), origin);
    let goal = store.add(Term::Pi(telescope, equal, PiClass::Computed), origin);
    let identity = Env::identity(cx.region(), depth);
    Ok(Obligation::Owes(eval_at(cx, &identity, goal, 0)?))
}

/// What a `match` on a quotient owes.
pub enum Obligation<'r> {
    /// Nothing: its type is a claim.
    None,
    /// The proof of this function type.
    Owes(Value<'r>),
}
