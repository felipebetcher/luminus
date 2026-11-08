//! Quotients (`lang.md` 1.5, 2.6). `Quotient(T, Related)` of the prelude is
//! the values of `T`, where two related values are one value. Its
//! constructor `.Class` is no record: no eta reads a quotient as `.Class` of
//! its field, no path reads the field, and index unification does not take
//! two classes apart. A `match` on a quotient whose type is no claim holds a
//! proof that its one branch gives one value for two related values.

use lus_core::ids::{CtorId, Lvl, Origin, TypeConId};
use lus_core::library::Known;
use lus_core::store::Terms;
use lus_core::term::MatchData;

use crate::eval::{apply, binder_type, binders, eval, open, whnf};
use crate::typing::{Context, Local, type_of};
use crate::value::{Few, Value, ValueKind, few};
use crate::{Kernel, Refusal, Why};

/// Whether `id` is the former `Quotient` of the prelude.
pub(crate) fn is_quotient<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId) -> bool {
    kernel.signature.builtins().type_con(Known::PreludeQuotient) == Some(id)
}

/// Whether `id` is `.Class`, the constructor of `Quotient`.
///
/// # Cost
///
/// One look in the table of the prelude.
pub(crate) fn is_class<S: Terms>(kernel: &Kernel<'_, S>, id: CtorId) -> bool {
    kernel
        .signature
        .builtins()
        .ctor(Known::PreludeQuotientClass)
        == Some(id)
}

/// Checks what a `match` on a quotient holds, `ty` the type of its
/// scrutinee in weak head normal form (`lang.md` 2.6). Its one branch, with
/// no catch-all, stands under the field `x` and its hypotheses, which are
/// proofs and are read as `related`. With `a`,
/// `b` and `related` fresh, of `T`, `T` and `Related(a, b)`: where the type
/// of the `match` at `.Class(b)` is a claim nothing is owed; otherwise the
/// `match` holds a proof whose type is a function of three parameters, of
/// those three types, to `Equal(motive(.Class(b)), branch(a), branch(b))`,
/// with `branch(a)` cast from the type at `.Class(a)` where the two types
/// differ. A `match` on anything
/// else holds no such proof.
///
/// # Cost
///
/// Two evaluations of the motive and of the branch, the type of the proof,
/// and five conversions.
///
/// # Mirrors
///
/// [`lus_core::quotient::obligation`], what the checker says a match on a
/// quotient owes.
///
/// # Called by
///
/// `crate::matching::type_of_match`.
pub(crate) fn respected<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    ty: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    let quotient = data.type_con.is_some_and(|id| is_quotient(kernel, id));
    if !quotient {
        return match data.respects {
            None => Ok(()),
            Some(proof) => Err(kernel.refuse_at(proof, Why::Malformed)),
        };
    }
    let builtins = kernel.signature.builtins();
    let (Some(class), Some(eq)) = (
        builtins.ctor(Known::PreludeQuotientClass),
        builtins.type_con(Known::PreludeEqual),
    ) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let ValueKind::TypeCon(_, args, ..) = ty.kind() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    // The parameters of `Quotient`: the carrier, the relation and the fact
    // that the carrier is objective (`lang.md` 1.5).
    let [carrier, related, objective] = args.as_slice() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let branches = kernel.store.branches(data.branches).to_vec();
    let [branch] = branches.as_slice() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if data.default.is_some() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let hypotheses = kernel.store.telescope_len(branch.hypotheses);
    let depth = cx.depth();
    let a = Value::var(depth);
    let b = Value::var(Lvl(depth.0.saturating_add(1)));
    let r = Value::var(Lvl(depth.0.saturating_add(2)));
    let class_of = |value: &Value| {
        Value::new(ValueKind::ctor(
            class,
            few![
                carrier.clone(),
                related.clone(),
                objective.clone(),
                value.clone()
            ],
        ))
    };
    let at_a = eval(kernel, &cx.env().push(class_of(&a)), data.motive)?;
    let at_b = eval(kernel, &cx.env().push(class_of(&b)), data.motive)?;
    let relation = apply(kernel, related, few![a.clone(), b.clone()], at)?;
    let inner = cx
        .push(Local {
            ty: carrier.clone(),
            definition: None,
        })
        .push(Local {
            ty: carrier.clone(),
            definition: None,
        })
        .push(Local {
            ty: relation.clone(),
            definition: None,
        });
    if crate::claims::is_claim(kernel, &inner, &at_b)? {
        return Ok(());
    }
    let depends = !crate::conv::conv_in(kernel, &inner, &at_a, &at_b)?;
    let Some(proof) = data.respects else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    // Each hypothesis of the branch is a proof, which no rule reads, so
    // `related` stands for it.
    let under = |value: &Value| {
        let held = cx.env().push(value.clone());
        held.extend(
            (0..hypotheses)
                .map(|_| r.clone())
                .collect::<Vec<_>>()
                .as_slice(),
        )
    };
    let one = eval(kernel, &under(&a), branch.body)?;
    let other = eval(kernel, &under(&b), branch.body)?;
    // Where the type depends on the class, the branch at `a` is cast to the
    // type at `b` (`lang.md` 2.6). No proof is built: no rule reads one.
    let one = match depends {
        false => one,
        true => Value::new(ValueKind::cast(at_a, at_b.clone(), one, Few::new())),
    };
    let owed = Value::new(ValueKind::type_con(eq, few![at_b, one, other]));
    let held = type_of(kernel, cx, proof)?;
    let held = whnf(kernel, &held)?;
    let ValueKind::Pi(telescope, result, _) = held.kind() else {
        return Err(kernel.refuse_at(proof, Why::Mismatch));
    };
    let list = binders(kernel, telescope, at)?;
    if list.len() != 3 {
        return Err(kernel.refuse_at(proof, Why::Mismatch));
    }
    let wanted = [carrier.clone(), carrier.clone(), relation];
    let given = [a, b, r];
    // Each parameter is read under the ones before it.
    let mut scope = cx.clone();
    for (place, (binder, want)) in list.iter().zip(&wanted).enumerate() {
        let found = binder_type(kernel, telescope, binder, &given[..place])?;
        if !crate::conv::conv_in(kernel, &scope, &found, want)? {
            return Err(kernel.refuse_at(proof, Why::Mismatch));
        }
        scope = scope.push(Local {
            ty: want.clone(),
            definition: None,
        });
    }
    let result = open(kernel, result, &given, at)?;
    if !crate::conv::conv_in(kernel, &inner, &result, &owed)? {
        return Err(kernel.refuse_at(proof, Why::Mismatch));
    }
    Ok(())
}
