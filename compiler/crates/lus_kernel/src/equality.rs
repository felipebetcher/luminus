//! `Equal(a, b)` computed from the type of its two sides (`lang.md` 1.5). The
//! prelude's `Equal` is a former of claims, and once the head of the type of
//! the two sides is known it stands for another claim: the equality of two
//! functions at every point, of two claims each implying the other, of two
//! tuples or two values of one constructor field by field, and `Empty` for
//! two constructors or two formers that differ. Conversion reads an `Equal`
//! as it stands first, and as what it stands for where that does not tell;
//! typing reads it so where a proof is called or projected.
//!
//! A field whose type names an earlier field is compared cast along `ap` of
//! its type over the earlier fields, and two function types and two tuple
//! types by the types of their binders and fields. What is not computed
//! this far stays `Equal` as written: two sides one of which is stuck, at a
//! type of more than one constructor, two applications of one former, and
//! floats, addresses and other declared types but for two literals that
//! differ. Two values of an integer type stand for the equality of their
//! numbers.

use lus_core::store::Terms;

use lus_core::ids::{CtorId, Name, Origin, TypeConId};
use lus_core::library::Known;
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, PiClass, Written};
use num_bigint::BigUint;

use crate::eval::{binder_type, binders, ctor_shape, placeholders, whnf};
use crate::typing::Context;
use crate::value::few;
use crate::value::{Closure, Elim, Few, Made, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// True when `id` is the prelude's `Equal`.
pub(crate) fn is_eq<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId) -> bool {
    kernel.signature.builtins().type_con(Known::PreludeEqual) == Some(id)
}

/// What `value`, in weak head normal form in `cx`, stands for when it is an
/// `Equal` the table of `lang.md` 1.5 computes; `None` for any other value, and
/// for an `Equal` that is stuck.
///
/// # Cost
///
/// One `whnf` of the type of the two sides, one walk of it as a claim, and
/// what the row that applies reads: the binders of a function type or of a
/// tuple type, or the `whnf` of the two sides and the fields of their
/// constructor. Nothing is kept.
///
/// # Mirrors
///
/// [`lus_core::equality::unfold_eq`], the rows as the checker writes them.
pub(crate) fn unfolded<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let ValueKind::TypeCon(id, args, ..) = value.kind() else {
        return Ok(None);
    };
    if !is_eq(kernel, *id) {
        return Ok(None);
    }
    // An `Equal` given fewer than its three arguments is a function that
    // waits for the others, and stands for nothing yet.
    let [of, left, right] = args.as_slice() else {
        return Ok(None);
    };
    let of = whnf(kernel, of)?;
    // Any two values of a claim are one, so their equality holds and says
    // nothing.
    if crate::claims::is_claim(kernel, cx, &of)? {
        return Ok(former(kernel, Known::PreludeUnit));
    }
    match of.kind() {
        ValueKind::Pi(telescope, closure, _) => {
            pointwise(kernel, *id, telescope, closure, left, right)
        }
        // Sorts are one by their level alone, so an equality of two types
        // computes alike at every sort: two claims are equal when each
        // implies the other, a claim and a type that is none stay as they
        // are, and two types of two formers are not equal.
        ValueKind::Sort(..) => {
            let one = crate::claims::is_claim(kernel, cx, left)?;
            let other = crate::claims::is_claim(kernel, cx, right)?;
            match (one, other) {
                (true, true) => both_ways(kernel, *id, left, right),
                (false, false) => types(kernel, cx, *id, &of, left, right),
                _ => Ok(None),
            }
        }
        ValueKind::TupleTy(telescope, _) => {
            let count = crate::eval::binder_count(kernel, telescope, Origin::CHECKER)?;
            let left = components(kernel, left, count)?;
            let right = components(kernel, right, count)?;
            fieldwise(kernel, *id, telescope, &left, &right)
        }
        ValueKind::TypeCon(..) => match numbers(kernel, left, right)? {
            Some(same) => Ok(if same {
                former(kernel, Known::PreludeUnit)
            } else {
                empty(kernel)
            }),
            None => constructors(kernel, *id, &of, left, right),
        },
        _ => match literals(kernel, left, right)? {
            Some(empty) => Ok(Some(empty)),
            None => words(kernel, *id, &of, left, right),
        },
    }
}

/// Whether two equalities, by their arguments, are one of two words and one
/// of two numbers, `Natural` or `Integer`: the case where their arguments differ and
/// what they stand for may not (`lang.md` 1.5).
///
/// # Cost
///
/// A `whnf` of the type each of the two is at, and a look at its head.
pub(crate) fn words_against_numbers<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    one: &Few<Value>,
    other: &Few<Value>,
) -> Result<bool, Refusal> {
    let (Some(of), Some(other_of)) = (one.first(), other.first()) else {
        return Ok(false);
    };
    let builtins = kernel.signature.builtins();
    let (integer, nat, int) = (
        builtins.global(Known::FixedIntegersFixedInteger),
        builtins.type_con(Known::PreludeNatural),
        builtins.type_con(Known::PreludeInteger),
    );
    let word =
        |value: &Value| matches!(value.kind(), ValueKind::Global(id, ..) if Some(*id) == integer);
    let number = |value: &Value| matches!(value.kind(), ValueKind::TypeCon(id, _, ..) if Some(*id) == nat || Some(*id) == int);
    let of = whnf(kernel, of)?;
    let other_of = whnf(kernel, other_of)?;
    Ok((word(&of) && number(&other_of)) || (number(&of) && word(&other_of)))
}

/// Two values of an integer type, `FixedInteger(sign, width)`, are equal when
/// their numbers are: `natural` of each where the sign is `.Unsigned`, `integer` of
/// each where it is `.Signed` or not known (`lang.md` 1.5).
fn words<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    of: &Value,
    left: &Value,
    right: &Value,
) -> Result<Option<Value>, Refusal> {
    let builtins = kernel.signature.builtins();
    let (Some(integer), Some(nat_of), Some(int_of), Some(nat), Some(int)) = (
        builtins.global(Known::FixedIntegersFixedInteger),
        builtins.global(Known::FixedIntegersNatural),
        builtins.global(Known::FixedIntegersInteger),
        builtins.type_con(Known::PreludeNatural),
        builtins.type_con(Known::PreludeInteger),
    ) else {
        return Ok(None);
    };
    let unsigned_ctor = builtins.ctor(Known::FixedIntegersSignUnsigned);
    let ValueKind::Global(head, spine, ..) = of.kind() else {
        return Ok(None);
    };
    if *head != integer {
        return Ok(None);
    }
    let [Elim::App(keys)] = spine.as_slice() else {
        return Ok(None);
    };
    let [sign, width] = keys.as_slice() else {
        return Ok(None);
    };
    let sign_now = whnf(kernel, sign)?;
    let unsigned =
        matches!(sign_now.kind(), ValueKind::Ctor(ctor, _, ..) if Some(*ctor) == unsigned_ctor);
    let read = |side: &Value| -> Value {
        let args: Few<Value> = match unsigned {
            true => [width.clone(), side.clone()].into_iter().collect(),
            false => [sign.clone(), width.clone(), side.clone()]
                .into_iter()
                .collect(),
        };
        let reader = if unsigned { nat_of } else { int_of };
        Value::new(ValueKind::Global(reader, few![Elim::App(args)], None))
    };
    let number = Value::new(ValueKind::type_con(
        if unsigned { nat } else { int },
        Few::new(),
    ));
    Ok(Some(eq(id, number, read(left), read(right))))
}

/// Two types of no claim, of the sort `of`, in `cx`: two function types of
/// one kind are equal when their binders are, the target's against the
/// source's, and their results under them, and two of two kinds are not;
/// two tuple types are equal when their fields are, each under the ones
/// before it; and two types of two formers are not equal (`lang.md` 1.5).
/// Two applications of one former, two sorts, and two function types whose
/// kinds are not known yet stay as they are.
fn types<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    id: TypeConId,
    of: &Value,
    left: &Value,
    right: &Value,
) -> Result<Option<Value>, Refusal> {
    let left = whnf(kernel, left)?;
    let right = whnf(kernel, right)?;
    match (left.kind(), right.kind()) {
        (ValueKind::Pi(one, result, kind), ValueKind::Pi(other, other_result, other_kind)) => {
            let count = crate::eval::binder_count(kernel, one, Origin::CHECKER)?;
            if count != crate::eval::binder_count(kernel, other, Origin::CHECKER)? {
                return Ok(empty(kernel));
            }
            // Two kinds are never equal. A kind not known yet may be made
            // one by an instance, so the equality then stays as it is
            // written (`lang.md` 1.5).
            let apart = crate::conv::kinds_apart(kernel, cx, (&left, *kind), (&right, *other_kind));
            // A class that cannot be read is no class known.
            match apart.unwrap_or(None) {
                Some(true) => Ok(empty(kernel)),
                Some(false) => {
                    functions(kernel, id, of, (one, result), (other, other_result)).map(Some)
                }
                None => Ok(None),
            }
        }
        (ValueKind::TupleTy(one, _), ValueKind::TupleTy(other, _)) => {
            let (list, other_list) = (
                binders(kernel, one, Origin::CHECKER)?,
                binders(kernel, other, Origin::CHECKER)?,
            );
            // A some-type is a tuple type (`lang.md` 2.13), and against a
            // plain one it is compared by the rule for tuples.
            if list.len() != other_list.len() {
                return Ok(empty(kernel));
            }
            tuples(kernel, id, of, (one, &list), (other, &other_list)).map(Some)
        }
        _ => Ok(formers(kernel, &left, &right)?
            .then(|| empty(kernel))
            .flatten()),
    }
}

/// `function (y_1: T_1, .., y_n: T_n) -> body`, erased, over `count` new
/// variables: `build` gives the type of each binder and the body from them.
fn erased_pi<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    names: &[Name],
    count: usize,
    build: impl FnOnce(&mut Kernel<'_, S>, &[Value]) -> Result<(Vec<Value>, Value), Refusal>,
) -> Result<Value, Refusal> {
    let number = u32::try_from(count).map_err(|_| kernel.refuse(Origin::CHECKER, Why::Limit))?;
    let first = placeholders(kernel, number, Origin::CHECKER)?;
    let vars = crate::eval::fresh(first, count);
    let (types, body) = build(kernel, &vars)?;
    let binders = (0..count)
        .map(|at| made_binder(names.get(at).copied().unwrap_or(Name(0))))
        .collect();
    let telescope = Telescope::of_made(Made {
        binders,
        first,
        types,
        some: false,
    });
    let body = Closure::Value {
        first,
        count: number,
        value: body,
    };
    Ok(Value::new(ValueKind::Pi(telescope, body, PiClass::Zero)))
}

/// The values of the source's binders that stand for `targets`, values of
/// the target's: each cast back from its type in `to` to its type in
/// `from`, in order.
fn cast_back<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    (from, list): (&Telescope, &[Binder]),
    (to, other_list): (&Telescope, &[Binder]),
    targets: &[Value],
) -> Result<(Vec<Value>, Vec<Value>), Refusal> {
    let mut sources = Vec::with_capacity(targets.len());
    let mut target_types = Vec::with_capacity(targets.len());
    for (at, target) in targets.iter().enumerate() {
        let (Some(binder), Some(other_binder)) = (list.get(at), other_list.get(at)) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let theirs = binder_type(kernel, to, other_binder, targets.get(..at).unwrap_or(&[]))?;
        let mine = binder_type(kernel, from, binder, &sources)?;
        target_types.push(theirs.clone());
        sources.push(Value::new(ValueKind::cast(
            theirs,
            mine,
            target.clone(),
            Few::new(),
        )));
    }
    Ok((sources, target_types))
}

/// Two function types of `count` binders, equal: the tuple of `d_1` to
/// `d_n`, each the equality of a binder of the target with the one of the
/// source under the target's binders before it, and of the result, the
/// equality of the two results under all of them.
fn functions<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    of: &Value,
    (one, result): (&Telescope, &Closure),
    (other, other_result): (&Telescope, &Closure),
) -> Result<Value, Refusal> {
    let at = Origin::CHECKER;
    let (list, other_list) = (binders(kernel, one, at)?, binders(kernel, other, at)?);
    let names: Vec<Name> = other_list.iter().map(|binder| binder.name).collect();
    let mut fields = Vec::with_capacity(list.len() + 1);
    for place in 0..list.len() {
        let (Some(binder), Some(other_binder)) = (list.get(place), other_list.get(place)) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        let field = erased_pi(kernel, &names, place, |kernel, ys| {
            let (xs, mut types) = cast_back(kernel, (one, &list), (other, &other_list), ys)?;
            let theirs = binder_type(kernel, other, other_binder, ys)?;
            let mine = binder_type(kernel, one, binder, &xs)?;
            types.truncate(place);
            Ok((types, eq(id, of.clone(), theirs, mine)))
        })?;
        // The first binder stands under none: its equality is no function.
        let field = match (place, field.kind()) {
            (0, ValueKind::Pi(_, Closure::Value { value, .. }, _)) => value.clone(),
            _ => field,
        };
        fields.push(field);
    }
    let count = list.len();
    let results = erased_pi(kernel, &names, count, |kernel, ys| {
        let (xs, types) = cast_back(kernel, (one, &list), (other, &other_list), ys)?;
        let source = crate::eval::open(kernel, result, &xs, at)?;
        let target = crate::eval::open(kernel, other_result, ys, at)?;
        Ok((types, eq(id, of.clone(), source, target)))
    })?;
    fields.push(results);
    let mut field_names = names;
    field_names.push(field_names.last().copied().unwrap_or(Name(0)));
    made_tuple(kernel, &field_names, fields)
}

/// Two tuple types of `n` fields, equal: the tuple of `f_1` to `f_n`, each
/// the equality of a field of the source with the one of the target under
/// the source's fields before it, the target's read at them cast.
fn tuples<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    of: &Value,
    (one, list): (&Telescope, &[Binder]),
    (other, other_list): (&Telescope, &[Binder]),
) -> Result<Value, Refusal> {
    let names: Vec<Name> = list.iter().map(|binder| binder.name).collect();
    let mut fields = Vec::with_capacity(list.len());
    for place in 0..list.len() {
        let (Some(binder), Some(other_binder)) = (list.get(place), other_list.get(place)) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let field = erased_pi(kernel, &names, place, |kernel, xs| {
            // The target's fields before this one, the source's cast.
            let (targets, mut types) = cast_back(kernel, (other, other_list), (one, list), xs)?;
            let mine = binder_type(kernel, one, binder, xs)?;
            let theirs = binder_type(kernel, other, other_binder, &targets)?;
            types.truncate(place);
            Ok((types, eq(id, of.clone(), mine, theirs)))
        })?;
        let field = match (place, field.kind()) {
            (0, ValueKind::Pi(_, Closure::Value { value, .. }, _)) => value.clone(),
            _ => field,
        };
        fields.push(field);
    }
    made_tuple(kernel, &names, fields)
}

/// The tuple type of `types`, none of which names another, each named so.
fn made_tuple<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    names: &[Name],
    types: Vec<Value>,
) -> Result<Value, Refusal> {
    let count =
        u32::try_from(types.len()).map_err(|_| kernel.refuse(Origin::CHECKER, Why::Limit))?;
    let first = placeholders(kernel, count, Origin::CHECKER)?;
    let binders = (0..types.len())
        .map(|at| made_binder(names.get(at).copied().unwrap_or(Name(0))))
        .collect();
    Ok(Value::new(ValueKind::TupleTy(
        Telescope::of_made(Made {
            binders,
            first,
            types,
            some: false,
        }),
        None,
    )))
}

/// The former `known` of the prelude, applied to nothing.
fn former<S: Terms>(kernel: &Kernel<'_, S>, known: Known) -> Option<Value> {
    let id = kernel.signature.builtins().type_con(known)?;
    Some(Value::new(ValueKind::type_con(id, Few::new())))
}

/// `Empty`, the claim with no proof.
fn empty<S: Terms>(kernel: &Kernel<'_, S>) -> Option<Value> {
    former(kernel, Known::PreludeEmpty)
}

/// `Equal(of, left, right)`.
fn eq(id: TypeConId, of: Value, left: Value, right: Value) -> Value {
    Value::new(ValueKind::type_con(
        id,
        [of, left, right].into_iter().collect(),
    ))
}

/// Two functions are equal at every point: `function (x: A) -> Equal(B, a(x),
/// b(x))`, over the binders of their type as written there, and erased.
fn pointwise<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    telescope: &Telescope,
    closure: &Closure,
    left: &Value,
    right: &Value,
) -> Result<Option<Value>, Refusal> {
    let count = crate::eval::binder_count(kernel, telescope, Origin::CHECKER)?;
    let count = u32::try_from(count).map_err(|_| kernel.refuse(Origin::CHECKER, Why::Limit))?;
    let first = placeholders(kernel, count, Origin::CHECKER)?;
    let vars = crate::eval::fresh(first, count as usize);
    let result = crate::eval::open(kernel, closure, &vars, Origin::CHECKER)?;
    let left = crate::eval::apply(kernel, left, vars.clone(), Origin::CHECKER)?;
    let right = crate::eval::apply(kernel, right, vars, Origin::CHECKER)?;
    let body = Closure::Value {
        first,
        count,
        value: eq(id, result, left, right),
    };
    Ok(Some(Value::new(ValueKind::Pi(
        telescope.clone(),
        body,
        PiClass::Zero,
    ))))
}

/// Two claims are equal when each implies the other: `(to: function (p: a)
/// -> b, back: function (q: b) -> a)`.
fn both_ways<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    left: &Value,
    right: &Value,
) -> Result<Option<Value>, Refusal> {
    let names = sides(kernel, id);
    let implies = |kernel: &mut Kernel<'_, S>, from: &Value, to: &Value, name: Name| {
        let first = placeholders(kernel, 1, Origin::CHECKER)?;
        let binder = made_binder(name);
        let telescope = Telescope::of_made(Made {
            binders: vec![binder],
            first,
            types: vec![from.clone()],
            some: false,
        });
        let body = Closure::Value {
            first,
            count: 1,
            value: to.clone(),
        };
        Ok::<_, Refusal>(Value::new(ValueKind::Pi(
            telescope,
            body,
            PiClass::Computed,
        )))
    };
    let to = implies(kernel, left, right, names.0)?;
    let back = implies(kernel, right, left, names.1)?;
    let first = placeholders(kernel, 2, Origin::CHECKER)?;
    Ok(Some(Value::new(ValueKind::TupleTy(
        Telescope::of_made(Made {
            binders: vec![made_binder(names.0), made_binder(names.1)],
            first,
            types: vec![to, back],
            some: false,
        }),
        None,
    ))))
}

/// The names of the two sides of `Equal`, which name the binders it makes: a
/// name is for printing only.
fn sides<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId) -> (Name, Name) {
    let params = kernel
        .signature
        .type_con(id)
        .and_then(|decl| kernel.store.telescope(decl.own_params));
    match params {
        Some([_, left, right, ..]) => (left.name, right.name),
        _ => (Name(0), Name(0)),
    }
}

/// A binder written with nothing, given by its name, of a type the kernel
/// made.
fn made_binder(name: Name) -> Binder {
    Binder::new(
        name,
        lus_core::ids::TermId::new(u32::MAX),
        Written::None,
        false,
    )
}

/// The `count` fields of `value`, a value of a tuple type: its components
/// where it is written out, and its projections otherwise.
fn components<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    count: usize,
) -> Result<Vec<Value>, Refusal> {
    let normal = whnf(kernel, value)?;
    if let ValueKind::Tuple(fields) = normal.kind()
        && fields.len() == count
    {
        return Ok(fields.to_vec());
    }
    let mut out = Vec::with_capacity(count);
    for at in 0..count {
        let number = u32::try_from(at).map_err(|_| kernel.refuse(Origin::CHECKER, Why::Limit))?;
        out.push(crate::eval::project(
            kernel,
            value,
            number,
            Origin::CHECKER,
        )?);
    }
    Ok(out)
}

/// Two values of the fields of `telescope`, `left` and `right`, equal
/// field by field: the tuple type of `Equal(T_i, left_i, right_i)`, each named
/// as its field. Where the type of a field names earlier fields, its two
/// sides have two types: the left one is cast to the right one's type, and
/// the two are compared at that type. No proof of the cast is built: no
/// rule reads one.
fn fieldwise<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    telescope: &Telescope,
    left: &[Value],
    right: &[Value],
) -> Result<Option<Value>, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let count =
        u32::try_from(list.len()).map_err(|_| kernel.refuse(Origin::CHECKER, Why::Limit))?;
    let first = placeholders(kernel, count, Origin::CHECKER)?;
    let vars = crate::eval::fresh(first, list.len());
    let mut made = Vec::with_capacity(list.len());
    let mut types = Vec::with_capacity(list.len());
    for (at, binder) in list.iter().enumerate() {
        let earlier = vars.get(..at).unwrap_or(&[]);
        let ty = binder_type(kernel, telescope, binder, earlier)?;
        let (Some(a), Some(b)) = (left.get(at), right.get(at)) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        made.push(made_binder(binder.name));
        let names_earlier = earlier.iter().any(|var| match var.kind() {
            ValueKind::Var(lvl, _) => crate::matching::mentions(&ty, *lvl),
            _ => false,
        });
        if !names_earlier {
            types.push(eq(id, ty, a.clone(), b.clone()));
            continue;
        }
        // A field whose type names earlier fields has a type on each side:
        // the left one is cast along the equality of the earlier fields to
        // the right one's type, and compared there (`lang.md` 1.5).
        let mine = binder_type(kernel, telescope, binder, left.get(..at).unwrap_or(&[]))?;
        let theirs = binder_type(kernel, telescope, binder, right.get(..at).unwrap_or(&[]))?;
        let cast = Value::new(ValueKind::cast(mine, theirs.clone(), a.clone(), Few::new()));
        types.push(eq(id, theirs, cast, b.clone()));
    }
    let first = placeholders(kernel, count, Origin::CHECKER)?;
    Ok(Some(Value::new(ValueKind::TupleTy(
        Telescope::of_made(Made {
            binders: made,
            first,
            types,
            some: false,
        }),
        None,
    ))))
}

/// Whether two closed numbers are one, where both sides are closed
/// numbers: their equality is then `Unit` or `Empty` at once, and is not
/// taken apart one `.Successor` at a time. `None` where a side is no closed
/// number.
fn numbers<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    left: &Value,
    right: &Value,
) -> Result<Option<bool>, Refusal> {
    let left = whnf(kernel, left)?;
    let right = whnf(kernel, right)?;
    Ok(match (left.kind(), right.kind()) {
        (ValueKind::Nat(one), ValueKind::Nat(other)) => Some(one == other),
        _ => None,
    })
}

/// The constructor `value` is written with, and its fields, a closed `Natural`
/// read as `.Zero` or `.Successor` of the number before it; `None` for a value
/// written with none.
fn written<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<(CtorId, Vec<Value>)>, Refusal> {
    let normal = whnf(kernel, value)?;
    let builtins = kernel.signature.builtins();
    Ok(match normal.kind() {
        ValueKind::Ctor(ctor, args, ..) => {
            let Some((params, fields)) = ctor_shape(kernel, *ctor) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            if args.len() != params + fields {
                return Ok(None);
            }
            Some((*ctor, args.get(params..).unwrap_or(&[]).to_vec()))
        }
        ValueKind::Nat(number) if *number == BigUint::ZERO => builtins
            .ctor(Known::PreludeNaturalZero)
            .map(|zero| (zero, Vec::new())),
        ValueKind::Nat(number) => builtins.ctor(Known::PreludeNaturalSuccessor).map(|succ| {
            let less = Value::new(ValueKind::Nat(number - 1u32));
            (succ, vec![less])
        }),
        _ => None,
    })
}

/// Two values of a `type`, `of`, each written with a constructor: equal field
/// by field where the constructors are one, and `Empty` where they differ.
/// Stuck where a side is written with none.
fn constructors<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    of: &Value,
    left: &Value,
    right: &Value,
) -> Result<Option<Value>, Refusal> {
    let ValueKind::TypeCon(type_con, args, ..) = of.kind() else {
        return Ok(None);
    };
    let (mut mine, mut theirs) = (written(kernel, left)?, written(kernel, right)?);
    // Two classes are equal where their values are `Equivalent`, the least
    // equivalence that holds the relation, with the fact that the carrier is
    // objective the quotient holds; a side written with no `.Class` is
    // stuck: a quotient has no eta (`lang.md` 1.5).
    if crate::quotient::is_quotient(kernel, *type_con) {
        let equivalent = kernel
            .signature
            .builtins()
            .type_con(Known::PreludeEquivalent);
        return Ok(match (mine, theirs, args.as_slice(), equivalent) {
            (Some((_, a)), Some((_, b)), [carrier, related, objective, ..], Some(equivalent)) => {
                match (a.last(), b.last()) {
                    (Some(u), Some(v)) => Some(Value::new(ValueKind::type_con(
                        equivalent,
                        few![
                            carrier.clone(),
                            related.clone(),
                            objective.clone(),
                            u.clone(),
                            v.clone()
                        ],
                    ))),
                    _ => None,
                }
            }
            _ => None,
        });
    }
    // A value of a type of one constructor is that constructor of its
    // projections, by eta, whatever indices it refines: an equality of the
    // indices is a proof of an `Equal`, of which there is one (`lang.md`
    // 1.5 and 2.10).
    if mine.is_none() || theirs.is_none() {
        let only = match kernel.signature.type_con(*type_con) {
            Some(owner) => match owner.ctors.as_slice() {
                [only] => Some(*only),
                _ => None,
            },
            None => None,
        };
        if let Some(only) = only
            && let Some((_, count)) = ctor_shape(kernel, only)
        {
            if mine.is_none() {
                mine = Some((only, components(kernel, left, count)?));
            }
            if theirs.is_none() {
                theirs = Some((only, components(kernel, right, count)?));
            }
        }
    }
    let (Some((one, a)), Some((other, b))) = (mine, theirs) else {
        return Ok(None);
    };
    if one != other {
        return Ok(empty(kernel));
    }
    let (Some(decl), Some(owner)) = (
        kernel.signature.ctor(one),
        kernel.signature.type_con(*type_con),
    ) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let params = kernel.store.telescope_len(owner.own_params) as usize;
    let Some(params) = args.get(..params) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let fields = Telescope::of_term(crate::value::Env::new().extend(params), decl.own_fields);
    fieldwise(kernel, id, &fields, &a, &b)
}

/// The head of a type as a former: two types of two formers differ.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Former {
    Declared(TypeConId),
    Function,
    Sort,
    Tuple,
    Array,
    Extern(lus_core::ids::GlobalId),
}

/// The former of `ty`, in weak head normal form: a `type`, a function type,
/// a sort, a tuple type, an array, or a declared former; `None` for a type
/// that waits.
fn former_of<S: Terms>(kernel: &Kernel<'_, S>, ty: &Value) -> Option<Former> {
    Some(match ty.kind() {
        ValueKind::TypeCon(id, _, ..) => Former::Declared(*id),
        ValueKind::Pi(..) => Former::Function,
        ValueKind::Sort(..) => Former::Sort,
        ValueKind::TupleTy(..) => Former::Tuple,
        ValueKind::Array(..) => Former::Array,
        ValueKind::Global(id, ..) => {
            let decl = kernel.signature.global(*id)?;
            if decl.kind != GlobalKind::Extern || decl.body().is_some() {
                return None;
            }
            Former::Extern(*id)
        }
        _ => return None,
    })
}

/// True when two types are made by two different formers, so no proof
/// makes them one.
fn formers<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    left: &Value,
    right: &Value,
) -> Result<bool, Refusal> {
    let left = whnf(kernel, left)?;
    let right = whnf(kernel, right)?;
    Ok(
        match (former_of(kernel, &left), former_of(kernel, &right)) {
            (Some(one), Some(other)) => one != other,
            _ => false,
        },
    )
}

/// Two literals of an integer type that differ are not equal; any other two
/// values of a type the table does not take apart leave `Equal` stuck.
fn literals<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    left: &Value,
    right: &Value,
) -> Result<Option<Value>, Refusal> {
    let left = whnf(kernel, left)?;
    let right = whnf(kernel, right)?;
    Ok(match (left.kind(), right.kind()) {
        (ValueKind::Integer(_, one), ValueKind::Integer(_, other)) if one != other => empty(kernel),
        _ => None,
    })
}

/// The type of the field `field` of a proof of `ty`, where `ty` is an
/// equality of two applications of one `type` at `Type`, which does not
/// compute (`lang.md` 1.5): the equality of the types of the fields of its
/// constructor of that number, the tuple type of them at the parameters of
/// the left side against the same at the right side. The fields only, and
/// nothing more: the types of the fields of two equal applications are
/// equal. `None` for any other type.
///
/// # Cost
///
/// Three `whnf`s, of the sort and the two sides, and lookups in the
/// signature: the tuple types are made over the store's telescope of the
/// fields, and nothing is evaluated.
///
/// # Called by
///
/// `crate::typing::proj_field_type`.
pub(crate) fn former_field<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    field: u32,
) -> Result<Option<Value>, Refusal> {
    let ValueKind::TypeCon(id, args, ..) = ty.kind() else {
        return Ok(None);
    };
    let [of, left, right] = args.as_slice() else {
        return Ok(None);
    };
    if !is_eq(kernel, *id) || !matches!(whnf(kernel, of)?.kind(), ValueKind::Sort(..)) {
        return Ok(None);
    }
    let (left, right) = (whnf(kernel, left)?, whnf(kernel, right)?);
    let (ValueKind::TypeCon(one, mine, ..), ValueKind::TypeCon(other, theirs, ..)) =
        (left.kind(), right.kind())
    else {
        return Ok(None);
    };
    let Some(decl) = kernel.signature.type_con(*one) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let Some(&ctor) = decl.ctors.get(field as usize) else {
        return Ok(None);
    };
    if one != other {
        return Ok(None);
    }
    let params = kernel.store.telescope_len(decl.own_params) as usize;
    let (Some(mine), Some(theirs), Some(fields)) = (
        mine.get(..params),
        theirs.get(..params),
        kernel.signature.ctor(ctor).map(|ctor| ctor.own_fields),
    ) else {
        return Ok(None);
    };
    let tuple = |at: &[Value]| {
        Value::new(ValueKind::TupleTy(
            Telescope::of_term(crate::value::Env::new().extend(at), fields),
            None,
        ))
    };
    Ok(Some(eq(*id, of.clone(), tuple(mine), tuple(theirs))))
}

/// `ty` in weak head normal form, and what it stands for when it is an `Equal`
/// the table computes: what typing reads where a proof is called or
/// projected (`lang.md` 1.5).
///
/// # Cost
///
/// One `whnf`, and one [`unfolded`] and one `whnf` for each `Equal` the table
/// computes on the way.
///
/// # Called by
///
/// `crate::typing::app_type`, `crate::typing::proj_type`.
pub(crate) fn opened<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<Value, Refusal> {
    let mut normal = whnf(kernel, ty)?;
    while let Some(next) = unfolded(kernel, cx, &normal)? {
        normal = whnf(kernel, &next)?;
    }
    Ok(normal)
}
