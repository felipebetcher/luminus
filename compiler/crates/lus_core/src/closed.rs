//! A closed proposition decided by computing it (`lang.md` 3.1): the claim
//! of a test or a comparison of `floats.lus` at literals is such a
//! proposition, and it computes to types of one value, to `Empty`, and to
//! tuples and functions of those. The answer is read from the definitions
//! of `std/`, so a change of the library changes it.

use crate::eval::{Cx, close_body, force_at, open_telescope};
use crate::value::Value;
use lus_term::error::CoreError;
use lus_term::ids::{Lvl, TypeConId};
use lus_term::library::Known;

/// Whether the closed proposition `ty` holds (`Some(true)`), is refuted
/// (`Some(false)`), or is neither by computing (`None`). A type of one
/// constructor with no field and no index holds, as `Unit` does; `Empty`
/// is refuted. A tuple type holds when each field holds and is refuted when
/// one is. A function type holds when one of its binders is refuted, and is
/// refuted when each binder holds and its result is refuted: `Not(P)` holds
/// where `P` is refuted. An equation of two sides that compute to two
/// literals holds where they are one literal and is refuted otherwise, and
/// one of two constructors is refuted where they differ and holds where
/// they are one constructor with no field.
///
/// # Cost
///
/// One [`force_at`] of `ty` and of each part it reads: the fields of a
/// tuple, the binders and the result of a function. Each part is read once.
///
/// # Mirrors
///
/// `lus_kernel::closed::decide` checks this again where the kernel admits
/// the proof of a float test at literals (`lang.md` 2.11).
///
/// # Called by
///
/// `crate::eval::float_call`.
pub fn decide<'r>(cx: &Cx<'r>, ty: Value<'r>, depth: u32) -> Result<Option<bool>, CoreError> {
    match force_at(cx, ty, depth)? {
        Value::TypeCon(id, args, ..) => {
            let builtins = cx.signature().builtins();
            if builtins.type_con(Known::PreludeEmpty) == Some(id) && args.is_empty() {
                return Ok(Some(false));
            }
            if builtins.type_con(Known::PreludeEqual) == Some(id)
                && let [_, left, right] = &args[..]
            {
                let left = force_at(cx, *left, depth)?;
                let right = force_at(cx, *right, depth)?;
                return Ok(match (&left, &right) {
                    (Value::Nat(a), Value::Nat(b)) => Some(**a == **b),
                    (Value::Ctor(a, _, ..), Value::Ctor(b, _, ..)) if a != b => Some(false),
                    (Value::Ctor(_, first, ..), Value::Ctor(_, second, ..))
                        if first.is_empty() && second.is_empty() =>
                    {
                        Some(true)
                    }
                    _ => None,
                });
            }
            Ok(one_value(cx, id).then_some(true))
        }
        Value::TupleTy(closure, _) => {
            let fields = open_telescope(cx, &closure, &fresh(cx, &closure), depth)?;
            let mut all = Some(true);
            for field in fields {
                match decide(cx, field.ty, depth)? {
                    Some(false) => return Ok(Some(false)),
                    Some(true) => {}
                    None => all = None,
                }
            }
            Ok(all)
        }
        Value::Pi(closure, _) => {
            let values = fresh(cx, &closure);
            let binders = open_telescope(cx, &closure, &values, depth)?;
            let mut premises = Some(true);
            for binder in binders {
                match decide(cx, binder.ty, depth)? {
                    Some(false) => return Ok(Some(true)),
                    Some(true) => {}
                    None => premises = None,
                }
            }
            let result = close_body(cx, &closure, &values, depth)?;
            Ok(match (premises, decide(cx, result, depth)?) {
                (_, Some(true)) => Some(true),
                (Some(true), Some(false)) => Some(false),
                _ => None,
            })
        }
        _ => Ok(None),
    }
}

/// A variable for each binder of the telescope of `closure`. The
/// proposition is closed, so no variable of a scope is read beside them.
fn fresh<'r>(cx: &Cx<'r>, closure: &crate::value::Closure<'r>) -> Vec<Value<'r>> {
    let count = cx.store().telescope_len(closure.telescope);
    (0..count).map(|at| Value::var(Lvl(at))).collect()
}

/// True when the former `id` has one constructor with no field and no
/// index: its one value proves it.
fn one_value(cx: &Cx<'_>, id: TypeConId) -> bool {
    let (signature, store) = (cx.signature(), cx.store());
    let Some(decl) = signature.type_con(id) else {
        return false;
    };
    let [only] = decl.ctors.as_slice() else {
        return false;
    };
    store.telescope_len(decl.own_indices) == 0
        && signature
            .ctor(*only)
            .is_some_and(|ctor| store.telescope_len(ctor.own_fields) == 0)
}
