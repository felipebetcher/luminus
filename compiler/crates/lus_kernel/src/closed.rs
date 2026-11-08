//! A closed proposition decided by computing it (`lang.md` 3.1): the claim
//! of a test or a comparison of `floats.lus` at literals is such a
//! proposition, and it computes to types of one value, to `Empty`, and to
//! tuples and functions of those. The kernel reads the claim from the
//! definitions of `std/`, so what it admits follows the library and no copy
//! of it.

use lus_term::ids::Origin;
use lus_term::library::Known;

use crate::eval::{binder_type, binders, fresh, open, whnf};
use crate::value::{Value, ValueKind};
use crate::{Kernel, Refusal, Terms};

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
/// One weak head normal form of `ty` and of each part it reads: the fields
/// of a tuple, the binders and the result of a function. Each part is read
/// once.
///
/// # Mirrors
///
/// `lus_core::closed::decide`, which decides the same in the checker.
///
/// # Called by
///
/// [`crate::floats::float`], `crate::eval::hole_type`.
pub fn decide<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<Option<bool>, Refusal> {
    let normal = whnf(kernel, ty)?;
    match normal.kind() {
        ValueKind::TypeCon(id, args, ..) => {
            let id = *id;
            let builtins = kernel.signature.builtins();
            if builtins.type_con(Known::PreludeEmpty) == Some(id) && args.is_empty() {
                return Ok(Some(false));
            }
            if builtins.type_con(Known::PreludeEqual) == Some(id)
                && let [_, left, right] = args.as_slice()
            {
                let left = whnf(kernel, left)?;
                let right = whnf(kernel, right)?;
                return Ok(match (left.kind(), right.kind()) {
                    (ValueKind::Nat(a), ValueKind::Nat(b)) => Some(a == b),
                    (ValueKind::Ctor(a, _, ..), ValueKind::Ctor(b, _, ..)) if a != b => Some(false),
                    (ValueKind::Ctor(_, first, ..), ValueKind::Ctor(_, second, ..))
                        if first.is_empty() && second.is_empty() =>
                    {
                        Some(true)
                    }
                    _ => None,
                });
            }
            Ok(one_value(kernel, id).then_some(true))
        }
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let depth = kernel
                .cache
                .placeholders(u32::try_from(list.len()).unwrap_or(u32::MAX));
            let earlier = fresh(depth, list.len());
            let mut all = Some(true);
            for (at, binder) in list.iter().enumerate() {
                let field = binder_type(kernel, telescope, binder, &earlier[..at])?;
                match decide(kernel, &field)? {
                    Some(false) => return Ok(Some(false)),
                    Some(true) => {}
                    None => all = None,
                }
            }
            Ok(all)
        }
        ValueKind::Pi(telescope, closure, _) => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let depth = kernel
                .cache
                .placeholders(u32::try_from(list.len()).unwrap_or(u32::MAX));
            let values = fresh(depth, list.len());
            let mut premises = Some(true);
            for (at, binder) in list.iter().enumerate() {
                let premise = binder_type(kernel, telescope, binder, &values[..at])?;
                match decide(kernel, &premise)? {
                    Some(false) => return Ok(Some(true)),
                    Some(true) => {}
                    None => premises = None,
                }
            }
            let result = open(kernel, closure, &values, Origin::CHECKER)?;
            Ok(match (premises, decide(kernel, &result)?) {
                (_, Some(true)) => Some(true),
                (Some(true), Some(false)) => Some(false),
                _ => None,
            })
        }
        _ => Ok(None),
    }
}

/// True when the former `id` has one constructor with no field and no
/// index: its one value proves it.
fn one_value<S: Terms>(kernel: &Kernel<'_, S>, id: lus_term::ids::TypeConId) -> bool {
    let (signature, store) = (kernel.signature, kernel.store);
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
