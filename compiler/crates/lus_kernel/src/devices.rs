//! The registers of the hardware (`lang.md` 2.2, 4.2).
//!
//! A declared value whose type is a `Ref(T)` is an address the linker
//! gives. The right to use it is its `Device`, whole: a declared value no
//! name of a program reaches. It is in scope in `main` from its first
//! statement, as the value of one binding at the start of the body, and
//! `main` may leave it, as it may leave any `Device`. A mention of it
//! anywhere else would be a second `Device` of one register, and is
//! refused.

use lus_core::ids::{GlobalId, LetId, Lvl, Origin, TermId};
use lus_core::signature::GlobalKind;
use num_bigint::BigUint;

use crate::conv::conv;
use crate::eval::{eval, whnf};
use crate::statics::{only_bound, start_of_main};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// The bindings at the start of `main` in the global `id` that bind the
/// `Device` of a declared value: inside the body of each, a `Device` may be
/// left.
pub fn bindings_of_main(kernel: &mut Kernel, id: GlobalId) -> Result<Vec<LetId>, Refusal> {
    let signature = kernel.signature;
    Ok(start_of_main(kernel, id)?
        .into_iter()
        .filter(|(_, _, _, bound)| signature.value_of_device(*bound).is_some())
        .map(|(id, _, _, _)| id)
        .collect())
}

/// True when `ty` is the type of a `Device`, whatever its address and its
/// part: a register does not end, so `main` may leave it (`lang.md` 4.2).
pub fn is_device(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let Some(device) = kernel.signature.builtins().device else {
        return Ok(false);
    };
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(former, spine) = ty.kind() else {
        return Ok(false);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    Ok(*former == device && args.len() == 3)
}

/// The type `T` when the declared type of the global `id` is `Ref(T)`.
fn register(kernel: &mut Kernel, id: GlobalId) -> Result<Option<Value>, Refusal> {
    let signature = kernel.signature;
    let (Some(decl), Some(reference)) = (signature.global(id), signature.builtins().ref_type)
    else {
        return Ok(None);
    };
    let declared = eval(kernel, &Env::new(), decl.ty)?;
    let declared = whnf(kernel, &declared)?;
    let ValueKind::Global(former, spine) = declared.kind() else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    let [held] = args.as_slice() else {
        return Ok(None);
    };
    Ok((*former == reference).then(|| held.clone()))
}

/// Checks what the global `id` says of the registers (`lang.md` 2.2, 4.2).
/// The `Device` of a declared value is a declared value of type
/// `Device(value)`, whole, and that value is a name with no body, of type
/// `Ref(T)`, that is no cell of static memory. The type and the body of any
/// global mention such a `Device` only as the value of a binding at the
/// start of `main`, once.
pub fn check_device(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    let signature = kernel.signature;
    let Some(decl) = signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if let Some(value) = signature.value_of_device(id) {
        let refuse = |kernel: &Kernel| kernel.refuse_at(decl.ty, Why::Device);
        let (Some(device), Some(at)) = (signature.builtins().device, signature.global(value))
        else {
            return Err(refuse(kernel));
        };
        // One value has one `Device`, and neither is defined.
        let declared =
            |kind: GlobalKind, body: Option<TermId>| kind == GlobalKind::Extern && body.is_none();
        if signature.device_of(value) != Some(id)
            || value == id
            || !declared(decl.kind, decl.body)
            || !declared(at.kind, at.body)
            || signature.static_cell(value).is_some()
            || signature.static_of_access(value).is_some()
            || signature.value_of_device(value).is_some()
        {
            return Err(refuse(kernel));
        }
        // The value is an address, and the `Device` is whole and at it.
        let Some(held) = register(kernel, value)? else {
            return Err(refuse(kernel));
        };
        let whole = Value::new(ValueKind::Part(BigUint::from(1u32), BigUint::from(1u32)));
        let at = Value::new(ValueKind::Global(value, Vec::new()));
        let expected = Value::new(ValueKind::Global(
            device,
            vec![Elim::App(vec![held, at, whole])],
        ));
        let found = eval(kernel, &Env::new(), decl.ty)?;
        if !conv(kernel, Lvl(0), &found, &expected)? {
            return Err(refuse(kernel));
        }
    }
    let terms: Vec<TermId> = [Some(decl.ty), decl.body].into_iter().flatten().collect();
    let allowed: Vec<(TermId, TermId)> = start_of_main(kernel, id)?
        .into_iter()
        .map(|(_, term, value, _)| (term, value))
        .collect();
    let held = |id: GlobalId| signature.value_of_device(id).is_some();
    only_bound(kernel, terms, &allowed, (&held, None, Why::Device))
}
