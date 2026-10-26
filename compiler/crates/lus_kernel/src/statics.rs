//! Cells of static memory (`lang.md` 2.2, 2.15, 4.2).
//!
//! A cell of static memory is a name with no body: an address that only
//! its type speaks of. What it starts with is a value form of the type it
//! holds, and its access is whole and says that content. The access is a
//! token `main` holds (`held`).

use lus_core::ids::Origin;
use lus_core::ids::{GlobalId, Lvl, TermId};
use lus_core::library::Known;
use lus_core::signature::GlobalKind;
use lus_core::store::Terms;
use lus_core::term::Term;

use crate::conv::conv;
use crate::eval::{eval, whnf};
use crate::typing::{self, Context, Forms};
use crate::value::Few;
use crate::value::few;
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// True when `term` is written as an address inside static memory
/// (`lang.md` 2.15): a declared value of type `Ref(T)` or the name of a
/// cell of static memory, `.ref` of a constant, the address of a field
/// inside one of them, or the address of the element at a number inside one
/// of them, where the number is inside the array or one past its end. It is
/// a value form: a symbol and a constant offset that the
/// linker resolves, so nothing in it runs and nothing in it is used.
pub fn is_address_form<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    term: TermId,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    match store.term(term) {
        Some(Term::Global(id)) => {
            let declared = kernel
                .signature
                .global(id)
                .is_some_and(|decl| decl.body.is_none() && decl.kind == GlobalKind::Extern);
            if !declared {
                return Ok(false);
            }
            Ok(points_to(kernel, id)?.is_some())
        }
        Some(Term::Form(form)) => match store.form(form) {
            Some(lus_core::term::Form::ConstantRef(_) | lus_core::term::Form::ValueRef(..)) => {
                Ok(true)
            }
            Some(lus_core::term::Form::Field(record, ..)) => is_address_form(kernel, record),
            _ => Ok(false),
        },
        Some(Term::App(head, args)) => {
            let Some(Term::Global(called)) = store.term(head) else {
                return Ok(false);
            };
            if Some(called) != kernel.signature.builtins().global(Known::MemoryAtCell) {
                return Ok(false);
            }
            // `at_cell(T, n, at, i)`: the length is the second, the array
            // the third and the index the fourth. The index is a number
            // inside the array, as `index` owes (`lang.md` 2.10): at the
            // length or past it, no element is named.
            let [_, length, array, index] = store.terms(args) else {
                return Ok(false);
            };
            let number = |term: TermId| match store.term(term) {
                Some(Term::Nat(id)) => store.nat(id),
                _ => None,
            };
            let (Some(length), Some(index)) = (number(*length), number(*index)) else {
                return Ok(false);
            };
            if index >= length {
                return Ok(false);
            }
            is_address_form(kernel, *array)
        }
        _ => Ok(false),
    }
}

/// True when `value` is an address inside static memory, as
/// [`is_address_form`] reads one written (`lang.md` 2.15): `.ref` of a
/// constant or of a closed value, a declared value of type `Ref(T)` or the
/// name of a cell of static memory, the address of a field inside one of
/// them, or that of the element at a number inside the array. It is a
/// value form a `const` may give: a symbol and a constant offset.
pub fn is_address_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<bool, Refusal> {
    let mut at = value.clone();
    loop {
        let next = match at.kind() {
            ValueKind::ConstantAt(_) | ValueKind::ValueAt(..) => return Ok(true),
            ValueKind::FieldAt(record, _) => record.clone(),
            ValueKind::Global(id, spine) if spine.is_empty() => {
                let declared = kernel
                    .signature
                    .global(*id)
                    .is_some_and(|decl| decl.body.is_none() && decl.kind == GlobalKind::Extern);
                return Ok(declared && points_to(kernel, *id)?.is_some());
            }
            // `at_cell(T, n, at, i)`, at a number inside the array.
            ValueKind::Global(id, spine)
                if Some(*id) == kernel.signature.builtins().global(Known::MemoryAtCell) =>
            {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(false);
                };
                let [_, length, array, index] = args.as_slice() else {
                    return Ok(false);
                };
                let (length, index) = (whnf(kernel, length)?, whnf(kernel, index)?);
                let (ValueKind::Nat(length), ValueKind::Nat(index)) = (length.kind(), index.kind())
                else {
                    return Ok(false);
                };
                if index >= length {
                    return Ok(false);
                }
                array.clone()
            }
            _ => return Ok(false),
        };
        at = whnf(kernel, &next)?;
    }
}

/// The type `T` when the declared type of the global `id` is `Ref(T)`.
pub(crate) fn points_to<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
) -> Result<Option<Value>, Refusal> {
    let signature = kernel.signature;
    let (Some(decl), Some(reference)) = (
        signature.global(id),
        signature.builtins().global(Known::MemoryRef),
    ) else {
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

/// Checks the global `id` when it is a cell of static memory or the access
/// to one (`lang.md` 2.2, 2.15, 4.2). A cell is a declared value of type
/// `Ref(T)`; what it starts with is a value form of `T`; and its access is
/// a declared value of type `Access(cell, value)`, whole. Gives the terms
/// of the cell, which mention no token `main` holds.
pub(crate) fn check_cell<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
) -> Result<Vec<TermId>, Refusal> {
    let signature = kernel.signature;
    let Some(decl) = signature.global(id).copied() else {
        return Ok(Vec::new());
    };
    if let Some(cell) = signature.static_of_access(id)
        && signature.static_cell(cell).map(|made| made.access) != Some(id)
    {
        return Err(kernel.refuse_at(decl.ty, Why::Static));
    }
    if let Some(cell) = signature.static_cell(id).copied() {
        let refuse = |kernel: &Kernel<'_, S>| kernel.refuse_at(decl.ty, Why::Static);
        let builtins = signature.builtins();
        let (Some(reference), Some(access), Some(init)) = (
            builtins.global(Known::MemoryRef),
            builtins.global(Known::MemoryAccess),
            builtins.ctor(Known::PreludeContentCtorInit),
        ) else {
            return Err(refuse(kernel));
        };
        if decl.kind != GlobalKind::Extern || decl.body.is_some() {
            return Err(refuse(kernel));
        }
        // The name is the address of the cell, a `Ref(T)`.
        let cx = Context::new();
        typing::is_type(kernel, &cx.erased(), cell.ty)?;
        let held = eval(kernel, &Env::new(), cell.ty)?;
        let declared = eval(kernel, &Env::new(), decl.ty)?;
        let address = Value::new(ValueKind::Global(
            reference,
            few![Elim::App(few![held.clone()])],
        ));
        if !conv(kernel, Lvl(0), &declared, &address)? {
            return Err(refuse(kernel));
        }
        // What it starts with is computed: a value form of `T`, or a
        // `const` that carries one. Nothing is in scope, so no key is.
        typing::check(kernel, &cx, cell.value, &held)?;
        if !typing::is_value_form(kernel, &cx, cell.value, Forms::Key)? {
            return Err(kernel.refuse_at(cell.value, Why::Static));
        }
        // The access is whole, with the content the cell starts with.
        if signature.static_of_access(cell.access) != Some(id) {
            return Err(refuse(kernel));
        }
        let Some(token) = signature.global(cell.access).copied() else {
            return Err(refuse(kernel));
        };
        if token.kind != GlobalKind::Extern || token.body.is_some() {
            return Err(refuse(kernel));
        }
        // A literal there is the list of the contents of its cells, every
        // one full (`lang.md` 2.10).
        let value = eval(kernel, &Env::new(), cell.value)?;
        let value = crate::cells::named(kernel, &cx, &value, &held)?;
        let content = Value::new(ValueKind::Ctor(init, few![held.clone(), value]));
        let whole = crate::forms::whole(kernel, Origin::CHECKER)?;
        let at = Value::new(ValueKind::Global(id, Few::new()));
        let expected = Value::new(ValueKind::Global(
            access,
            few![Elim::App(few![held, at, content, whole])],
        ));
        let found = eval(kernel, &Env::new(), token.ty)?;
        if !conv(kernel, Lvl(0), &found, &expected)? {
            return Err(kernel.refuse_at(token.ty, Why::Static));
        }
        return Ok(vec![cell.ty, cell.value]);
    }
    Ok(Vec::new())
}
