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
/// (`lang.md` 2.15): a declared value of type `Pointer(T)` or the name of a
/// cell of static memory, `.pointer` of a constant, the address of a field
/// inside one of them, or the address of the element at a number inside one
/// of them, where the number is inside the array or one past its end. It is
/// a value form: a symbol and a constant offset that the
/// linker resolves, so nothing in it runs and nothing in it is used.
///
/// # Cost
///
/// Reads the term down its path once: a `Field` or an `at_cell` has one child that
/// matters, so it is linear in the length of the path. A name asks
/// [`points_to`], which evaluates the declared type of the global and puts it in
/// weak head normal form.
///
/// # Mirrors
///
/// [`lus_core::check::closed::is_static_address`], the address inside static
/// memory of `lang.md` 2.15.
///
/// # Called by
///
/// `crate::marks::Walk::count_term`, [`crate::typing::is_value_form`].
pub fn is_address_form<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    term: TermId,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    match store.term(term) {
        Some(Term::Global(id, ..)) => {
            let declared = kernel
                .signature
                .global(id)
                .is_some_and(|decl| decl.lacks_body() && decl.kind == GlobalKind::Extern);
            if !declared {
                return Ok(false);
            }
            Ok(points_to(kernel, id)?.is_some())
        }
        Some(Term::Form(form)) => match store.form(form) {
            Some(lus_core::term::Form::ConstantRef(_) | lus_core::term::Form::ValueRef(..)) => {
                Ok(true)
            }
            // The field of a constructor in a cell is at a constant offset
            // too, whatever the cell holds (`lang.md` 2.10).
            Some(
                lus_core::term::Form::Field(record, ..) | lus_core::term::Form::Arm(record, ..),
            ) => is_address_form(kernel, record),
            _ => Ok(false),
        },
        Some(Term::App(head, args)) => {
            let Some(Term::Global(called, ..)) = store.term(head) else {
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
/// [`is_address_form`] reads one written (`lang.md` 2.15): `.pointer` of a
/// constant or of a closed value, a declared value of type `Pointer(T)` or the
/// name of a cell of static memory, the address of a field inside one of
/// them, or that of the element at a number inside the array. It is a
/// value form a `constant` may give: a symbol and a constant offset.
///
/// # Cost
///
/// Peels the value one field or one element at a time, calling
/// [`crate::eval::whnf`] on each, so linear in the length of the address path;
/// the declared type of a name is read by [`points_to`].
///
/// # Mirrors
///
/// [`lus_core::check::closed::is_static_address_value`], the address inside static
/// memory of `lang.md` 2.15.
///
/// # Called by
///
/// `crate::strict::same_form`, `crate::strict::Machine::read_back`,
/// `crate::strict::cells::Machine::address_inside`.
pub fn is_address_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<bool, Refusal> {
    let mut at = value.clone();
    loop {
        let next = match at.kind() {
            ValueKind::ConstantAt(_) | ValueKind::ValueAt(..) => return Ok(true),
            ValueKind::FieldAt(record, _) | ValueKind::ArmAt(record, ..) => record.clone(),
            ValueKind::Global(id, spine, ..) if spine.is_empty() => {
                let declared = kernel
                    .signature
                    .global(*id)
                    .is_some_and(|decl| decl.lacks_body() && decl.kind == GlobalKind::Extern);
                return Ok(declared && points_to(kernel, *id)?.is_some());
            }
            // `at_cell(T, n, at, i)`, at a number inside the array.
            ValueKind::Global(id, spine, ..)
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

/// The type `T` when the declared type of the global `id` is `Pointer(T)`.
///
/// # Cost
///
/// One [`crate::eval::eval`] of the declared type of `id` and one
/// [`crate::eval::whnf`] of the result.
///
/// # Called by
///
/// `crate::forms::constant_type`, `crate::held::check_device`,
/// [`crate::statics::is_address_form`],
/// [`crate::statics::is_address_value`].
pub(crate) fn points_to<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
) -> Result<Option<Value>, Refusal> {
    let signature = kernel.signature;
    let (Some(decl), Some(reference)) = (
        signature.global(id),
        signature.builtins().global(Known::MemoryPointer),
    ) else {
        return Ok(None);
    };
    let declared = eval(kernel, &Env::new(), decl.ty)?;
    let declared = whnf(kernel, &declared)?;
    let ValueKind::Global(former, spine, ..) = declared.kind() else {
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
/// `Pointer(T)`; what it starts with is a value form of `T`; and its access is
/// a declared value of type `Access(cell, value)`, whole. Gives the terms
/// of the cell, which mention no token `main` holds.
///
/// # Cost
///
/// Types the held type of the cell and the value it starts with once each, with
/// [`crate::typing::is_type`] and [`crate::typing::check`], then reads the value
/// as a value form once with [`crate::typing::is_value_form`]. It evaluates the
/// type, the value and the declared types of the name and of the access, and
/// compares two pairs with [`crate::conv::conv`]. The cost is that of those
/// calls on the cell's own terms; nothing here repeats for each use of the
/// cell.
///
/// # Mirrors
///
/// `lus_elab::statics::define`, which makes the cell and its access for
/// `lang.md` 2.2, 2.15 and 4.2.
///
/// # Called by
///
/// `crate::held::check_kind`.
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
            builtins.global(Known::MemoryPointer),
            builtins.global(Known::MemoryAccess),
            builtins.ctor(Known::PreludeContentInitialized),
        ) else {
            return Err(refuse(kernel));
        };
        if decl.kind != GlobalKind::Extern || decl.has_body() {
            return Err(refuse(kernel));
        }
        // The name is the address of the cell, a `Pointer(T)`.
        let cx = Context::new();
        typing::is_type(kernel, &cx.erased(), cell.ty)?;
        let held = eval(kernel, &Env::new(), cell.ty)?;
        let declared = eval(kernel, &Env::new(), decl.ty)?;
        let address = Value::new(ValueKind::Global(
            reference,
            few![Elim::App(few![held.clone()])],
            None,
        ));
        if !conv(kernel, Lvl(0), &declared, &address)? {
            return Err(refuse(kernel));
        }
        // What it starts with is computed: a value form of `T`, or a
        // `constant` that carries one. Nothing is in scope, so no key is.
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
        if token.kind != GlobalKind::Extern || token.has_body() {
            return Err(refuse(kernel));
        }
        // A literal there is the list of the contents of its cells, every
        // one full (`lang.md` 2.10).
        let value = eval(kernel, &Env::new(), cell.value)?;
        let value = crate::cells::named(kernel, &cx, &value, &held)?;
        let content = Value::new(ValueKind::Ctor(init, few![held.clone(), value]));
        let whole = crate::forms::whole(kernel, Origin::CHECKER)?;
        let at = Value::new(ValueKind::Global(id, Few::new(), None));
        let expected = Value::new(ValueKind::Global(
            access,
            few![Elim::App(few![held, at, content, whole])],
            None,
        ));
        let found = eval(kernel, &Env::new(), token.ty)?;
        if !conv(kernel, Lvl(0), &found, &expected)? {
            return Err(kernel.refuse_at(token.ty, Why::Static));
        }
        return Ok(vec![cell.ty, cell.value]);
    }
    Ok(Vec::new())
}
