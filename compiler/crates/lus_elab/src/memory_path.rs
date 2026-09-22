//! Paths on a pointer and on a permission (`lang.md` 2.10).
//!
//! A record in memory is its fields in memory. With `ptr: Ptr(T)`, `ptr.field`
//! is the address of that field; with a permission over the cell at `ptr`,
//! `perm.field` is the permission over that one field. The rules themselves
//! are in the core, which is what the checker trusts; here they are asked for
//! by name, and what they refuse becomes a diagnostic.
//!
//! A permission whose fields were rebound is a record that was opened
//! (`opened.rs`), and reading it whole joins the permissions over its fields
//! again.

use lus_core::check::memory::{self, Cell, DoesNotFit, Memory, NoPath, Whole};
use lus_core::eval::project;
use lus_core::ids::{Name, Origin, TermId};
use lus_core::term::{JoinData, Term};
use lus_core::value::{Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::Ident;

use crate::ctx::{Ctx, Opened, OpenedField};
use crate::error::{Elab, ElabError};
use crate::opened;
use crate::path::Field;

/// The two memory types, when the type of a base is one of them.
pub(crate) fn memory_of(ctx: &Ctx, forced: &Value) -> Option<Memory> {
    memory::memory_of(ctx.cx(), forced)
}

/// The cell a permission is over, when the type of a base is a permission.
pub(crate) fn permission_of(ctx: &Ctx, forced: &Value) -> Option<Cell> {
    match memory_of(ctx, forced)? {
        Memory::Permission(cell) => Some(*cell),
        Memory::Pointer(_) => None,
    }
}

/// How many fields the record behind a memory type has, which is how many
/// places an opened permission keeps.
pub(crate) fn width_of(ctx: &mut Ctx, forced: &Value) -> Elab<Option<usize>> {
    let Some(memory) = memory_of(ctx, forced) else {
        return Ok(None);
    };
    let fields = fields_of(ctx, &record_of(&memory))?;
    Ok(Some(fields.len()))
}

/// `base.field` where the type of `base` is `Ptr(T)` or a permission over a
/// cell of `T`. `None` when it is neither, and then `path.rs` reads the field
/// as it reads any other.
pub(crate) fn field_by_name(ctx: &mut Ctx, forced: &Value, field: Ident) -> Elab<Option<Field>> {
    let Some(memory) = memory_of(ctx, forced) else {
        if is_an_array_permission(ctx, forced) {
            return Err(no_path_on_an_array(ctx, field));
        }
        return Ok(None);
    };
    let record = record_of(&memory);
    let fields = fields_of(ctx, &record)?;
    let wanted = ctx.name(field.sym);
    let Some(found) = fields.iter().find(|one| one.name == wanted).cloned() else {
        let names: Vec<String> = fields
            .iter()
            .filter(|one| one.path().is_some())
            .map(|one| ctx.text_of(one.name))
            .collect();
        return Err(crate::path::no_such_field(ctx, field, forced, &names));
    };
    if let Some(why) = found.why() {
        return Err(no_path(ctx, field, &fields, why));
    }
    // A path on a permission needs the value the cell holds to be taken apart
    // (`lang.md` 2.10).
    if let Memory::Permission(cell) = &memory
        && !memory::state_is_taken_apart(ctx.cx(), &cell.state, 0)?
    {
        return Err(not_taken_apart(ctx, field, cell, &fields));
    }
    let (_, ty) = memory::field_at(ctx.cx(), &memory, found.number, 0)?;
    Ok(Some(Field {
        number: found.number,
        name: found.name,
        ty,
    }))
}

/// Whether a type is a permission over an array of cells, which is the one
/// permission that has no fields in memory (`lang.md` 2.10).
fn is_an_array_permission(ctx: &Ctx, forced: &Value) -> bool {
    let Value::Rigid(Head::Global(id), _) = forced else {
        return false;
    };
    ctx.cx().signature().builtins().array_perm == Some(*id)
}

/// Whether a rebind names a field of an address. It never does: an address is
/// read, and the cell behind it is written through a permission
/// (`lang.md` 2.10).
pub(crate) fn is_an_address(ctx: &Ctx, forced: &Value) -> bool {
    matches!(memory_of(ctx, forced), Some(Memory::Pointer(_)))
}

/// LUS2011: a rebind of a field of an address (`lang.md` 2.10).
pub(crate) fn address_is_not_rebound(ctx: &mut Ctx, field: Ident) -> ElabError {
    let text = ctx.text(field.sym).to_string();
    let loc = ctx.loc_of_span(field.span);
    let reason = "what the cell holds is written through a permission over it";
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            loc,
            format!("a rebind never writes through an address, and `{text}` is one: {reason}"),
        )
        .with_data("name", Data::str(text))
        .with_data("reason", Data::str(reason)),
    )
}

/// A permission whose fields were rebound, read whole: the permissions over
/// the fields joined again (`lang.md` 2.10).
pub(crate) fn join_whole(
    ctx: &mut Ctx,
    origin: Origin,
    base: (TermId, &Value),
    opened: &Opened,
    cell: &Cell,
) -> Elab<(TermId, Value)> {
    let fields = fields_of(ctx, &cell.record)?;
    let mut terms: Vec<TermId> = Vec::new();
    let mut numbers: Vec<u32> = Vec::new();
    let mut types: Vec<(u32, Value)> = Vec::new();
    for field in fields.iter().filter(|field| field.cell) {
        let at = field.number as usize;
        let (term, ty) = match opened.fields.get(at) {
            Some(OpenedField::Rebound(level)) => opened::rebound_value(ctx, origin, *level, None)?,
            Some(OpenedField::Nested(inner)) => {
                let inner = inner.clone();
                let (term, value, ty) = one_field(ctx, origin, base, cell, field)?;
                opened::whole(ctx, origin, term, &inner, (&value, &ty, None))?
            }
            _ => {
                let (term, _, ty) = one_field(ctx, origin, base, cell, field)?;
                (term, ty)
            }
        };
        terms.push(term);
        numbers.push(field.number);
        types.push((field.number, ty));
    }
    let opened_cell = memory::Opened {
        record: cell.record.clone(),
        ptr: cell.ptr.clone(),
        state: cell.state.clone(),
    };
    let depth = ctx.depth();
    let (cx, levels) = ctx.core_mut();
    let made = memory::whole_of(cx, levels, depth, &opened_cell, &types, 0)?;
    let ty = match made {
        Whole::Type(ty) => ty,
        Whole::Mixed(states) => return Err(mixed_states(ctx, origin, &states)),
        Whole::DoesNotFit(which) => return Err(does_not_fit(ctx, origin, &which)),
    };
    let record = ctx.quote(&cell.record)?;
    let state = ctx.quote(&cell.state)?;
    let ptr = ctx.quote(&cell.ptr)?;
    let perms = ctx.cx_mut().store_mut().add_terms(&terms);
    let cells = ctx.cx_mut().store_mut().add_numbers(&numbers);
    let id = ctx.cx_mut().store_mut().add_join(JoinData {
        record,
        ptr,
        state,
        perms,
        cells,
    });
    Ok((ctx.add(Term::Join(id), origin), ty))
}

/// One field of a permission that no rebind moved: the projection, its value
/// and its type. A field with a cell and no path stands nowhere a path can
/// name, so the permission cannot be put together again (`lang.md` 2.10).
fn one_field(
    ctx: &mut Ctx,
    origin: Origin,
    base: (TermId, &Value),
    cell: &Cell,
    field: &memory::MemoryField,
) -> Elab<(TermId, Value, Value)> {
    let (base_term, base_value) = base;
    let Some(why) = field.why() else {
        let term = ctx.add(Term::Proj(base_term, field.number, field.name), origin);
        let value = project(ctx.cx(), base_value.clone(), field.number, field.name)?;
        let memory = Memory::Permission(Box::new(cell.clone()));
        let (_, ty) = memory::field_at(ctx.cx(), &memory, field.number, 0)?;
        return Ok((term, value, ty));
    };
    Err(cannot_be_joined(ctx, origin, field.name, why))
}

/// The record a memory type speaks of.
fn record_of(memory: &Memory) -> Value {
    match memory {
        Memory::Pointer(record) => record.clone(),
        Memory::Permission(cell) => cell.record.clone(),
    }
}

/// The fields of the record a memory type speaks of, with whether each one
/// occupies a cell (`lang.md` 2.10).
fn fields_of(ctx: &mut Ctx, record: &Value) -> Elab<Vec<memory::MemoryField>> {
    let depth = ctx.depth();
    let (cx, levels) = ctx.core_mut();
    Ok(memory::fields_of(cx, levels, depth, record, 0)?.unwrap_or_default())
}

// ---- what the rules refuse --------------------------------------------------

/// LUS2011: the field is there and has no place in memory of its own
/// (`lang.md` 2.10).
fn no_path(ctx: &mut Ctx, field: Ident, fields: &[memory::MemoryField], why: NoPath) -> ElabError {
    let text = ctx.text(field.sym).to_string();
    let loc = ctx.loc_of_span(field.span);
    let reason = match why {
        NoPath::Erased => "it is erased, so it occupies no cell".to_string(),
        NoPath::NoSize => "its type has no size, so it occupies no cell".to_string(),
        NoPath::Dependent(_, name) => format!(
            "its type mentions the earlier field `{}`, and an address does not say what that field holds",
            ctx.text_of(name)
        ),
    };
    let names: Vec<String> = fields
        .iter()
        .filter(|one| one.path().is_some())
        .map(|one| ctx.text_of(one.name))
        .collect();
    let mut diagnostic = Diagnostic::new(
        codes::NO_SUCH_FIELD,
        loc,
        format!("the field `{text}` has no path in memory: {reason}"),
    )
    .with_data("name", Data::str(text))
    .with_data("reason", Data::str(reason));
    if !names.is_empty() {
        diagnostic = diagnostic.with_data(
            "fields",
            Data::List(names.into_iter().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic)
}

/// LUS2011: a path on a permission over an array of cells (`lang.md` 2.10).
fn no_path_on_an_array(ctx: &mut Ctx, field: Ident) -> ElabError {
    let text = ctx.text(field.sym).to_string();
    let loc = ctx.loc_of_span(field.span);
    let reason = "an `ArrayPerm` has no fields, and its cells are reached with `at`";
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            loc,
            format!("the field `{text}` has no path in memory: {reason}"),
        )
        .with_data("name", Data::str(text))
        .with_data("reason", Data::str(reason)),
    )
}

/// LUS2007: a path on a permission whose stored value is not taken apart
/// (`lang.md` 2.10 and section 10).
fn not_taken_apart(
    ctx: &mut Ctx,
    field: Ident,
    cell: &Cell,
    fields: &[memory::MemoryField],
) -> ElabError {
    let loc = ctx.loc_of_span(field.span);
    let names = ctx.names();
    let state = ctx.show(&cell.state, &names);
    let binding = binding_to_write(ctx, cell, fields);
    ElabError::of(
        Diagnostic::new(
            codes::PATH_ON_STORED_PERMISSION,
            loc,
            format!("this permission holds `{state}`: take the value apart first"),
        )
        .with_data("state", Data::str(state))
        .with_data("binding", Data::str(binding)),
    )
}

/// The binding that takes the stored value apart, which is what the program
/// writes before it reaches a field (`lang.md` 2.10).
fn binding_to_write(ctx: &mut Ctx, cell: &Cell, fields: &[memory::MemoryField]) -> String {
    let names: Vec<String> = fields.iter().map(|one| ctx.text_of(one.name)).collect();
    let ctor = ctor_name(ctx, &cell.record).unwrap_or_else(|| "_".to_string());
    let shown = ctx.names();
    let stored = stored_of(ctx, cell);
    let value = match stored {
        Some(value) => ctx.show(&value, &shown),
        None => "_".to_string(),
    };
    format!("{ctor}({}) = {value};", names.join(", "))
}

/// The value a cell holds, when its state says it holds one. `init` is known
/// by name (`lang.md` 2.10), so no other constructor of one field is read as
/// a state.
fn stored_of(ctx: &mut Ctx, cell: &Cell) -> Option<Value> {
    let Value::Ctor(id, args) = ctx.force(&cell.state).ok()? else {
        return None;
    };
    if ctx.cx().signature().builtins().init != Some(id) {
        return None;
    }
    args.get(1).cloned()
}

/// The name of the one constructor of a record type, for the binding an error
/// asks the program to write.
fn ctor_name(ctx: &mut Ctx, record: &Value) -> Option<String> {
    let Value::TypeCon(id, _) = ctx.force(record).ok()? else {
        return None;
    };
    let ctor = crate::path::the_one_constructor(ctx, id)?;
    let name = ctx.cx().signature().ctor(ctor)?.name;
    Some(ctx.text_of(name))
}

/// LUS2001: a field of the record no longer fits what the other fields hold,
/// so the cell holds no record of that type (`lang.md` 2.10).
fn does_not_fit(ctx: &mut Ctx, origin: Origin, which: &DoesNotFit) -> ElabError {
    let loc = ctx.loc(origin);
    let names = ctx.names();
    let found = ctx.show(&which.found, &names);
    let wanted = ctx.show(&which.wanted, &names);
    let text = ctx.text_of(which.name);
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!(
                "the field `{text}` of the record in the cell no longer fits: \
                 it is `{found}` and the record asks for `{wanted}`"
            ),
        )
        .with_data("expected", Data::str(wanted))
        .with_data("found", Data::str(found))
        .with_data("path", Data::str(text)),
    )
}

/// LUS2001: the fields of a permission are neither all initialised nor all
/// empty, so there is no permission over the whole record (`lang.md` 2.10).
fn mixed_states(ctx: &mut Ctx, origin: Origin, states: &[(Name, Value)]) -> ElabError {
    let loc = ctx.loc(origin);
    let names = ctx.names();
    let shown: Vec<String> = states
        .iter()
        .map(|(name, state)| {
            let text = ctx.text_of(*name);
            let state = ctx.show(state, &names);
            format!("{text} is {state}")
        })
        .collect();
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            "this permission is neither initialised nor empty as a whole".to_string(),
        )
        .with_data(
            "fields",
            Data::List(shown.into_iter().map(Data::Str).collect()),
        ),
    )
}

/// LUS2011: a field that occupies a cell and has no path, so nothing names
/// the permission over it (`lang.md` 2.10).
fn cannot_be_joined(ctx: &mut Ctx, origin: Origin, name: Name, why: NoPath) -> ElabError {
    let text = ctx.text_of(name);
    let loc = ctx.loc(origin);
    let reason = match why {
        NoPath::Erased => "it is erased".to_string(),
        NoPath::NoSize => "its type has no size".to_string(),
        NoPath::Dependent(_, earlier) => {
            format!(
                "its type mentions the earlier field `{}`",
                ctx.text_of(earlier)
            )
        }
    };
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            loc,
            format!(
                "the field `{text}` occupies a cell and has no path, so this permission cannot be put together again: {reason}"
            ),
        )
        .with_data("name", Data::str(text))
        .with_data("reason", Data::str(reason)),
    )
}
