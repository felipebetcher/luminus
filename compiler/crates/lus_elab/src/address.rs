//! One path of an address (`lang.md` 4.6): an address is a root and its
//! steps, a field of a record, a cell or a range of an array, and the bytes
//! of a cell.
//!
//! A step is read as it is written: a field is a field form, a cell is
//! `at_cell`, folded or unfolded, a range is `at_offset`, and the bytes of a
//! cell are `bytes_of`. The address that `index` and `slice` give is bound
//! to a local, and an equation in scope says which cell or range it is
//! (`lang.md` 2.10): a local, or a path of one, is read through that
//! equation too. Any other address that is not written as a step is a root.

use lus_core::error::CoreError;
use lus_core::ids::GlobalId;
use lus_core::library::Known;
use lus_core::value::{FormValue, Head, Value};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// One step of an address: what it is a step of, and how.
#[derive(Clone)]
pub(crate) enum Step {
    /// The field of that number of the record at `base`.
    Field { base: Value, field: u32 },
    /// `at_offset(base, from, count = count)`, a range of the array at
    /// `base`.
    Range {
        base: Value,
        from: Value,
        count: Value,
    },
    /// `at_cell(base, index)`, one cell of the array at `base`.
    Cell { base: Value, index: Value },
    /// `bytes_of(base)`, the bytes of the cell at `base`.
    Bytes { base: Value },
}

impl Step {
    /// The address one step above: the record, the array or the cell.
    pub(crate) fn base(&self) -> &Value {
        match self {
            Step::Field { base, .. }
            | Step::Range { base, .. }
            | Step::Cell { base, .. }
            | Step::Bytes { base } => base,
        }
    }
}

/// An address forced as far as it is written: a glued call stays the call,
/// so a cell, `at_cell`, is still read by its name (`lang.md` 2.10).
pub(crate) fn written(ctx: &Ctx, at: &Value) -> Elab<Value> {
    Ok(lus_core::eval::force_written(ctx.cx(), at.clone(), 0)?)
}

/// The arguments of a call of a declared name, when a value is one, read as
/// the call is written: `at_cell` and `bytes_of` are definitions, and are
/// read by their names before they unfold.
pub(crate) fn call_of(ctx: &Ctx, value: &Value) -> Elab<Option<(GlobalId, Vec<Value>)>> {
    let called = lus_core::eval::written_call(ctx.cx(), value, 0)?;
    Ok(called.map(|(id, args)| (id, args.to_vec())))
}

/// The step an address is, read as it is written.
pub(crate) fn written_step(ctx: &mut Ctx, at: &Value) -> Elab<Option<Step>> {
    let at = written(ctx, at)?;
    if let Value::Rigid(Head::Form(form), spine) = &at
        && spine.is_empty()
        && let FormValue::Field(base, field, _) = &**form
    {
        return Ok(Some(Step::Field {
            base: base.clone(),
            field: *field,
        }));
    }
    let builtins = *ctx.cx().signature().builtins();
    let Some((id, args)) = call_of(ctx, &at)? else {
        return Ok(None);
    };
    Ok(match args.as_slice() {
        [_, _, base, from, count] if Some(id) == builtins.global(Known::MemoryAtOffset) => {
            Some(Step::Range {
                base: base.clone(),
                from: from.clone(),
                count: count.clone(),
            })
        }
        [_, _, base, index] if Some(id) == builtins.global(Known::MemoryAtCell) => {
            Some(Step::Cell {
                base: base.clone(),
                index: index.clone(),
            })
        }
        [_, base] if Some(id) == builtins.global(Known::BytesBytesOf) => {
            Some(Step::Bytes { base: base.clone() })
        }
        // `at_cell` unfolded: a range of one cell at the type of its element
        // (`lang.md` 2.10).
        [_, to, range, _] if Some(id) == builtins.global(Known::MemoryRetype) => {
            match call_of(ctx, range)? {
                Some((inner, parts)) if Some(inner) == builtins.global(Known::MemoryAtOffset) => {
                    match parts.as_slice() {
                        [elem, _, base, from, count]
                            if matches!(ctx.force(count)?, Value::Nat(one) if one == 1u32.into())
                                && crate::call::converts_as_is(ctx, to, elem)? =>
                        {
                            Some(Step::Cell {
                                base: base.clone(),
                                index: from.clone(),
                            })
                        }
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        _ => None,
    })
}

/// Whether an address is a local or a path of one.
pub(crate) fn of_a_local(ctx: &Ctx, at: &Value) -> Elab<bool> {
    Ok(matches!(ctx.force(at)?, Value::Rigid(Head::Var(_), _)))
}

/// The step an address is: as it is written, or for a local as an equation
/// in scope says it is. The equation gives the address as it is written
/// too.
pub(crate) fn step(ctx: &mut Ctx, at: &Value) -> Elab<Option<Step>> {
    Ok(equated(ctx, at)?.map(|(_, step)| step))
}

/// The address as it is written as a step, and that step: itself, or for a
/// local what an equation in scope says it is. `None` for a root.
pub(crate) fn equated(ctx: &mut Ctx, at: &Value) -> Elab<Option<(Value, Step)>> {
    if let Some(step) = written_step(ctx, at)? {
        return Ok(Some((at.clone(), step)));
    }
    if !of_a_local(ctx, at)? {
        return Ok(None);
    }
    let Some(eq) = ctx.cx().signature().builtins().type_con(Known::PreludeEq) else {
        return Ok(None);
    };
    let types: Vec<Value> = ctx
        .locals()
        .iter()
        .filter(|local| local.kind.binds())
        .map(|local| local.ty.clone())
        .collect();
    for ty in types {
        let Value::TypeCon(id, args) = ctx.force(&ty)? else {
            continue;
        };
        let [_, left, right] = args.as_ref() else {
            continue;
        };
        if id != eq {
            continue;
        }
        for (one, other) in [(left, right), (right, left)] {
            if let Some(step) = written_step(ctx, other)?
                && crate::call::converts_as_is(ctx, one, at)?
            {
                return Ok(Some((other.clone(), step)));
            }
        }
    }
    Ok(None)
}

/// The steps of an address from its root, outermost first, and the root.
pub(crate) fn path(ctx: &mut Ctx, at: &Value) -> Elab<(Value, Vec<Step>)> {
    let mut steps = Vec::new();
    let mut current = written(ctx, at)?;
    for _ in 0..crate::path::MAX_PATH {
        let Some(one) = step(ctx, &current)? else {
            steps.reverse();
            return Ok((current, steps));
        };
        current = written(ctx, one.base())?;
        steps.push(one);
    }
    Err(ElabError::Core(CoreError::TooDeep))
}

/// An address as it is written inside an array, `at_cell(..)` or
/// `at_offset(..)`: itself, or for a local what an equation in scope says
/// it is. `None` for an address that nothing says is inside an array.
pub(crate) fn written_inside(ctx: &mut Ctx, at: &Value) -> Elab<Option<Value>> {
    Ok(match equated(ctx, at)? {
        Some((written, Step::Range { .. } | Step::Cell { .. })) => Some(written),
        _ => None,
    })
}

/// The array and the index of an address that is a cell of an array, as it
/// is written: `at_cell(at, i)`, folded or unfolded.
pub(crate) fn cell_parts(ctx: &mut Ctx, at: &Value) -> Elab<Option<(Value, Value)>> {
    Ok(match written_step(ctx, at)? {
        Some(Step::Cell { base, index }) => Some((base, index)),
        _ => None,
    })
}

/// The steps a walk up from an address goes through.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Through {
    /// Cells and ranges: the array an address is in, and the arrays of
    /// arrays around it.
    Arrays,
    /// Fields: the records around a field.
    Fields,
    /// Every step.
    All,
}

/// The first address above `lower` on its path, nearest first, at which
/// `here` holds, going up through the steps `through` names. `None` where
/// none does before the walk meets another step or the root. This is how a
/// piece is known to be cut from a record or an array (`lang.md` 4.6).
pub(crate) fn above(
    ctx: &mut Ctx,
    lower: &Value,
    through: Through,
    here: &mut dyn FnMut(&mut Ctx, &Value) -> Elab<bool>,
) -> Elab<Option<Value>> {
    let mut current = written(ctx, lower)?;
    for _ in 0..crate::path::MAX_PATH {
        let Some(one) = step(ctx, &current)? else {
            return Ok(None);
        };
        let goes = match (&one, through) {
            (_, Through::All) => true,
            (Step::Range { .. } | Step::Cell { .. }, Through::Arrays) => true,
            (Step::Field { .. }, Through::Fields) => true,
            _ => false,
        };
        if !goes {
            return Ok(None);
        }
        current = written(ctx, one.base())?;
        if here(ctx, &current)? {
            return Ok(Some(current));
        }
    }
    Ok(None)
}
