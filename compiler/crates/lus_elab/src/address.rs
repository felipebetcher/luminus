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

use lus_core::nat::BigUint;
use lus_core::value::{FormValue, Head, Value};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId};
use lus_term::library::Known;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// One step of an address: what it is a step of, and how.
#[derive(Clone)]
pub(crate) enum Step<'r> {
    /// The field of that number of the record at `base`, or of the
    /// constructor `arm` of the variant there (`lang.md` 2.10).
    Field {
        base: Value<'r>,
        field: u32,
        arm: Option<CtorId>,
    },
    /// `at_offset(base, from, count = count)`, a range of the array at
    /// `base`.
    Range {
        base: Value<'r>,
        from: Value<'r>,
        count: Value<'r>,
    },
    /// `at_cell(base, index)`, one cell of the array at `base`.
    Cell { base: Value<'r>, index: Value<'r> },
    /// `bytes_of(base)`, the bytes of the cell at `base`.
    Bytes { base: Value<'r> },
}

impl<'r> Step<'r> {
    /// The address one step above: the record, the array or the cell.
    pub(crate) fn base(&self) -> &Value<'r> {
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
pub(crate) fn written<'r>(ctx: &Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, Value<'r>> {
    Ok(lus_core::eval::force_written(ctx.cx(), *at, 0)?)
}

/// The arguments of a call of a declared name, when a value is one, read as
/// the call is written: `at_cell` and `bytes_of` are definitions, and are
/// read by their names before they unfold.
pub(crate) fn call_of<'r>(
    ctx: &Ctx<'_, 'r>,
    value: &Value<'r>,
) -> Elab<'r, Option<(GlobalId, Vec<Value<'r>>)>> {
    let called = lus_core::eval::written_call(ctx.cx(), value, 0)?;
    Ok(called.map(|(id, args)| (id, args.to_vec())))
}

/// The step an address is, read as it is written.
pub(crate) fn written_step<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
) -> Elab<'r, Option<Step<'r>>> {
    let at = written(ctx, at)?;
    if let Value::Rigid(Head::Form(form), spine) = &at
        && spine.is_empty()
    {
        match &**form {
            FormValue::Field(base, field, _) => {
                return Ok(Some(Step::Field {
                    base: *base,
                    field: *field,
                    arm: None,
                }));
            }
            FormValue::Arm(base, ctor, field) => {
                return Ok(Some(Step::Field {
                    base: *base,
                    field: *field,
                    arm: Some(*ctor),
                }));
            }
            _ => {}
        }
    }
    let builtins = *ctx.cx().signature().builtins();
    let Some((id, args)) = call_of(ctx, &at)? else {
        return Ok(None);
    };
    Ok(match args.as_slice() {
        [_, _, base, from, count] if Some(id) == builtins.global(Known::MemoryAtOffset) => {
            Some(Step::Range {
                base: *base,
                from: *from,
                count: *count,
            })
        }
        [_, _, base, index] if Some(id) == builtins.global(Known::MemoryAtCell) => {
            Some(Step::Cell {
                base: *base,
                index: *index,
            })
        }
        [_, base] if Some(id) == builtins.global(Known::BytesBytesOf) => {
            Some(Step::Bytes { base: *base })
        }
        // `at_cell` unfolded: a range of one cell at the type of its element
        // (`lang.md` 2.10).
        [_, to, range, _] if Some(id) == builtins.global(Known::MemoryRetype) => {
            match call_of(ctx, range)? {
                Some((inner, parts)) if Some(inner) == builtins.global(Known::MemoryAtOffset) => {
                    match parts.as_slice() {
                        [elem, _, base, from, count]
                            if matches!(ctx.force(count)?, Value::Nat(one) if *one == BigUint::from(1u32))
                                && crate::call::converts_as_is(ctx, to, elem)? =>
                        {
                            Some(Step::Cell {
                                base: *base,
                                index: *from,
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
pub(crate) fn of_a_local<'r>(ctx: &Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, bool> {
    Ok(matches!(ctx.force(at)?, Value::Rigid(Head::Var(_), _)))
}

/// The step an address is: as it is written, or for a local as an equation
/// in scope says it is. The equation gives the address as it is written
/// too.
pub(crate) fn step<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, Option<Step<'r>>> {
    Ok(equated(ctx, at)?.map(|(_, step)| step))
}

/// The address as it is written as a step, and that step: itself, or for a
/// local what an equation in scope says it is. `None` for a root.
pub(crate) fn equated<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Step<'r>)>> {
    if let Some(step) = written_step(ctx, at)? {
        return Ok(Some((*at, step)));
    }
    if !of_a_local(ctx, at)? {
        return Ok(None);
    }
    let Some(eq) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
    else {
        return Ok(None);
    };
    let types: Vec<Value> = ctx
        .locals()
        .iter()
        .filter(|local| local.kind.binds())
        .map(|local| local.ty)
        .collect();
    for ty in types {
        let Value::TypeCon(id, args, ..) = ctx.force(&ty)? else {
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
                return Ok(Some((*other, step)));
            }
        }
    }
    Ok(None)
}

/// The step a local address is, as an equation in scope says, with the
/// address it is written as, the level of that equation and whether it is
/// written with the local on the right. `None` where no equation of the
/// scope says it.
pub(crate) fn equated_by<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Step<'r>, lus_term::ids::Lvl, bool)>> {
    if !of_a_local(ctx, at)? {
        return Ok(None);
    }
    let Some(eq) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
    else {
        return Ok(None);
    };
    let equations: Vec<(lus_term::ids::Lvl, Value<'r>)> = ctx
        .locals()
        .iter()
        .filter(|local| local.kind.binds())
        .map(|local| (local.level, local.ty))
        .collect();
    for (level, ty) in equations {
        let Value::TypeCon(id, args, ..) = ctx.force(&ty)? else {
            continue;
        };
        let [_, left, right] = args.as_ref() else {
            continue;
        };
        if id != eq {
            continue;
        }
        for (one, other, flipped) in [(left, right, false), (right, left, true)] {
            if let Some(step) = written_step(ctx, other)?
                && crate::call::converts_as_is(ctx, one, at)?
            {
                return Ok(Some((*other, step, level, flipped)));
            }
        }
    }
    Ok(None)
}

/// The steps of an address from its root, outermost first, and the root.
pub(crate) fn path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
) -> Elab<'r, (Value<'r>, Vec<Step<'r>>)> {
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

/// A part of a path from its root: a field, the bytes of a cell, or a run
/// of ranges and cells inside one array.
pub(crate) enum Part<'r> {
    /// The field of that number of a record, or of a constructor of a
    /// variant.
    Field(u32, Option<CtorId>),
    /// The bytes of a cell.
    Bytes,
    /// Ranges and cells of one array, outermost first. A cell ends a run:
    /// what comes after it is inside the cell.
    Run(Vec<Step<'r>>),
}

/// The parts of a path, from the steps [`path`] gives.
pub(crate) fn parts<'r>(steps: Vec<Step<'r>>) -> Vec<Part<'r>> {
    let mut parts = Vec::new();
    let mut run = Vec::new();
    for step in steps {
        match step {
            Step::Range { .. } => run.push(step),
            Step::Cell { .. } => {
                run.push(step);
                parts.push(Part::Run(std::mem::take(&mut run)));
            }
            Step::Field { field, arm, .. } => {
                if !run.is_empty() {
                    parts.push(Part::Run(std::mem::take(&mut run)));
                }
                parts.push(Part::Field(field, arm));
            }
            Step::Bytes { .. } => {
                if !run.is_empty() {
                    parts.push(Part::Run(std::mem::take(&mut run)));
                }
                parts.push(Part::Bytes);
            }
        }
    }
    if !run.is_empty() {
        parts.push(Part::Run(run));
    }
    parts
}

/// The cells of its array that a run covers, where every start, count and
/// index of it is a number written out: the first cell, how many, and
/// whether the run ends at a cell. By the laws of addresses
/// (`lang.md` 3.2), a range of a range starts at the sum of the two
/// starts, and a cell of a range is a cell of the array.
pub(crate) fn cells_of<'r>(
    ctx: &Ctx<'_, 'r>,
    run: &[Step<'r>],
) -> Elab<'r, Option<(BigUint, BigUint, bool)>> {
    let mut start = BigUint::from(0u32);
    let mut count = None;
    let mut cell = false;
    for step in run {
        let (from, cells) = match step {
            Step::Range { from, count, .. } => (from, Some(count)),
            Step::Cell { index, .. } => (index, None),
            Step::Field { .. } | Step::Bytes { .. } => return Ok(None),
        };
        let Value::Nat(from) = ctx.force(from)? else {
            return Ok(None);
        };
        start += &*from;
        count = match cells {
            Some(cells) => match ctx.force(cells)? {
                Value::Nat(cells) => Some(cells),
                _ => return Ok(None),
            },
            None => {
                cell = true;
                Some(ctx.cx().region().nat(BigUint::from(1u32)))
            }
        };
    }
    Ok(count.map(|count| (start, (*count).clone(), cell)))
}

/// Whether `asked` lies below `held` on one path, through a field, a cell
/// or the bytes of a cell among the steps past `held`. What is at `held`
/// then holds a value of another type than what is at `asked`: a token
/// there is one above the one asked, and a cut reaches the one asked
/// (`lang.md` 4.6). Ranges alone are left out: a range of the whole array
/// is the array again.
pub(crate) fn below_by_a_step<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
) -> Elab<'r, bool> {
    let (root, steps) = path(ctx, asked)?;
    let (other, held_steps) = path(ctx, held)?;
    if held_steps.len() >= steps.len() || !crate::call::converts_as_is(ctx, &root, &other)? {
        return Ok(false);
    }
    for (step, held_step) in steps.iter().zip(&held_steps) {
        if !same_step(ctx, step, held_step)? {
            return Ok(false);
        }
    }
    Ok(steps.get(held_steps.len()..).is_some_and(|past| {
        past.iter().any(|step| {
            matches!(
                step,
                Step::Field { .. } | Step::Cell { .. } | Step::Bytes { .. }
            )
        })
    }))
}

/// Whether two steps are one step, as written, of one base.
fn same_step<'r>(ctx: &mut Ctx<'_, 'r>, one: &Step<'r>, other: &Step<'r>) -> Elab<'r, bool> {
    Ok(match (one, other) {
        (
            Step::Field { field, arm, .. },
            Step::Field {
                field: other,
                arm: same,
                ..
            },
        ) => field == other && arm == same,
        (Step::Cell { index, .. }, Step::Cell { index: other, .. }) => {
            crate::call::converts_as_is(ctx, index, other)?
        }
        (
            Step::Range { from, count, .. },
            Step::Range {
                from: other_from,
                count: other_count,
                ..
            },
        ) => {
            crate::call::converts_as_is(ctx, from, other_from)?
                && crate::call::converts_as_is(ctx, count, other_count)?
        }
        (Step::Bytes { .. }, Step::Bytes { .. }) => true,
        _ => false,
    })
}

/// An address as it is written inside an array, `at_cell(..)` or
/// `at_offset(..)`: itself, or for a local what an equation in scope says
/// it is. `None` for an address that nothing says is inside an array.
pub(crate) fn written_inside<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    Ok(match equated(ctx, at)? {
        Some((written, Step::Range { .. } | Step::Cell { .. })) => Some(written),
        _ => None,
    })
}

/// The array and the index of an address that is a cell of an array, as it
/// is written: `at_cell(at, i)`, folded or unfolded.
pub(crate) fn cell_parts<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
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
pub(crate) fn above<'r>(
    ctx: &mut Ctx<'_, 'r>,
    lower: &Value<'r>,
    through: Through,
    here: &mut dyn FnMut(&mut Ctx<'_, 'r>, &Value<'r>) -> Elab<'r, bool>,
) -> Elab<'r, Option<Value<'r>>> {
    let mut current = written(ctx, lower)?;
    for _ in 0..crate::path::MAX_PATH {
        let Some(one) = step(ctx, &current)? else {
            return Ok(None);
        };
        let goes = matches!(
            (&one, through),
            (_, Through::All)
                | (Step::Range { .. } | Step::Cell { .. }, Through::Arrays)
                | (Step::Field { .. }, Through::Fields)
        );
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
