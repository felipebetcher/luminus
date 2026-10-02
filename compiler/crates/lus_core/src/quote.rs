//! Quoting: a value and the depth of the context give a term.
//!
//! It writes new nodes, so it takes `&mut Cx` where evaluation takes `&Cx`.
//! Nothing here holds a reference into the store while it writes: a reader
//! copies what it needs first.
//!
//! A value never carries a term that can be written back out as it stands: the
//! term it came from reads its free variables against another context. So a
//! closure, a local function and a stuck `match` are built again, binder by
//! binder, over fresh variables. That is what makes a quoted term valid where
//! the caller stands.
//!
//! `Folded` means that no glued call is unfolded, not that nothing runs:
//! quoting a `Lam` or a `Fix` evaluates its body under fresh variables in
//! either mode, because that is what quoting a closure is, and it can fail on
//! a body that cannot be evaluated. What `Folded` keeps is the call as it was
//! written; an unsolved meta stays `?n`, and a solved one is written as its
//! solution in both modes. `Unfolded` forces at every node, so it is a full
//! normal form and an open recursive function has none: it answers
//! `CoreError::TooDeep`. Error messages use `Folded` for that reason.

use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::open_telescope;
use crate::eval::{Cx, apply_spine, bind_fields, close_body, ctor_binders, eval_at, force_at};
use crate::ids::{FixId, Ix, LetId, Lvl, MatchId, Origin, PlaceId, TelescopeId, TermId};
use crate::term::{Binder, BranchData, FixData, Form, LendKind, LetData, MatchData, Place, Term};
use crate::value::{Closure, Elim, Env, FormValue, Head, MemoryHead, PlaceValue, Spine};
use crate::value::{UnfoldHead, Value};

/// How much of a glued value a quoted term shows.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum QuoteMode {
    /// Keep every call as it was written.
    Folded,
    /// Unfold everything: the full normal form.
    Unfolded,
}

/// The term of a value, in a context of `depth` binders.
pub fn quote(cx: &mut Cx, depth: Lvl, value: &Value, mode: QuoteMode) -> Result<TermId, CoreError> {
    quote_at(cx, depth, value, mode, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn quote_at(
    cx: &mut Cx,
    depth: Lvl,
    value: &Value,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let forced;
    let value = if mode == QuoteMode::Unfolded {
        forced = force_at(cx, value.clone(), rec)?;
        &forced
    } else {
        value
    };
    match value {
        Value::Rigid(head, spine) => {
            let base = match head {
                Head::Var(level) => {
                    let ix = level.to_index(depth).ok_or(CoreError::BadId)?;
                    add(cx, Term::Var(ix))
                }
                Head::Global(id) => add(cx, Term::Global(*id)),
                Head::Fix(id, env) => quote_fix(cx, depth, *id, &env.clone(), mode, next)?,
                // Its goal is closed, so the term it came from stands here as
                // it stood there and nothing is built again.
                Head::Decided(id) => add(cx, Term::Decided(*id)),
                Head::Memory(stuck) => quote_memory(cx, depth, stuck, mode, next)?,
                Head::Bound(id, env) => quote_bound(cx, depth, *id, &env.clone(), mode, next)?,
                Head::Form(form) => quote_form(cx, depth, form, mode, next)?,
            };
            quote_spine(cx, depth, base, spine, mode, next)
        }
        // A solved meta is written as its solution in either mode: `?n` is not
        // a term anything downstream can read, and the elaborator replaces
        // every solved meta before a body is set.
        Value::Flex(meta, spine) => match cx.metas().lookup(*meta).cloned() {
            Some(solution) => {
                let value = apply_spine(cx, solution, spine.clone(), rec)?;
                quote_at(cx, depth, &value, mode, next)
            }
            None => {
                let base = add(cx, Term::Meta(*meta));
                quote_spine(cx, depth, base, spine, mode, next)
            }
        },
        // `Unfolded` reaches this only for a local function that is waiting
        // for its arguments, which `force` leaves as it is.
        Value::Unfold(head, spine, _) => {
            let base = match head {
                UnfoldHead::Global(id) => add(cx, Term::Global(*id)),
                UnfoldHead::Fix(id, env) => quote_fix(cx, depth, *id, &env.clone(), mode, next)?,
            };
            quote_spine(cx, depth, base, spine, mode, next)
        }
        Value::Sort(level, class) => Ok(add(cx, Term::Sort(*level, *class))),
        Value::Pi(closure, class) => {
            let (telescope, fresh, level) = quote_telescope(cx, depth, closure, mode, next)?;
            let body = close_body(cx, closure, &fresh, rec)?;
            let body = quote_at(cx, level, &body, mode, next)?;
            Ok(add(cx, Term::Pi(telescope, body, *class)))
        }
        Value::Lam(closure) => {
            let (telescope, fresh, level) = quote_telescope(cx, depth, closure, mode, next)?;
            let body = close_body(cx, closure, &fresh, rec)?;
            let body = quote_at(cx, level, &body, mode, next)?;
            Ok(add(cx, Term::Lam(telescope, body)))
        }
        // A tuple type is its telescope: its closure has no body of its own.
        Value::TupleTy(closure, class) => {
            let (telescope, _, _) = quote_telescope(cx, depth, closure, mode, next)?;
            Ok(add(cx, Term::TupleTy(telescope, *class)))
        }
        Value::Tuple(ty, fields) => {
            // Every core term has a type that can be read off it,
            // so a tuple keeps the type it was written with.
            let ty = ty.get(cx, rec)?;
            let ty = quote_at(cx, depth, &ty, mode, next)?;
            let fields = quote_list(cx, depth, fields, mode, next)?;
            let range = cx.store_mut().add_terms(&fields);
            Ok(add(cx, Term::Tuple(ty, range)))
        }
        Value::TypeCon(id, args) => {
            let base = add(cx, Term::TypeCon(*id));
            quote_call(cx, depth, base, args, mode, next)
        }
        Value::Ctor(id, args) => {
            let base = add(cx, Term::Ctor(*id));
            quote_call(cx, depth, base, args, mode, next)
        }
        Value::Nat(number) => {
            let id = cx.store_mut().add_nat(number.clone());
            Ok(add(cx, Term::Nat(id)))
        }
        Value::U64(number) => Ok(add(cx, Term::U64(*number))),
        Value::Integer(ty, bits) => Ok(add(cx, Term::Integer(*ty, *bits))),
        Value::Str(id) => Ok(add(cx, Term::Str(*id))),
        Value::Array(parts) => {
            let elem = quote_at(cx, depth, &parts.0, mode, next)?;
            let len = quote_at(cx, depth, &parts.1, mode, next)?;
            Ok(add(cx, Term::Array(elem, len)))
        }
        Value::Lent(kind, parts) => {
            let ty = quote_at(cx, depth, &parts.0, mode, next)?;
            let place = quote_place(cx, depth, &parts.1, mode, next)?;
            Ok(add(
                cx,
                match kind {
                    LendKind::Ref => Term::Ref(ty, place),
                    LendKind::Mut => Term::Mut(ty, place),
                },
            ))
        }
        // A variable of type `Place` is no cell: it is written as itself
        // (`lang.md` 4.6).
        Value::Place(place) => match &**place {
            PlaceValue::Abstract(value) => quote_at(cx, depth, value, mode, next),
            _ => {
                let place = quote_place(cx, depth, place, mode, next)?;
                Ok(add(cx, Term::Place(place)))
            }
        },
    }
}

/// A memory operation that evaluation left stuck, written back.
fn quote_memory(
    cx: &mut Cx,
    depth: Lvl,
    stuck: &MemoryHead,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    Ok(match stuck {
        MemoryHead::Val(pointer) => {
            let pointer = quote_place(cx, depth, pointer, mode, rec)?;
            add(cx, Term::Val(pointer))
        }
        // A term names no time: evaluated again in the scope it was quoted
        // into, the operation waits on the same twin, the innermost one
        // that touches its cell there.
        MemoryHead::ValAt(pointer, _) => {
            let pointer = quote_place(cx, depth, pointer, mode, rec)?;
            add(cx, Term::Val(pointer))
        }
        MemoryHead::Read(place) | MemoryHead::ReadAt(place, _) => {
            let place = quote_place(cx, depth, place, mode, rec)?;
            add(cx, Term::Read(place))
        }
        MemoryHead::Write(place, value) => {
            let place = quote_place(cx, depth, place, mode, rec)?;
            let value = quote_at(cx, depth, value, mode, rec)?;
            add(cx, Term::Write(place, value))
        }
        MemoryHead::Lend(kind, place) => {
            let place = quote_place(cx, depth, place, mode, rec)?;
            add(cx, Term::Lend(*kind, place))
        }
    })
}

/// A built-in form of memory written back, part by part.
fn quote_form(
    cx: &mut Cx,
    depth: Lvl,
    form: &FormValue,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let form = match form {
        FormValue::Part(part) => {
            let numerator = part.numerator().magnitude().clone();
            let numerator = cx.store_mut().add_nat(numerator);
            let denominator = cx.store_mut().add_nat(part.denominator().clone());
            Form::Part(numerator, denominator)
        }
        FormValue::Cell(ty) => Form::Cell(quote_at(cx, depth, ty, mode, rec)?),
        FormValue::Frame(at) => Form::Frame(quote_at(cx, depth, at, mode, rec)?),
        FormValue::End(frame, access) => Form::End(
            quote_at(cx, depth, frame, mode, rec)?,
            quote_at(cx, depth, access, mode, rec)?,
        ),
        FormValue::Field(at, field, name) => {
            Form::Field(quote_at(cx, depth, at, mode, rec)?, *field, *name)
        }
        FormValue::Cut(access) => Form::Cut(quote_at(cx, depth, access, mode, rec)?),
        FormValue::Mend(content, parts) => {
            let content = quote_at(cx, depth, content, mode, rec)?;
            let parts = quote_list(cx, depth, parts, mode, rec)?;
            Form::Mend(content, cx.store_mut().add_terms(&parts))
        }
        FormValue::Bytes(id) => Form::Bytes(*id),
        FormValue::Frozen(id) => Form::Frozen(*id),
    };
    let id = cx.store_mut().add_form(form);
    Ok(add(cx, Term::Form(id)))
}

/// A place value written back into the store, in a context of `depth`
/// binders.
pub fn quote_place(
    cx: &mut Cx,
    depth: Lvl,
    place: &PlaceValue,
    mode: QuoteMode,
    rec: u32,
) -> Result<PlaceId, CoreError> {
    let parts = quote_place_parts(cx, depth, place, mode, rec)?;
    Ok(cx.store_mut().add_place(parts))
}

/// The parts of a place value, as a place of the store. A cell is its binder,
/// so it is written back as that variable, whatever the binder holds. An
/// abstract place names a variable too: one that stands for anything else,
/// an unknown most often, is written back as the place that term gives.
fn quote_place_parts(
    cx: &mut Cx,
    depth: Lvl,
    place: &PlaceValue,
    mode: QuoteMode,
    rec: u32,
) -> Result<Place, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    Ok(match place {
        PlaceValue::Cell(level) => Place::Cell(level.to_index(depth).ok_or(CoreError::BadId)?),
        PlaceValue::Abstract(value) => match value {
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                Place::Abstract(level.to_index(depth).ok_or(CoreError::BadId)?)
            }
            // A variable of type `Place` that stands for an unknown, or for
            // a term that is not a variable, is the place that term gives:
            // it reads the same once the unknown is solved (`lang.md` 4.6).
            other => Place::Term(quote_at(cx, depth, other, mode, next)?),
        },
        PlaceValue::Term(value) => Place::Term(quote_at(cx, depth, value, mode, next)?),
        PlaceValue::Static => Place::Static,
        PlaceValue::Val(inner) => Place::Val(quote_place(cx, depth, inner, mode, next)?),
        PlaceValue::Proj(inner, field, name) => {
            Place::Proj(quote_place(cx, depth, inner, mode, next)?, *field, *name)
        }
        PlaceValue::Index(inner, index) => {
            let inner = quote_place(cx, depth, inner, mode, next)?;
            let index = quote_at(cx, depth, index, mode, next)?;
            Place::Index(inner, index)
        }
    })
}

/// Adds a node the checker made.
fn add(cx: &mut Cx, term: Term) -> TermId {
    cx.store_mut().add(term, Origin::CHECKER)
}

/// Every value of a list, in order.
fn quote_list(
    cx: &mut Cx,
    depth: Lvl,
    values: &[Value],
    mode: QuoteMode,
    rec: u32,
) -> Result<Vec<TermId>, CoreError> {
    let mut terms = Vec::with_capacity(values.len());
    for value in values {
        terms.push(quote_at(cx, depth, value, mode, rec)?);
    }
    Ok(terms)
}

/// A head applied to what it holds, or the head alone when it holds nothing.
fn quote_call(
    cx: &mut Cx,
    depth: Lvl,
    base: TermId,
    args: &[Value],
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if args.is_empty() {
        return Ok(base);
    }
    let args = quote_list(cx, depth, args, mode, rec)?;
    let range = cx.store_mut().add_terms(&args);
    Ok(add(cx, Term::App(base, range)))
}

/// Every elimination that waits on a stuck value, the first one first.
fn quote_spine(
    cx: &mut Cx,
    depth: Lvl,
    base: TermId,
    spine: &Spine,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let mut current = base;
    for elim in spine {
        current = match elim {
            Elim::App(args) => {
                let args = quote_list(cx, depth, args, mode, rec)?;
                let range = cx.store_mut().add_terms(&args);
                add(cx, Term::App(current, range))
            }
            Elim::Proj(field, name) => add(cx, Term::Proj(current, *field, *name)),
            Elim::Match(id, env) => quote_match(cx, depth, current, *id, env, mode, rec)?,
        };
    }
    Ok(current)
}

/// The binders of a closure's telescope over fresh variables, each type under
/// the ones before it. It gives the new telescope, the fresh variable of each
/// binder, and the depth under all of them.
fn quote_telescope(
    cx: &mut Cx,
    depth: Lvl,
    closure: &Closure,
    mode: QuoteMode,
    rec: u32,
) -> Result<(TelescopeId, Vec<Value>, Lvl), CoreError> {
    let count = cx.store().telescope_len(closure.telescope);
    let fresh: Vec<Value> = (0..count)
        .map(|step| Value::var(Lvl(depth.0.saturating_add(step))))
        .collect();
    let open = open_telescope(cx, closure, &fresh, rec)?;
    let written: Vec<Option<Place>> = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .iter()
        .map(|binder| binder.twin_of)
        .collect();
    let mut out = Vec::with_capacity(open.len());
    let mut level = depth;
    for (position, binder) in open.into_iter().enumerate() {
        let ty = quote_at(cx, level, &binder.ty, mode, rec)?;
        let default = match &binder.default {
            Some(default) => Some(quote_at(cx, level, default, mode, rec)?),
            None => None,
        };
        // A place is read under the binders before its own, as the type is,
        // and written back against the new ones.
        let at = Opened {
            env: &closure.env,
            depth,
            position,
        };
        let placed = written
            .get(position)
            .copied()
            .flatten()
            .and_then(|place| cells_of_written(cx, at, place, rec));
        let twin_of = match (&binder.twin, placed) {
            (_, Some(place)) => Some(quote_place_parts(cx, level, &place, mode, rec)?),
            (Some(place), None) => {
                let place = cells_at_levels(&closure.env, depth, place, rec)?;
                Some(quote_place_parts(cx, level, &place, mode, rec)?)
            }
            (None, None) => None,
        };
        out.push(Binder {
            name: binder.name,
            ty,
            written: binder.written,
            implicit: binder.implicit,
            role: binder.role,
            key: binder.key,
            default,
            twin_of,
        });
        level = Lvl(level.0.saturating_add(1));
    }
    let id = cx.store_mut().add_telescope(&out);
    Ok((id, fresh, level))
}

/// Where a binder of a telescope is opened: the closure's environment, the
/// level of the first fresh variable, and the binder's position.
#[derive(Clone, Copy)]
struct Opened<'e> {
    env: &'e Env,
    depth: Lvl,
    position: usize,
}

/// The place a binder of a telescope names, as written, with each cell at
/// the level of the context: a binder of the telescope before it is its
/// fresh variable, and a cell of the environment is the variable it holds,
/// or, under a `Val`, the cell the lend it holds names (`lang.md` 4.6).
/// `None` for a place this cannot read, which is then read through the
/// environment.
fn cells_of_written(cx: &Cx, at: Opened<'_>, place: Place, rec: u32) -> Option<PlaceValue> {
    if rec >= MAX_DEPTH {
        return None;
    }
    let next = rec.saturating_add(1);
    let base = at.env.len();
    // The value an index names in the environment, when it names one.
    let slot_value = |ix: crate::ids::Ix| -> Option<Result<Lvl, Value>> {
        let ix = ix.0 as usize;
        if ix < at.position {
            let back = u32::try_from(at.position - 1 - ix).ok()?;
            return Some(Ok(Lvl(at.depth.0.saturating_add(back))));
        }
        let from_end = u32::try_from(ix - at.position).ok()?;
        let slot = base.checked_sub(1)?.checked_sub(from_end)?;
        let value = at.env.at_level(Lvl(slot))?.clone();
        match force_at(cx, value, rec).ok()? {
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() && level < at.depth => {
                Some(Ok(level))
            }
            other => Some(Err(other)),
        }
    };
    Some(match place {
        Place::Cell(ix) => match slot_value(ix)? {
            Ok(level) => PlaceValue::Cell(level),
            Err(_) => return None,
        },
        Place::Val(inner) => {
            let inner = cx.store().place(inner)?;
            if let Place::Cell(ix) = inner
                && let Err(value) = slot_value(ix)?
            {
                let Value::Rigid(Head::Memory(operation), spine) = value else {
                    return None;
                };
                let crate::value::MemoryHead::Lend(_, target) = &*operation else {
                    return None;
                };
                if !spine.is_empty() {
                    return None;
                }
                return Some(target.clone());
            }
            PlaceValue::Val(std::rc::Rc::new(cells_of_written(cx, at, inner, next)?))
        }
        Place::Proj(inner, field, name) => {
            let inner = cx.store().place(inner)?;
            PlaceValue::Proj(
                std::rc::Rc::new(cells_of_written(cx, at, inner, next)?),
                field,
                name,
            )
        }
        _ => return None,
    })
}

/// A place a binder of a closure's telescope names, with each cell moved from
/// its position in the closure's environment to the level of the context it
/// is quoted at. A cell is the position of its binder in the environment it
/// was read in (`lang.md` 4.6): a binder of the telescope is at the level of
/// its fresh variable, and a cell of the environment is the variable it
/// holds, when it holds one. The closure's environment need not be as long
/// as the context: a result type read before the locals of a body is quoted
/// among them.
fn cells_at_levels(
    env: &Env,
    depth: Lvl,
    place: &PlaceValue,
    rec: u32,
) -> Result<PlaceValue, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let base = env.len();
    Ok(match place {
        PlaceValue::Cell(slot) if slot.0 >= base => {
            PlaceValue::Cell(Lvl(depth.0.saturating_add(slot.0 - base)))
        }
        PlaceValue::Cell(slot) => match env.at_level(*slot) {
            Some(Value::Rigid(Head::Var(level), spine)) if spine.is_empty() && *level < depth => {
                PlaceValue::Cell(*level)
            }
            _ => place.clone(),
        },
        PlaceValue::Val(inner) => {
            PlaceValue::Val(std::rc::Rc::new(cells_at_levels(env, depth, inner, next)?))
        }
        PlaceValue::Proj(inner, field, name) => PlaceValue::Proj(
            std::rc::Rc::new(cells_at_levels(env, depth, inner, next)?),
            *field,
            *name,
        ),
        PlaceValue::Index(inner, index) => PlaceValue::Index(
            std::rc::Rc::new(cells_at_levels(env, depth, inner, next)?),
            index.clone(),
        ),
        PlaceValue::Abstract(_) | PlaceValue::Term(_) | PlaceValue::Static => place.clone(),
    })
}

/// A local function, built again over a fresh variable for each of its binders
/// and one for itself. Its telescope and its result are not under the
/// function; its body is, after the binders, and there the function is index
/// zero.
/// What a binding with no definition names, written back out: the binding
/// with its name as its body, `{ name = call; name }`. It is a binding of
/// its own, so a term read back names a value of its own too, and never the
/// one it was written from.
fn quote_bound(
    cx: &mut Cx,
    depth: Lvl,
    id: LetId,
    made_in: &Env,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().let_data(id).ok_or(CoreError::BadId)?;
    let ty = eval_at(cx, made_in, data.ty, next)?;
    let ty = quote_at(cx, depth, &ty, mode, next)?;
    let value = eval_at(cx, made_in, data.value, next)?;
    let value = quote_at(cx, depth, &value, mode, next)?;
    let body = add(cx, Term::Var(Ix(0)));
    let made = cx.store_mut().add_let(LetData {
        ty,
        value,
        body,
        twin_of: None,
        ..data
    });
    Ok(add(cx, Term::Let(made)))
}

fn quote_fix(
    cx: &mut Cx,
    depth: Lvl,
    id: FixId,
    made_in: &Env,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
    let closure = Closure {
        env: made_in.clone(),
        telescope: data.telescope,
        body: data.body,
    };
    let (telescope, fresh, level) = quote_telescope(cx, depth, &closure, mode, next)?;
    let result = close_body(
        cx,
        &Closure {
            body: data.result,
            ..closure.clone()
        },
        &fresh,
        rec,
    )?;
    let result = quote_at(cx, level, &result, mode, next)?;
    // The body sees the function itself, innermost.
    let mut under = fresh;
    under.push(Value::var(level));
    let body = close_body(cx, &closure, &under, rec)?;
    let body = quote_at(cx, Lvl(level.0.saturating_add(1)), &body, mode, next)?;
    let made = cx.store_mut().add_fix(FixData {
        name: data.name,
        kind: data.kind,
        telescope,
        result,
        body,
        unfold: data.unfold,
    });
    Ok(add(cx, Term::Fix(made)))
}

/// A `match` that is stuck on `scrutinee`, built again: the motive under one
/// binder, each branch under the fields it binds, the catch-all under none.
fn quote_match(
    cx: &mut Cx,
    depth: Lvl,
    scrutinee: TermId,
    id: MatchId,
    made_in: &Env,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
    let under_one = made_in.push(Value::var(depth));
    let motive = eval_at(cx, &under_one, data.motive, rec)?;
    let motive = quote_at(cx, Lvl(depth.0.saturating_add(1)), &motive, mode, next)?;
    let branches: Vec<BranchData> = cx.store().branches(data.branches).to_vec();
    let mut out = Vec::with_capacity(branches.len());
    for branch in branches {
        let fields = branch_fields(cx, &branch)?;
        let mut own = Vec::new();
        let mut level = depth;
        for _ in 0..fields {
            own.push(Value::var(level));
            level = Lvl(level.0.saturating_add(1));
        }
        // A field the constructor declares as a twin is a twin here too.
        let env = bind_fields(cx, made_in, ctor_binders(cx, branch.ctor), &own, rec)?;
        // The hypotheses stand under the fields, and the body under both.
        let hypotheses = Closure {
            env: env.clone(),
            telescope: branch.hypotheses,
            body: branch.body,
        };
        let (hypotheses, fresh, level) = quote_telescope(cx, level, &hypotheses, mode, next)?;
        let env = env.extend(fresh);
        let body = eval_at(cx, &env, branch.body, rec)?;
        let body = quote_at(cx, level, &body, mode, next)?;
        out.push(BranchData {
            ctor: branch.ctor,
            // The names point into this same store, so they are kept as they
            // are: the core never reads one.
            names: branch.names,
            hypotheses,
            body,
        });
    }
    let range = cx.store_mut().add_branches(&out);
    let default = match data.default {
        Some(body) => {
            let value = eval_at(cx, made_in, body, rec)?;
            Some(quote_at(cx, depth, &value, mode, next)?)
        }
        None => None,
    };
    let made = cx.store_mut().add_match(MatchData {
        scrutinee,
        type_con: data.type_con,
        motive_name: data.motive_name,
        motive,
        branches: range,
        default,
    });
    Ok(add(cx, Term::Match(made)))
}

/// How many variables a branch binds: the fields its constructor declares, or,
/// for the branch of a tuple, the names the pattern wrote.
fn branch_fields(cx: &Cx, branch: &BranchData) -> Result<u32, CoreError> {
    match branch.ctor {
        Some(ctor) => cx
            .signature()
            .ctor(ctor)
            .map(|decl| cx.store().telescope_len(decl.fields))
            // A branch of a constructor nobody declared would be read under the
            // wrong number of binders.
            .ok_or(CoreError::BadId),
        None => Ok(names_len(cx.store().names(branch.names).len())),
    }
}

/// A length as a `u32`. A pattern never names more fields than that.
fn names_len(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Lvl;

    #[test]
    fn a_variable_that_is_not_in_the_context_is_an_error() {
        let mut cx = Cx::default();
        let value = Value::var(Lvl(3));
        assert_eq!(
            quote(&mut cx, Lvl(0), &value, QuoteMode::Folded).err(),
            Some(CoreError::BadId)
        );
    }

    #[test]
    fn quoting_stops_at_the_depth_limit() {
        let mut cx = Cx::default();
        let value = Value::U64(1);
        assert_eq!(
            quote_at(&mut cx, Lvl(0), &value, QuoteMode::Folded, MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
    }

    #[test]
    fn a_literal_comes_back_as_the_same_node() {
        let mut cx = Cx::default();
        let term = quote(&mut cx, Lvl(0), &Value::U64(7), QuoteMode::Folded);
        let term = term.ok().and_then(|id| cx.store().term(id));
        assert_eq!(term, Some(Term::U64(7)));
    }
}
