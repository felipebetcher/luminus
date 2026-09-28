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
use crate::eval::{Cx, apply_spine, close_body, eval_at, force_at, open_telescope};
use crate::ids::{FixId, Lvl, MatchId, Origin, PlaceId, TelescopeId, TermId};
use crate::term::{Binder, BranchData, FixData, JoinData, LendKind, MatchData, Place, Term};
use crate::value::{Closure, Elim, Env, Head, MemoryHead, PlaceValue, Spine, UnfoldHead, Value};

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
        Value::Str(id) => Ok(add(cx, Term::Str(*id))),
        // A permission put together again is written back as it stands: every
        // part of it is a value of this scope (`lang.md` 2.10).
        Value::Join(joined) => {
            let record = quote_at(cx, depth, &joined.record, mode, next)?;
            let ptr = quote_at(cx, depth, &joined.ptr, mode, next)?;
            let state = quote_at(cx, depth, &joined.state, mode, next)?;
            let mut terms = Vec::with_capacity(joined.perms.len());
            let mut cells = Vec::with_capacity(joined.perms.len());
            for (number, perm) in &joined.perms {
                terms.push(quote_at(cx, depth, perm, mode, next)?);
                cells.push(*number);
            }
            let perms = cx.store_mut().add_terms(&terms);
            let cells = cx.store_mut().add_numbers(&cells);
            let id = cx.store_mut().add_join(JoinData {
                record,
                ptr,
                state,
                perms,
                cells,
            });
            Ok(add(cx, Term::Join(id)))
        }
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
        MemoryHead::Read(place) => {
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

/// The parts of a place value, as a place of the store. A cell and an
/// abstract place name a variable: a place is a path from a binder, so
/// one whose binder evaluation replaced by a value has no place to be
/// written back as, and is malformed.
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
    let variable = |value: &Value| match value {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
            level.to_index(depth).ok_or(CoreError::BadId)
        }
        _ => Err(CoreError::Malformed),
    };
    Ok(match place {
        PlaceValue::Cell(_, value) => Place::Cell(variable(value)?),
        PlaceValue::Abstract(value) => Place::Abstract(variable(value)?),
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
    let mut out = Vec::with_capacity(open.len());
    let mut level = depth;
    for binder in open {
        let ty = quote_at(cx, level, &binder.ty, mode, rec)?;
        let default = match &binder.default {
            Some(default) => Some(quote_at(cx, level, default, mode, rec)?),
            None => None,
        };
        // A place is read under the binders before its own, as the type is,
        // and written back against the new ones.
        let twin_of = match &binder.twin {
            Some(place) => Some(quote_place_parts(cx, level, place, mode, rec)?),
            None => None,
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

/// A local function, built again over a fresh variable for each of its binders
/// and one for itself. Its telescope and its result are not under the
/// function; its body is, after the binders, and there the function is index
/// zero.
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
        let mut env = made_in.clone();
        let mut level = depth;
        for _ in 0..fields {
            env = env.push(Value::var(level));
            level = Lvl(level.0.saturating_add(1));
        }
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
