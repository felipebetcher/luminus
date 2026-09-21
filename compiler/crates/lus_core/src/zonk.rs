//! Replacing solved metavariables in a term, and nothing else (m2.md A6).
//!
//! `zonk` copies a term with every solved meta replaced by its solution and
//! changes nothing else: a `Let` stays a `Let`, a call stays a call, a `Match`
//! keeps its branches, a `Fix` its kind and its unfolding, and every node keeps
//! the origin it had. Evaluating and quoting a whole body would inline every
//! `Let` and run every `match` whose scrutinee is known, and the body is what
//! gets compiled, so nothing but a meta node is evaluated here.
//!
//! A meta node is a `Meta(m)`, or an `App(Meta(m), args)`, whose meta is
//! solved. It is evaluated under a fresh variable for each binder it stands
//! under and quoted back in `Folded` mode, which is what applies the solution
//! to the arguments. A solved meta inside that solution comes out solved too,
//! because quoting writes a solved meta as its solution. An unsolved meta stays
//! as it is, with its arguments zonked.
//!
//! A subterm with no solved meta in it is given back as the id it was. Most of
//! a definition has no meta at all, and copying it would double the store.

use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at};
use crate::ids::{FixId, Lvl, MatchId, MetaId, TelescopeId, TermId};
use crate::quote::{QuoteMode, quote_at};
use crate::term::{Binder, BranchData, FixData, LetData, MatchData, Term};
use crate::value::{Closure, Elim, Env, Head, Spine, UnfoldHead, Value};

/// A copy of `term`, which stands under `depth` variables, with every solved
/// metavariable replaced by its solution and nothing else changed.
pub fn zonk(cx: &mut Cx, depth: Lvl, term: TermId) -> Result<TermId, CoreError> {
    zonk_at(cx, depth, term, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn zonk_at(cx: &mut Cx, depth: Lvl, term: TermId, rec: u32) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    match node {
        // Nothing of these holds a term or a meta.
        Term::Var(_)
        | Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Sort(_)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Str(_) => Ok(term),
        Term::Meta(meta) => {
            if cx.metas().is_solved(meta) {
                solution_of(cx, depth, term, rec)
            } else {
                Ok(term)
            }
        }
        Term::App(fun, args) => {
            let head = cx.store().term(fun).ok_or(CoreError::BadId)?;
            // The solution is applied to the arguments by evaluating the call
            // itself, so a solved meta at the head takes the whole node.
            if let Term::Meta(meta) = head
                && cx.metas().is_solved(meta)
            {
                return solution_of(cx, depth, term, rec);
            }
            let written = cx.store().terms(args).to_vec();
            let zonked_fun = zonk_at(cx, depth, fun, next)?;
            let zonked_args = zonk_list(cx, depth, &written, next)?;
            if zonked_fun == fun && zonked_args == written {
                return Ok(term);
            }
            let range = cx.store_mut().add_terms(&zonked_args);
            add_like(cx, term, Term::App(zonked_fun, range))
        }
        Term::Pi(telescope, result) => {
            let (zonked, under) = zonk_telescope(cx, depth, telescope, next)?;
            let zonked_result = zonk_at(cx, under, result, next)?;
            if zonked == telescope && zonked_result == result {
                return Ok(term);
            }
            add_like(cx, term, Term::Pi(zonked, zonked_result))
        }
        Term::Lam(telescope, body) => {
            let (zonked, under) = zonk_telescope(cx, depth, telescope, next)?;
            let zonked_body = zonk_at(cx, under, body, next)?;
            if zonked == telescope && zonked_body == body {
                return Ok(term);
            }
            add_like(cx, term, Term::Lam(zonked, zonked_body))
        }
        Term::Let(id) => {
            let data = cx.store().let_data(id).ok_or(CoreError::BadId)?;
            let ty = zonk_at(cx, depth, data.ty, next)?;
            let value = zonk_at(cx, depth, data.value, next)?;
            // The rest of the block stands under the binding.
            let body = zonk_at(cx, one_more(depth), data.body, next)?;
            if ty == data.ty && value == data.value && body == data.body {
                return Ok(term);
            }
            let made = cx.store_mut().add_let(LetData {
                name: data.name,
                ty,
                value,
                body,
            });
            add_like(cx, term, Term::Let(made))
        }
        // A tuple type is its telescope: nothing stands under all of it.
        Term::TupleTy(telescope, name) => {
            let (zonked, _) = zonk_telescope(cx, depth, telescope, next)?;
            if zonked == telescope {
                return Ok(term);
            }
            add_like(cx, term, Term::TupleTy(zonked, name))
        }
        Term::Tuple(ty, fields) => {
            let written = cx.store().terms(fields).to_vec();
            let zonked_ty = zonk_at(cx, depth, ty, next)?;
            let zonked_fields = zonk_list(cx, depth, &written, next)?;
            if zonked_ty == ty && zonked_fields == written {
                return Ok(term);
            }
            let range = cx.store_mut().add_terms(&zonked_fields);
            add_like(cx, term, Term::Tuple(zonked_ty, range))
        }
        Term::Proj(base, field, name) => {
            let zonked = zonk_at(cx, depth, base, next)?;
            if zonked == base {
                return Ok(term);
            }
            add_like(cx, term, Term::Proj(zonked, field, name))
        }
        Term::Match(id) => zonk_match(cx, depth, term, id, next),
        Term::Fix(id) => zonk_fix(cx, depth, term, id, next),
    }
}

/// The first unsolved metavariable of a term, looking through the solved ones
/// into their solutions, or `None` when every meta it reaches is solved. It is
/// what says whether a definition still has a hole (LUS2002).
pub fn has_unsolved_meta(cx: &Cx, term: TermId) -> Option<MetaId> {
    unsolved_in_term(cx, term, 0)
}

// ---- the nodes that carry their parts aside --------------------------------

/// A `match`: the scrutinee where the match stands, the motive under one
/// binder, each branch under the fields it binds, the catch-all under none.
fn zonk_match(
    cx: &mut Cx,
    depth: Lvl,
    term: TermId,
    id: MatchId,
    rec: u32,
) -> Result<TermId, CoreError> {
    let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
    let scrutinee = zonk_at(cx, depth, data.scrutinee, rec)?;
    let motive = zonk_at(cx, one_more(depth), data.motive, rec)?;
    let written: Vec<BranchData> = cx.store().branches(data.branches).to_vec();
    let mut branches = Vec::with_capacity(written.len());
    let mut branches_changed = false;
    for branch in &written {
        let fields = branch_fields(cx, branch)?;
        let body = zonk_at(cx, Lvl(depth.0.saturating_add(fields)), branch.body, rec)?;
        branches_changed |= body != branch.body;
        branches.push(BranchData { body, ..*branch });
    }
    let default = match data.default {
        Some(body) => Some(zonk_at(cx, depth, body, rec)?),
        None => None,
    };
    if !branches_changed
        && scrutinee == data.scrutinee
        && motive == data.motive
        && default == data.default
    {
        return Ok(term);
    }
    let range = if branches_changed {
        cx.store_mut().add_branches(&branches)
    } else {
        data.branches
    };
    let made = cx.store_mut().add_match(MatchData {
        scrutinee,
        motive,
        branches: range,
        default,
        ..data
    });
    add_like(cx, term, Term::Match(made))
}

/// A local function: its telescope and its result are not under the function,
/// its body is, after the binders (m2.md A3).
fn zonk_fix(
    cx: &mut Cx,
    depth: Lvl,
    term: TermId,
    id: FixId,
    rec: u32,
) -> Result<TermId, CoreError> {
    let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
    let (telescope, under) = zonk_telescope(cx, depth, data.telescope, rec)?;
    let result = zonk_at(cx, under, data.result, rec)?;
    let body = zonk_at(cx, one_more(under), data.body, rec)?;
    if telescope == data.telescope && result == data.result && body == data.body {
        return Ok(term);
    }
    let made = cx.store_mut().add_fix(FixData {
        telescope,
        result,
        body,
        ..data
    });
    add_like(cx, term, Term::Fix(made))
}

/// Every binder of a telescope, the type of binder `i` under binders `0..i`. It
/// gives the telescope and the depth under all of them.
fn zonk_telescope(
    cx: &mut Cx,
    depth: Lvl,
    id: TelescopeId,
    rec: u32,
) -> Result<(TelescopeId, Lvl), CoreError> {
    let written = cx.store().telescope(id).ok_or(CoreError::BadId)?.to_vec();
    let mut binders = Vec::with_capacity(written.len());
    let mut changed = false;
    let mut level = depth;
    for binder in &written {
        let ty = zonk_at(cx, level, binder.ty, rec)?;
        changed |= ty != binder.ty;
        binders.push(Binder { ty, ..*binder });
        level = one_more(level);
    }
    let id = if changed {
        cx.store_mut().add_telescope(&binders)
    } else {
        id
    };
    Ok((id, level))
}

/// Every term of a list, in order.
fn zonk_list(
    cx: &mut Cx,
    depth: Lvl,
    terms: &[TermId],
    rec: u32,
) -> Result<Vec<TermId>, CoreError> {
    let mut out = Vec::with_capacity(terms.len());
    for &term in terms {
        out.push(zonk_at(cx, depth, term, rec)?);
    }
    Ok(out)
}

/// The solution of a meta node, applied to the arguments the node gives it:
/// the node is evaluated under a fresh variable for each binder it stands
/// under, and written back out with no glued call unfolded.
fn solution_of(cx: &mut Cx, depth: Lvl, node: TermId, rec: u32) -> Result<TermId, CoreError> {
    let env = fresh_env(depth);
    let value = eval_at(cx, &env, node, rec)?;
    quote_at(cx, depth, &value, QuoteMode::Folded, rec)
}

/// An environment of `depth` fresh variables: the context the term stands in.
fn fresh_env(depth: Lvl) -> Env {
    (0..depth.0).fold(Env::empty(), |env, level| env.push(Value::var(Lvl(level))))
}

/// Adds a node in the place of another one, with the origin that one had. A
/// zonked term stands where the term it was copied from stood.
fn add_like(cx: &mut Cx, old: TermId, node: Term) -> Result<TermId, CoreError> {
    let origin = cx.store().origin(old).ok_or(CoreError::BadId)?;
    Ok(cx.store_mut().add(node, origin))
}

/// How many variables a branch binds: the fields its constructor declares, or,
/// for the branch of a tuple, the names the pattern wrote. It is the rule
/// quoting follows, so the two agree on every term.
fn branch_fields(cx: &Cx, branch: &BranchData) -> Result<u32, CoreError> {
    match branch.ctor {
        Some(ctor) => cx
            .signature()
            .ctor(ctor)
            .map(|decl| cx.store().telescope_len(decl.fields))
            // A branch of a constructor nobody declared would be read under the
            // wrong number of binders (m2.md A1).
            .ok_or(CoreError::BadId),
        // A tuple branch names no constructor, and the term says nothing else
        // about how many fields its scrutinee has.
        None => Ok(count(cx.store().names(branch.names).len())),
    }
}

/// One binder more.
fn one_more(depth: Lvl) -> Lvl {
    Lvl(depth.0.saturating_add(1))
}

/// A length as a `u32`. A pattern never names more fields than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

// ---- looking for an unsolved meta ------------------------------------------

/// The first unsolved meta of a term, in the order the term is written. A term
/// nested past `MAX_DEPTH` gives `None`: `zonk` reports `TooDeep` on it first.
fn unsolved_in_term(cx: &Cx, term: TermId, rec: u32) -> Option<MetaId> {
    if rec >= MAX_DEPTH {
        return None;
    }
    let next = rec.saturating_add(1);
    match cx.store().term(term)? {
        Term::Var(_)
        | Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Sort(_)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Str(_) => None,
        // A solved meta stands for its solution, so what counts is what the
        // solution still leaves open.
        Term::Meta(meta) => match cx.metas().lookup(meta) {
            Some(solution) => unsolved_in_value(cx, solution, next),
            None => Some(meta),
        },
        Term::App(fun, args) => unsolved_in_term(cx, fun, next)
            .or_else(|| unsolved_in_terms(cx, cx.store().terms(args), next)),
        Term::Pi(telescope, body) | Term::Lam(telescope, body) => {
            unsolved_in_telescope(cx, telescope, next).or_else(|| unsolved_in_term(cx, body, next))
        }
        Term::Let(id) => {
            let data = cx.store().let_data(id)?;
            unsolved_in_term(cx, data.ty, next)
                .or_else(|| unsolved_in_term(cx, data.value, next))
                .or_else(|| unsolved_in_term(cx, data.body, next))
        }
        Term::TupleTy(telescope, _) => unsolved_in_telescope(cx, telescope, next),
        Term::Tuple(ty, fields) => unsolved_in_term(cx, ty, next)
            .or_else(|| unsolved_in_terms(cx, cx.store().terms(fields), next)),
        Term::Proj(base, _, _) => unsolved_in_term(cx, base, next),
        Term::Match(id) => {
            let data = cx.store().match_data(id)?;
            let branches = cx.store().branches(data.branches);
            unsolved_in_term(cx, data.scrutinee, next)
                .or_else(|| unsolved_in_term(cx, data.motive, next))
                .or_else(|| {
                    branches
                        .iter()
                        .find_map(|branch| unsolved_in_term(cx, branch.body, next))
                })
                .or_else(|| {
                    data.default
                        .and_then(|body| unsolved_in_term(cx, body, next))
                })
        }
        Term::Fix(id) => unsolved_in_fix(cx, id, next),
    }
}

/// The first unsolved meta of a list of terms.
fn unsolved_in_terms(cx: &Cx, terms: &[TermId], rec: u32) -> Option<MetaId> {
    terms
        .iter()
        .find_map(|&term| unsolved_in_term(cx, term, rec))
}

/// The first unsolved meta in the types of a telescope's binders.
fn unsolved_in_telescope(cx: &Cx, id: TelescopeId, rec: u32) -> Option<MetaId> {
    cx.store()
        .telescope(id)?
        .iter()
        .find_map(|binder| unsolved_in_term(cx, binder.ty, rec))
}

/// The first unsolved meta in the parts of a local function.
fn unsolved_in_fix(cx: &Cx, id: FixId, rec: u32) -> Option<MetaId> {
    let data = cx.store().fix_data(id)?;
    unsolved_in_telescope(cx, data.telescope, rec)
        .or_else(|| unsolved_in_term(cx, data.result, rec))
        .or_else(|| unsolved_in_term(cx, data.body, rec))
}

/// The first unsolved meta of a value: the solution of a meta is a value, so
/// looking through a solved meta comes here.
///
/// A global on a head is not entered: its body is a term of its own, which the
/// elaborator zonks when it sets it. The type a `Tuple` value carries is not
/// entered either; it is a lazy cell, and forcing it here would run work that
/// only quoting asks for.
fn unsolved_in_value(cx: &Cx, value: &Value, rec: u32) -> Option<MetaId> {
    if rec >= MAX_DEPTH {
        return None;
    }
    let next = rec.saturating_add(1);
    match value {
        Value::Rigid(head, spine) => {
            let inside = match head {
                Head::Var(_) | Head::Global(_) => None,
                Head::Fix(id, env) => unsolved_in_closed_fix(cx, *id, env, next),
            };
            inside.or_else(|| unsolved_in_spine(cx, spine, next))
        }
        Value::Flex(meta, spine) => match cx.metas().lookup(*meta) {
            Some(solution) => {
                unsolved_in_value(cx, solution, next).or_else(|| unsolved_in_spine(cx, spine, next))
            }
            None => Some(*meta),
        },
        Value::Unfold(head, spine, _) => {
            let inside = match head {
                UnfoldHead::Global(_) => None,
                UnfoldHead::Fix(id, env) => unsolved_in_closed_fix(cx, *id, env, next),
            };
            inside.or_else(|| unsolved_in_spine(cx, spine, next))
        }
        Value::Sort(_) | Value::Nat(_) | Value::U64(_) | Value::Str(_) => None,
        Value::Pi(closure) | Value::Lam(closure) | Value::TupleTy(closure, _) => {
            unsolved_in_closure(cx, closure, next)
        }
        Value::Tuple(_, fields) => unsolved_in_values(cx, fields, next),
        Value::TypeCon(_, args) | Value::Ctor(_, args) => unsolved_in_values(cx, args, next),
    }
}

/// The first unsolved meta of a list of values.
fn unsolved_in_values(cx: &Cx, values: &[Value], rec: u32) -> Option<MetaId> {
    values
        .iter()
        .find_map(|value| unsolved_in_value(cx, value, rec))
}

/// The first unsolved meta of a closure: the terms it points at, and the values
/// its free variables stand for.
fn unsolved_in_closure(cx: &Cx, closure: &Closure, rec: u32) -> Option<MetaId> {
    unsolved_in_telescope(cx, closure.telescope, rec)
        .or_else(|| unsolved_in_term(cx, closure.body, rec))
        .or_else(|| unsolved_in_env(cx, &closure.env, rec))
}

/// The same for a local function that a value carries with the environment it
/// was made in.
fn unsolved_in_closed_fix(cx: &Cx, id: FixId, env: &Env, rec: u32) -> Option<MetaId> {
    unsolved_in_fix(cx, id, rec).or_else(|| unsolved_in_env(cx, env, rec))
}

/// The first unsolved meta in what an environment holds, innermost first.
fn unsolved_in_env(cx: &Cx, env: &Env, rec: u32) -> Option<MetaId> {
    (0..env.len())
        .filter_map(|index| env.lookup(crate::ids::Ix(index)))
        .find_map(|value| unsolved_in_value(cx, value, rec))
}

/// The first unsolved meta in the eliminations that wait on a stuck value.
fn unsolved_in_spine(cx: &Cx, spine: &Spine, rec: u32) -> Option<MetaId> {
    spine.iter().find_map(|elim| match elim {
        Elim::App(args) => unsolved_in_values(cx, args, rec),
        Elim::Proj(_, _) => None,
        Elim::Match(id, env) => {
            let data = cx.store().match_data(*id)?;
            let branches = cx.store().branches(data.branches);
            unsolved_in_term(cx, data.motive, rec)
                .or_else(|| {
                    branches
                        .iter()
                        .find_map(|branch| unsolved_in_term(cx, branch.body, rec))
                })
                .or_else(|| {
                    data.default
                        .and_then(|body| unsolved_in_term(cx, body, rec))
                })
                .or_else(|| unsolved_in_env(cx, env, rec))
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Origin;

    #[test]
    fn a_term_the_store_does_not_hold_is_an_error_and_not_a_panic() {
        let mut cx = Cx::default();
        assert_eq!(
            zonk(&mut cx, Lvl(0), TermId::new(0)).err(),
            Some(CoreError::BadId)
        );
        assert_eq!(has_unsolved_meta(&cx, TermId::new(0)), None);
    }

    #[test]
    fn zonking_stops_at_the_depth_limit() {
        let mut cx = Cx::default();
        let term = cx.store_mut().add(Term::U64(1), Origin::CHECKER);
        assert_eq!(
            zonk_at(&mut cx, Lvl(0), term, MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
    }

    #[test]
    fn a_literal_is_the_node_it_was() {
        let mut cx = Cx::default();
        let term = cx.store_mut().add(Term::U64(7), Origin(4));
        assert_eq!(zonk(&mut cx, Lvl(0), term), Ok(term));
        // Nothing was copied, so the store holds what it held.
        assert_eq!(cx.store().term_count(), 1);
    }
}
