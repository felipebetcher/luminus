//! Replacing solved metavariables in a term, and nothing else.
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
//!
//! A `type` definition stores telescopes and not one term, so `zonk_telescope`,
//! `zonk_terms` and `zonk_type_con` do the same for what a `TypeConDecl` and a
//! `CtorDecl` hold: a field type like `ArrayPerm(T, base, length(items), whole)`
//! keeps the implicit argument of `length` as a meta that unification solves
//! later in the same definition, and the checks that follow read the stored
//! terms.

use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at};
use crate::ids::{CtorId, FixId, Lvl, MatchId, MetaId, PlaceId, TelescopeId, TermId, TypeConId};
use crate::quote::{QuoteMode, quote_at};
use crate::term::{
    Binder, BranchData, DecidedData, FixData, Form, LetData, MatchData, Place, Range, Term,
};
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
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Integer(..)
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
            let zonked_fun = zonk_at(cx, depth, fun, next)?;
            let zonked_args = zonk_terms_at(cx, depth, args, next)?;
            if zonked_fun == fun && zonked_args == args {
                return Ok(term);
            }
            add_like(cx, term, Term::App(zonked_fun, zonked_args))
        }
        Term::Pi(telescope, result, class) => {
            let zonked = zonk_telescope_at(cx, depth, telescope, next)?;
            let under = under_telescope(cx, depth, telescope);
            let zonked_result = zonk_at(cx, under, result, next)?;
            if zonked == telescope && zonked_result == result {
                return Ok(term);
            }
            add_like(cx, term, Term::Pi(zonked, zonked_result, class))
        }
        Term::Lam(telescope, body) => {
            let zonked = zonk_telescope_at(cx, depth, telescope, next)?;
            let under = under_telescope(cx, depth, telescope);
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
            let twin_of = zonk_twin(cx, depth, data.twin_of, next)?;
            // The rest of the block stands under the binding.
            let body = zonk_at(cx, one_more(depth), data.body, next)?;
            if ty == data.ty && value == data.value && body == data.body && twin_of == data.twin_of
            {
                return Ok(term);
            }
            let made = cx.store_mut().add_let(LetData {
                ty,
                value,
                body,
                twin_of,
                ..data
            });
            add_like(cx, term, Term::Let(made))
        }
        // A tuple type is its telescope: nothing stands under all of it.
        Term::TupleTy(telescope, class) => {
            let zonked = zonk_telescope_at(cx, depth, telescope, next)?;
            if zonked == telescope {
                return Ok(term);
            }
            add_like(cx, term, Term::TupleTy(zonked, class))
        }
        Term::Tuple(ty, fields) => {
            let zonked_ty = zonk_at(cx, depth, ty, next)?;
            let zonked_fields = zonk_terms_at(cx, depth, fields, next)?;
            if zonked_ty == ty && zonked_fields == fields {
                return Ok(term);
            }
            add_like(cx, term, Term::Tuple(zonked_ty, zonked_fields))
        }
        Term::Proj(base, field, name) => {
            let zonked = zonk_at(cx, depth, base, next)?;
            if zonked == base {
                return Ok(term);
            }
            add_like(cx, term, Term::Proj(zonked, field, name))
        }
        Term::Place(place) => {
            let zonked = zonk_place_at(cx, depth, place, next)?;
            if zonked == place {
                return Ok(term);
            }
            add_like(cx, term, Term::Place(zonked))
        }
        Term::Array(elem, len) => {
            let zonked_elem = zonk_at(cx, depth, elem, next)?;
            let zonked_len = zonk_at(cx, depth, len, next)?;
            if zonked_elem == elem && zonked_len == len {
                return Ok(term);
            }
            add_like(cx, term, Term::Array(zonked_elem, zonked_len))
        }
        Term::Ref(ty, place) | Term::Mut(ty, place) => {
            let zonked_ty = zonk_at(cx, depth, ty, next)?;
            let zonked_place = zonk_place_at(cx, depth, place, next)?;
            if zonked_ty == ty && zonked_place == place {
                return Ok(term);
            }
            let node = match node {
                Term::Ref(..) => Term::Ref(zonked_ty, zonked_place),
                _ => Term::Mut(zonked_ty, zonked_place),
            };
            add_like(cx, term, node)
        }
        Term::Lend(kind, place) => {
            let zonked = zonk_place_at(cx, depth, place, next)?;
            if zonked == place {
                return Ok(term);
            }
            add_like(cx, term, Term::Lend(kind, zonked))
        }
        Term::Read(place) | Term::Val(place) => {
            let zonked = zonk_place_at(cx, depth, place, next)?;
            if zonked == place {
                return Ok(term);
            }
            let node = match node {
                Term::Read(_) => Term::Read(zonked),
                _ => Term::Val(zonked),
            };
            add_like(cx, term, node)
        }
        Term::Write(place, value) => {
            let zonked_place = zonk_place_at(cx, depth, place, next)?;
            let zonked_value = zonk_at(cx, depth, value, next)?;
            if zonked_place == place && zonked_value == value {
                return Ok(term);
            }
            add_like(cx, term, Term::Write(zonked_place, zonked_value))
        }
        Term::List(elem, items) => {
            let zonked_elem = zonk_at(cx, depth, elem, next)?;
            let zonked_items = zonk_terms_at(cx, depth, items, next)?;
            if zonked_elem == elem && zonked_items == items {
                return Ok(term);
            }
            add_like(cx, term, Term::List(zonked_elem, zonked_items))
        }
        Term::Repeat(elem, item, count) => {
            let zonked_elem = zonk_at(cx, depth, elem, next)?;
            let zonked_item = zonk_at(cx, depth, item, next)?;
            let zonked_count = zonk_at(cx, depth, count, next)?;
            if zonked_elem == elem && zonked_item == item && zonked_count == count {
                return Ok(term);
            }
            add_like(
                cx,
                term,
                Term::Repeat(zonked_elem, zonked_item, zonked_count),
            )
        }
        Term::Const(written, value) => {
            let zonked_written = zonk_at(cx, depth, written, next)?;
            let zonked_value = zonk_at(cx, depth, value, next)?;
            if zonked_written == written && zonked_value == value {
                return Ok(term);
            }
            add_like(cx, term, Term::Const(zonked_written, zonked_value))
        }
        Term::Form(id) => {
            let form = cx.store().form(id).ok_or(CoreError::BadId)?;
            let zonked = match form {
                Form::Part(..) | Form::Bytes(_) | Form::Frozen(_) => form,
                Form::Cell(ty) => Form::Cell(zonk_at(cx, depth, ty, next)?),
                Form::Frame(at) => Form::Frame(zonk_at(cx, depth, at, next)?),
                Form::End(frame, access) => Form::End(
                    zonk_at(cx, depth, frame, next)?,
                    zonk_at(cx, depth, access, next)?,
                ),
                Form::Field(at, field, name) => {
                    Form::Field(zonk_at(cx, depth, at, next)?, field, name)
                }
                Form::Cut(access) => Form::Cut(zonk_at(cx, depth, access, next)?),
                Form::Mend(content, parts) => Form::Mend(
                    zonk_at(cx, depth, content, next)?,
                    zonk_terms_at(cx, depth, parts, next)?,
                ),
            };
            if zonked == form {
                return Ok(term);
            }
            let made = cx.store_mut().add_form(zonked);
            add_like(cx, term, Term::Form(made))
        }
        Term::Match(id) => zonk_match(cx, depth, term, id, next),
        Term::Fix(id) => zonk_fix(cx, depth, term, id, next),
        // The goal of a decided hole is closed, so it is zonked under no
        // binder whatever depth the hole itself stands at.
        Term::Decided(id) => {
            let data = cx.store().decided(id).ok_or(CoreError::BadId)?;
            let goal = zonk_at(cx, Lvl(0), data.goal, next)?;
            // The hypotheses are part of what the term holds, as the goal is:
            // one may have been written before an unknown in it was solved.
            let under = decided_binders(cx, data.goal, data.hypotheses);
            let hypotheses = zonk_terms_at(cx, under, data.hypotheses, next)?;
            if goal == data.goal && hypotheses == data.hypotheses {
                return Ok(term);
            }
            let made = cx.store_mut().add_decided(DecidedData {
                goal,
                hypotheses,
                certificate: data.certificate,
            });
            add_like(cx, term, Term::Decided(made))
        }
    }
}

/// The same for a telescope that stands under `depth` variables: the type of
/// binder `i` is read under `depth + i` binders, and so is its default.
/// Everything else of a binder is kept, and the same id comes back when no
/// binder changed.
pub fn zonk_telescope(
    cx: &mut Cx,
    depth: Lvl,
    telescope: TelescopeId,
) -> Result<TelescopeId, CoreError> {
    zonk_telescope_at(cx, depth, telescope, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn zonk_telescope_at(
    cx: &mut Cx,
    depth: Lvl,
    telescope: TelescopeId,
    rec: u32,
) -> Result<TelescopeId, CoreError> {
    let written = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut binders = Vec::with_capacity(written.len());
    let mut changed = false;
    let mut level = depth;
    for binder in &written {
        let ty = zonk_at(cx, level, binder.ty, rec)?;
        let default = match binder.default {
            Some(default) => Some(zonk_at(cx, level, default, rec)?),
            None => None,
        };
        let twin_of = zonk_twin(cx, level, binder.twin_of, rec)?;
        changed |= ty != binder.ty || default != binder.default || twin_of != binder.twin_of;
        binders.push(Binder {
            ty,
            default,
            twin_of,
            ..*binder
        });
        level = one_more(level);
    }
    if !changed {
        return Ok(telescope);
    }
    Ok(cx.store_mut().add_telescope(&binders))
}

/// The same for a place that stands under `depth` variables: only the index
/// of an array cell holds a term. The same id comes back when nothing
/// changed.
pub fn zonk_place_at(cx: &mut Cx, depth: Lvl, id: PlaceId, rec: u32) -> Result<PlaceId, CoreError> {
    let place = cx.store().place(id).ok_or(CoreError::BadId)?;
    let zonked = zonk_place_parts(cx, depth, place, rec)?;
    if zonked == place {
        return Ok(id);
    }
    Ok(cx.store_mut().add_place(zonked))
}

/// The parts of a place, zonked.
fn zonk_place_parts(cx: &mut Cx, depth: Lvl, place: Place, rec: u32) -> Result<Place, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    Ok(match place {
        Place::Cell(_) | Place::Abstract(_) | Place::Static => place,
        Place::Term(term) => Place::Term(zonk_at(cx, depth, term, next)?),
        Place::Val(inner) => Place::Val(zonk_place_at(cx, depth, inner, next)?),
        Place::Proj(inner, field, name) => {
            Place::Proj(zonk_place_at(cx, depth, inner, next)?, field, name)
        }
        Place::Index(inner, index) => Place::Index(
            zonk_place_at(cx, depth, inner, next)?,
            zonk_at(cx, depth, index, next)?,
        ),
    })
}

/// The place a twin is the content of, zonked.
fn zonk_twin(
    cx: &mut Cx,
    depth: Lvl,
    twin_of: Option<Place>,
    rec: u32,
) -> Result<Option<Place>, CoreError> {
    match twin_of {
        Some(place) => Ok(Some(zonk_place_parts(cx, depth, place, rec)?)),
        None => Ok(None),
    }
}

/// How many binders the hypotheses of a decided hole stand under: the locals
/// its goal is closed over, which are the binders of the goal when there is a
/// hypothesis at all, since a hypothesis is a local or is read off one.
fn decided_binders(cx: &Cx, goal: TermId, hypotheses: Range<TermId>) -> Lvl {
    if hypotheses.is_empty() {
        return Lvl(0);
    }
    match cx.store().term(goal) {
        Some(Term::Pi(telescope, _, _)) => Lvl(cx.store().telescope_len(telescope)),
        _ => Lvl(0),
    }
}

/// The same for a list of terms that all stand under `depth` variables: the
/// result indices of a constructor are one. The same range comes back when no
/// term changed.
pub fn zonk_terms(
    cx: &mut Cx,
    depth: Lvl,
    terms: Range<TermId>,
) -> Result<Range<TermId>, CoreError> {
    zonk_terms_at(cx, depth, terms, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn zonk_terms_at(
    cx: &mut Cx,
    depth: Lvl,
    terms: Range<TermId>,
    rec: u32,
) -> Result<Range<TermId>, CoreError> {
    let written = cx.store().terms(terms).to_vec();
    // A range the store does not hold gives an empty slice, which would drop
    // every term of it in silence.
    if count(written.len()) != terms.len() {
        return Err(CoreError::BadId);
    }
    let mut out = Vec::with_capacity(written.len());
    let mut changed = false;
    for &term in &written {
        let zonked = zonk_at(cx, depth, term, rec)?;
        changed |= zonked != term;
        out.push(zonked);
    }
    if !changed {
        return Ok(terms);
    }
    Ok(cx.store_mut().add_terms(&out))
}

/// Replaces every solved metavariable in what a type former stores: its
/// parameters, its indices, and the fields and the result indices of each of
/// its constructors. The elaborator runs it at the end of a `type` definition,
/// as it writes back the zonked type of a global.
///
/// The parameters stand under nothing, the indices under the parameters, the
/// fields of a constructor under the parameters, and its result indices under
/// the parameters and the fields. Only what changed is written back.
pub fn zonk_type_con(cx: &mut Cx, id: TypeConId) -> Result<(), CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let (params, indices) = (decl.params, decl.indices);
    let ctors = decl.ctors.clone();
    let zonked_params = zonk_telescope(cx, Lvl(0), params)?;
    let under_params = under_telescope(cx, Lvl(0), params);
    let zonked_indices = zonk_telescope(cx, under_params, indices)?;
    if zonked_params != params || zonked_indices != indices {
        same_count(cx, params, zonked_params)?;
        same_count(cx, indices, zonked_indices)?;
        cx.signature_mut()
            .set_type_con_telescopes(id, zonked_params, zonked_indices)?;
    }
    for ctor in ctors {
        zonk_ctor(cx, ctor, under_params)?;
    }
    Ok(())
}

/// The fields and the result indices of one constructor, under the parameters
/// of its type.
fn zonk_ctor(cx: &mut Cx, id: CtorId, under_params: Lvl) -> Result<(), CoreError> {
    let decl = cx.signature().ctor(id).ok_or(CoreError::BadId)?;
    let (fields, result_indices) = (decl.fields, decl.result_indices);
    let zonked_fields = zonk_telescope(cx, under_params, fields)?;
    let under_fields = under_telescope(cx, under_params, fields);
    let zonked_indices = zonk_terms(cx, under_fields, result_indices)?;
    if zonked_fields == fields && zonked_indices == result_indices {
        return Ok(());
    }
    same_count(cx, fields, zonked_fields)?;
    cx.signature_mut()
        .set_ctor_telescopes(id, zonked_fields, zonked_indices)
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
        // The hypotheses stand under the fields, and the body under both.
        let under_fields = Lvl(depth.0.saturating_add(fields));
        let hypotheses = zonk_telescope_at(cx, under_fields, branch.hypotheses, rec)?;
        let under = under_telescope(cx, under_fields, branch.hypotheses);
        let body = zonk_at(cx, under, branch.body, rec)?;
        branches_changed |= body != branch.body || hypotheses != branch.hypotheses;
        branches.push(BranchData {
            hypotheses,
            body,
            ..*branch
        });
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
/// its body is, after the binders.
fn zonk_fix(
    cx: &mut Cx,
    depth: Lvl,
    term: TermId,
    id: FixId,
    rec: u32,
) -> Result<TermId, CoreError> {
    let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
    let telescope = zonk_telescope_at(cx, depth, data.telescope, rec)?;
    let under = under_telescope(cx, depth, data.telescope);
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

/// The depth under every binder of a telescope. A telescope the store does not
/// hold has no binder; the walk that reads it answers `BadId` first.
fn under_telescope(cx: &Cx, depth: Lvl, telescope: TelescopeId) -> Lvl {
    Lvl(depth.0.saturating_add(cx.store().telescope_len(telescope)))
}

/// Says that a zonked telescope binds as many names as the one it came from.
/// `Signature` cannot read the store, so the count is checked here, where both
/// are at hand, before a declaration is written back.
fn same_count(cx: &Cx, old: TelescopeId, new: TelescopeId) -> Result<(), CoreError> {
    if cx.store().telescope_len(old) == cx.store().telescope_len(new) {
        return Ok(());
    }
    Err(CoreError::Malformed)
}

/// The solution of a meta node, applied to the arguments the node gives it:
/// the node is evaluated under a fresh variable for each binder it stands
/// under, and written back out with no glued call unfolded and no solved
/// unknown left in it.
fn solution_of(cx: &mut Cx, depth: Lvl, node: TermId, rec: u32) -> Result<TermId, CoreError> {
    let env = fresh_env(depth);
    let value = eval_at(cx, &env, node, rec)?;
    let written = quote_at(cx, depth, &value, QuoteMode::Folded, rec)?;
    // A solution may hold a decided hole whose goal was written before an
    // unknown in it was solved, and quoting writes that hole as it stands.
    // So what was written is read again: a solved unknown is replaced
    // wherever it stands, inside a solution too.
    zonk_at(cx, depth, written, rec.saturating_add(1))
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
            // wrong number of binders.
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
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Integer(..)
        | Term::Str(_) => None,
        // A solved meta stands for its solution, so what counts is what the
        // solution still leaves open.
        Term::Meta(meta) => match cx.metas().lookup(meta) {
            Some(solution) => unsolved_in_value(cx, solution, next),
            None => Some(meta),
        },
        Term::App(fun, args) => unsolved_in_term(cx, fun, next)
            .or_else(|| unsolved_in_terms(cx, cx.store().terms(args), next)),
        Term::Pi(telescope, body, _) | Term::Lam(telescope, body) => {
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
        Term::Place(place) => unsolved_in_place(cx, place, next),
        // The goal of a decided hole is part of the term: a goal with an
        // unknown left in it is a hole nothing settled.
        Term::Decided(id) => {
            let data = cx.store().decided(id)?;
            unsolved_in_term(cx, data.goal, next)
                .or_else(|| unsolved_in_terms(cx, cx.store().terms(data.hypotheses), next))
        }
        Term::Match(id) => {
            let data = cx.store().match_data(id)?;
            let branches = cx.store().branches(data.branches);
            unsolved_in_term(cx, data.scrutinee, next)
                .or_else(|| unsolved_in_term(cx, data.motive, next))
                .or_else(|| {
                    branches.iter().find_map(|branch| {
                        unsolved_in_telescope(cx, branch.hypotheses, next)
                            .or_else(|| unsolved_in_term(cx, branch.body, next))
                    })
                })
                .or_else(|| {
                    data.default
                        .and_then(|body| unsolved_in_term(cx, body, next))
                })
        }
        Term::Fix(id) => unsolved_in_fix(cx, id, next),
        Term::Array(elem, len) => {
            unsolved_in_term(cx, elem, next).or_else(|| unsolved_in_term(cx, len, next))
        }
        Term::Ref(ty, place) | Term::Mut(ty, place) => {
            unsolved_in_term(cx, ty, next).or_else(|| unsolved_in_place(cx, place, next))
        }
        Term::Lend(_, place) | Term::Read(place) | Term::Val(place) => {
            unsolved_in_place(cx, place, next)
        }
        Term::Write(place, value) => {
            unsolved_in_place(cx, place, next).or_else(|| unsolved_in_term(cx, value, next))
        }
        Term::List(elem, items) => unsolved_in_term(cx, elem, next)
            .or_else(|| unsolved_in_terms(cx, cx.store().terms(items), next)),
        Term::Repeat(elem, item, count) => unsolved_in_term(cx, elem, next)
            .or_else(|| unsolved_in_term(cx, item, next))
            .or_else(|| unsolved_in_term(cx, count, next)),
        Term::Const(written, value) => {
            unsolved_in_term(cx, written, next).or_else(|| unsolved_in_term(cx, value, next))
        }
        Term::Form(id) => {
            let parts = cx.store().form_parts(cx.store().form(id)?);
            unsolved_in_terms(cx, &parts, next)
        }
    }
}

/// The first unsolved meta of a place: only an index holds a term.
fn unsolved_in_place(cx: &Cx, id: PlaceId, rec: u32) -> Option<MetaId> {
    if rec >= MAX_DEPTH {
        return None;
    }
    let next = rec.saturating_add(1);
    match cx.store().place(id)? {
        Place::Cell(_) | Place::Abstract(_) | Place::Static => None,
        Place::Term(term) => unsolved_in_term(cx, term, next),
        Place::Val(inner) | Place::Proj(inner, ..) => unsolved_in_place(cx, inner, next),
        Place::Index(inner, index) => {
            unsolved_in_place(cx, inner, next).or_else(|| unsolved_in_term(cx, index, next))
        }
    }
}

/// The first unsolved meta of a list of terms.
fn unsolved_in_terms(cx: &Cx, terms: &[TermId], rec: u32) -> Option<MetaId> {
    terms
        .iter()
        .find_map(|&term| unsolved_in_term(cx, term, rec))
}

/// The first unsolved meta in the types and the defaults of a telescope's
/// binders.
fn unsolved_in_telescope(cx: &Cx, id: TelescopeId, rec: u32) -> Option<MetaId> {
    cx.store().telescope(id)?.iter().find_map(|binder| {
        unsolved_in_term(cx, binder.ty, rec).or_else(|| {
            binder
                .default
                .and_then(|default| unsolved_in_term(cx, default, rec))
        })
    })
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
                Head::Bound(_, env) => unsolved_in_env(cx, env, next),
                // The goal is a term of this store, and `zonk` goes into it,
                // so what is left open there is left open here.
                Head::Decided(id) => cx.store().decided(*id).and_then(|data| {
                    unsolved_in_term(cx, data.goal, next)
                        .or_else(|| unsolved_in_terms(cx, cx.store().terms(data.hypotheses), next))
                }),
                Head::Memory(stuck) => unsolved_in_values(cx, &stuck.values(), next),
                Head::Form(form) => unsolved_in_values(cx, &form.values(), next),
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
        Value::Sort(..) | Value::Nat(_) | Value::U64(_) | Value::Integer(..) | Value::Str(_) => {
            None
        }
        Value::Pi(closure, _) | Value::Lam(closure) | Value::TupleTy(closure, _) => {
            unsolved_in_closure(cx, closure, next)
        }
        Value::Tuple(_, fields) => unsolved_in_values(cx, fields, next),
        Value::Place(place) => unsolved_in_values(cx, &place.values(), next),
        Value::TypeCon(_, args) | Value::Ctor(_, args) => unsolved_in_values(cx, args, next),
        Value::Array(parts) => unsolved_in_values(cx, &[parts.0.clone(), parts.1.clone()], next),
        Value::Lent(_, parts) => unsolved_in_value(cx, &parts.0, next)
            .or_else(|| unsolved_in_values(cx, &parts.1.values(), next)),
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
                    branches.iter().find_map(|branch| {
                        unsolved_in_telescope(cx, branch.hypotheses, rec)
                            .or_else(|| unsolved_in_term(cx, branch.body, rec))
                    })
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
    fn a_declaration_or_a_list_that_is_not_there_is_an_error() {
        let mut cx = Cx::default();
        assert_eq!(
            zonk_type_con(&mut cx, TypeConId::new(0)).err(),
            Some(CoreError::BadId)
        );
        assert_eq!(
            zonk_telescope(&mut cx, Lvl(0), TelescopeId::new(0)).err(),
            Some(CoreError::BadId)
        );
        // A range that points past the store would drop every term of it.
        assert_eq!(
            zonk_terms(&mut cx, Lvl(0), Range::new(3, 2)).err(),
            Some(CoreError::BadId)
        );
        // The empty range is a list of nothing and not a bad one.
        assert_eq!(
            zonk_terms(&mut cx, Lvl(0), Range::empty()),
            Ok(Range::empty())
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
