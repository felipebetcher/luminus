//! Replacing solved metavariables in a term, and nothing else.
//!
//! `zonk` copies a term with every solved meta replaced by its solution and
//! changes nothing else: a `Let` stays a `Let`, a call stays a call, a `Match`
//! keeps its branches, a `Fix` its kind and its unfolding, and every node keeps
//! the origin it had. Evaluating and quoting a whole body would inline every
//! `Let` and run every `match` whose scrutinee is known, and the body is what
//! gets compiled, so nothing but a meta node is evaluated here.
//!
//! A meta node is a `Meta(m)`, a `MetaIn(m, scope)`, or a call headed by
//! one, whose meta is solved. `Meta(m)` stands where the levels of its scope
//! are its own, so it is its solution quoted where it stands. The others are
//! evaluated under a fresh variable for each binder they stand under and
//! quoted back in `Folded` mode, which is what gives the solution its scope
//! and its arguments. A solved meta inside that solution comes out solved
//! too, because quoting writes a solved meta as its solution. An unsolved
//! meta stays as it is, with its arguments zonked.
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

use crate::children::{Child, each_child, map_children};
use crate::count;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at};
use crate::ids::{CtorId, DecidedId, FixId, IdSet, Lvl, MetaId, TelescopeId, TermId, TypeConId};
use crate::quote::{QuoteMode, quote_at};
use crate::store::StoreStamp;
use crate::term::{Binder, DecidedData, Form, Range, Term};
use crate::value::{Closure, Elim, Env, FormValue, Head, Spine, UnfoldHead, Value};

/// A copy of `term`, which stands under `depth` variables, with every solved
/// metavariable replaced by its solution and nothing else changed.
///
/// # Cost
///
/// One [`zonk_at`] from the root: walks the whole of `term` as a tree on every
/// call, even when no meta is solved in it, and a node shared in the store is
/// walked once per place it is read from. The only memo is the one on a decided
/// hole, which keeps its zonked form for as long as the metas do not change.
/// The elaborator calls it once per definition it settles and once per
/// hypothesis a hole reads, so a definition is walked again for each of them.
///
/// # Called by
///
/// `lus_elab::top::zonked`, `lus_elab::constant::settle_one`,
/// `lus_elab::inductive::type_body`, `lus_elab::holes::Decide::solved_proof`,
/// `lus_elab::function::infer_function_of_class`.
pub fn zonk<'r>(cx: &mut Cx<'r>, depth: Lvl, term: TermId) -> Result<TermId, CoreError> {
    zonk_at(cx, depth, term, 0)
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// Walks the whole of `term` once as a tree, through [`map_children`]: no memo
/// table, so a shared node is read once per place. Nodes with no solved meta
/// in them add nothing to the store and come back as the same id. At each
/// solved meta node, or call headed by one, it does three things: it reads
/// the node under fresh variables, a meta alone through the environment its
/// scope keeps for that ([`crate::meta::MetaStore::open_env`]) and a call
/// with [`eval_at`] under the environment of fresh variables of `depth`, made
/// once per depth; it runs [`quote_at`] on the value in `Folded` mode, which
/// quotes the whole solution; then it zonks what that wrote, once more. So a
/// solved meta alone costs the size of its solution at each place it
/// occurs, and a call headed by one that plus the levels its scope keeps. A decided hole is zonked once for each state of the
/// metas, through the memo of the store.
///
/// # Invariants
///
/// `depth` is the number of variables `term` stands under, and `rec` counts
/// the nesting so far: past [`MAX_DEPTH`] it is `TooDeep`. Never changes a
/// node that holds no solved meta.
///
/// # Called by
///
/// [`zonk`], [`zonk_telescope_at`], [`zonk_terms_at`], [`solution_of`],
/// [`zonk_decided`].
pub fn zonk_at<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    term: TermId,
    rec: u32,
) -> Result<TermId, CoreError> {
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
        | Term::Integer(..)
        | Term::Str(_) => Ok(term),
        Term::Meta(meta) | Term::MetaIn(meta, _) if cx.metas().is_solved(meta) => {
            solution_of(cx, depth, term, rec)
        }
        // The solution is applied to the arguments by evaluating the call
        // itself, so a solved meta at the head takes the whole node.
        Term::App(fun, _)
            if matches!(cx.store().term(fun),
                Some(Term::Meta(meta) | Term::MetaIn(meta, _)) if cx.metas().is_solved(meta)) =>
        {
            solution_of(cx, depth, term, rec)
        }
        // The goal of a decided hole is closed, so it is zonked under no
        // binder whatever depth the hole itself stands at.
        Term::Decided(id) => {
            let changes = cx.metas().changes();
            let made = match cx.store().zonked(id, changes) {
                Some(made) => made,
                None => {
                    let made = zonk_decided(cx, id, next)?;
                    cx.store_mut().note_zonked(id, changes, made);
                    made
                }
            };
            if made == id {
                return Ok(term);
            }
            add_like(cx, term, Term::Decided(made))
        }
        _ => {
            let mut one = |cx: &mut Cx<'r>, child: Child| {
                let under = Lvl(depth.0.saturating_add(child.binders));
                zonk_at(cx, under, child.term, next)
            };
            match map_children(cx, node, &mut one)? {
                Some(made) => add_like(cx, term, made),
                None => Ok(term),
            }
        }
    }
}

/// The decided hole `id` with its goal and its hypotheses zonked, or `id`
/// itself when neither changes.
fn zonk_decided<'r>(cx: &mut Cx<'r>, id: DecidedId, rec: u32) -> Result<DecidedId, CoreError> {
    let data = cx.store().decided(id).ok_or(CoreError::BadId)?;
    let goal = zonk_at(cx, Lvl(0), data.goal, rec)?;
    // The hypotheses are part of what the term holds, as the goal is: one
    // may have been written before an unknown in it was solved.
    let under = decided_binders(cx, data.goal, data.hypotheses);
    let hypotheses = zonk_terms_at(cx, under, data.hypotheses, rec)?;
    // So is a proof the checker wrote: it stands under the binders of the
    // goal, the locals and then the parameters.
    let mut certificate = data.certificate;
    if let Some(at) = data.certificate
        && let Some(crate::store::Evidence::Term(proof)) = cx.store().evidence(at).cloned()
    {
        let zonked = zonk_at(cx, proof_binders(cx, data.goal), proof, rec)?;
        if zonked != proof {
            let evidence = crate::store::Evidence::Term(zonked);
            certificate = Some(cx.store_mut().add_evidence(evidence));
        }
    }
    if goal == data.goal && hypotheses == data.hypotheses && certificate == data.certificate {
        return Ok(id);
    }
    Ok(cx.store_mut().add_decided(DecidedData {
        goal,
        hypotheses,
        certificate,
    }))
}

/// The same for a telescope that stands under `depth` variables: the type of
/// binder `i` is read under `depth + i` binders, and so is its default.
/// Everything else of a binder is kept, and the same id comes back when no
/// binder changed.
///
/// # Cost
///
/// One [`zonk_telescope_at`]: clones the binders once and calls [`zonk_at`]
/// once for the type of each binder and once for each default, each walking
/// that term whole. Adds a telescope to the store only when a binder changed.
///
/// # Called by
///
/// [`zonk_type_con`], [`zonk_ctor`].
pub fn zonk_telescope<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    telescope: TelescopeId,
) -> Result<TelescopeId, CoreError> {
    zonk_telescope_at(cx, depth, telescope, 0)
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// Clones the vector of binders, then one [`zonk_at`] per binder type and per
/// default, each a walk of that whole term. Linear in the total size of the
/// types and defaults of the telescope. Adds a telescope only when a binder
/// changed.
///
/// # Called by
///
/// [`zonk_telescope`].
pub fn zonk_telescope_at<'r>(
    cx: &mut Cx<'r>,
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
        changed |= ty != binder.ty || default != binder.default;
        binders.push(Binder {
            ty,
            default,
            ..*binder
        });
        level = one_more(level);
    }
    if !changed {
        return Ok(telescope);
    }
    Ok(cx.store_mut().add_telescope(&binders))
}

/// How many binders the hypotheses of a decided hole stand under: the locals
/// its goal is closed over, which are the binders of the goal when there is a
/// hypothesis at all, since a hypothesis is a local or is read off one.
fn decided_binders<'r>(cx: &Cx<'r>, goal: TermId, hypotheses: Range<TermId>) -> Lvl {
    if hypotheses.is_empty() {
        return Lvl(0);
    }
    match cx.store().term(goal) {
        Some(Term::Pi(telescope, _, _)) => Lvl(cx.store().telescope_len(telescope)),
        _ => Lvl(0),
    }
}

/// How many binders a proof of a decided hole may stand under: every binder
/// of the goal, the locals and the parameters of a goal of function type.
fn proof_binders<'r>(cx: &Cx<'r>, goal: TermId) -> Lvl {
    let mut count = 0u32;
    let mut at = goal;
    while let Some(Term::Pi(telescope, body, _)) = cx.store().term(at) {
        count = count.saturating_add(cx.store().telescope_len(telescope));
        at = body;
    }
    Lvl(count)
}

/// The same for a list of terms that all stand under `depth` variables: the
/// result indices of a constructor are one. The same range comes back when no
/// term changed.
///
/// # Cost
///
/// One [`zonk_terms_at`]: a [`zonk_at`] per term of the range, each a walk of
/// that whole term, and a clone of the range into a vector. Adds a range to
/// the store only when some term changed.
///
/// # Called by
///
/// [`zonk_type_con`], [`zonk_ctor`].
pub fn zonk_terms<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    terms: Range<TermId>,
) -> Result<Range<TermId>, CoreError> {
    zonk_terms_at(cx, depth, terms, 0)
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// Clones the range into a vector and calls [`zonk_at`] once per term, each a
/// walk of that whole term. Linear in the total size of the terms.
///
/// # Called by
///
/// [`zonk_terms`], [`zonk_decided`].
pub fn zonk_terms_at<'r>(
    cx: &mut Cx<'r>,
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
///
/// # Cost
///
/// Zonks everything the declaration stores, once: [`zonk_telescope`] of the
/// parameters and of the indices, and for each constructor one of its fields
/// and one [`zonk_terms`] of its result indices. Every type in them is walked
/// whole, as [`zonk_at`] says. It writes back to the signature only what
/// changed.
///
/// # Called by
///
/// `lus_elab::top::zonk_new_types`.
pub fn zonk_type_con<'r>(cx: &mut Cx<'r>, id: TypeConId) -> Result<(), CoreError> {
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
fn zonk_ctor<'r>(cx: &mut Cx<'r>, id: CtorId, under_params: Lvl) -> Result<(), CoreError> {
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
///
/// # Cost
///
/// Walks `term` as a tree until it meets the first unsolved meta, so a term
/// with none is walked whole, and one with an early meta stops early. At a
/// solved meta it goes into the solution as a value, through closures and
/// their environments, with no table of what it has seen: a value shared by
/// many places is read once per place. A global on a head is not entered, and
/// nothing is added to the store. The elaborator asks it of a goal and again of
/// its body and of each binder type (`lus_elab::holes::Decide::not_fixed`), and
/// of every hypothesis a hole reads, so a goal is walked a few times per
/// attempt. A part found free of any meta, solved or not, is not walked
/// again while the store reads it the same ([`MetaFree`]): what is walked
/// again is the parts with a meta in them.
///
/// # Called by
///
/// `lus_elab::holes::Decide::not_fixed`, `lus_elab::holes::unknown_read`,
/// `lus_elab::constant::settle_now`, `lus_elab::top::define`,
/// `lus_elab::matching::written`.
pub fn has_unsolved_meta<'r>(cx: &Cx<'r>, term: TermId) -> Option<MetaId> {
    cx.meta_free().borrow_mut().refresh(cx);
    unsolved_in_term(cx, term, 0)
}

/// The terms whose walk for an unsolved meta met no meta at all, solved or
/// not, and stopped nowhere short. No solution changes what such a walk
/// finds, so the term is not walked again while the nodes it reaches are
/// the same.
///
/// # Invariants
///
/// Every term of `terms` is held at `stamp`, and the store stood at `stamp`
/// when it was entered: [`MetaFree::refresh`] empties the table when the
/// store no longer stands there, since a rewind may hand the id out again
/// and an overwrite changes what it reaches. A walk reads a store it does
/// not change, so every node it reached was held at `stamp` too, and a store
/// that stands at `stamp` reads them the same. `open` only goes up. While `again` is above zero no term is read off the
/// table: a check walks a term found here again.
#[derive(Default)]
pub(crate) struct MetaFree {
    stamp: Option<StoreStamp>,
    terms: IdSet<TermId>,
    /// How many times a walk met a meta or stopped short. A walk that
    /// leaves it as it was met neither.
    open: u64,
    /// How many checks that walk again are open.
    again: u32,
}

impl MetaFree {
    /// Brings the table up to the store as it stands: emptied when the store
    /// does not stand at the stamp, and stamped again.
    ///
    /// # Cost
    ///
    /// Constant, but for emptying the table, linear in what it holds.
    fn refresh<'r>(&mut self, cx: &Cx<'r>) {
        let store = cx.store();
        if !self.stamp.is_some_and(|stamp| store.stands(stamp)) {
            self.terms.clear();
        }
        self.stamp = Some(store.stamp());
    }

    /// Whether a walk of `term` is known to meet no meta, with the store as
    /// it stands.
    fn is_free<'r>(&self, cx: &Cx<'r>, term: TermId) -> bool {
        self.again == 0
            && self
                .stamp
                .is_some_and(|stamp| stamp.rewrites() == cx.store().rewrites())
            && self.terms.contains(&term)
    }
}

/// Whether the walk of `term`, read again with nothing read off the table,
/// finds no meta: what a term found in [`MetaFree`] stands for.
fn free_again<'r>(cx: &Cx<'r>, term: TermId, rec: u32) -> bool {
    cx.meta_free().borrow_mut().again += 1;
    let found = unsolved_in_node(cx, term, rec);
    cx.meta_free().borrow_mut().again -= 1;
    found.is_none()
}

/// Notes that a walk met a meta or stopped short.
fn note_open<'r>(cx: &Cx<'r>) {
    let mut free = cx.meta_free().borrow_mut();
    free.open = free.open.saturating_add(1);
}

/// The depth under every binder of a telescope. A telescope the store does not
/// hold has no binder; the walk that reads it answers `BadId` first.
fn under_telescope<'r>(cx: &Cx<'r>, depth: Lvl, telescope: TelescopeId) -> Lvl {
    Lvl(depth.0.saturating_add(cx.store().telescope_len(telescope)))
}

/// Says that a zonked telescope binds as many names as the one it came from.
/// `Signature` cannot read the store, so the count is checked here, where both
/// are at hand, before a declaration is written back.
fn same_count<'r>(cx: &Cx<'r>, old: TelescopeId, new: TelescopeId) -> Result<(), CoreError> {
    if cx.store().telescope_len(old) == cx.store().telescope_len(new) {
        return Ok(());
    }
    Err(CoreError::Malformed)
}

/// The solution of a meta node, applied to the arguments the node gives it:
/// the node is evaluated under a fresh variable for each binder it stands
/// under, and written back out with no glued call unfolded and no solved
/// unknown left in it.
fn solution_of<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    node: TermId,
    rec: u32,
) -> Result<TermId, CoreError> {
    let alone = match cx.store().term(node) {
        Some(Term::Meta(meta)) => read_open(cx, meta, rec)?,
        _ => None,
    };
    let value = match alone {
        Some(value) => value,
        None => {
            let env = cx.metas().fresh_env(cx.region(), depth);
            eval_at(cx, &env, node, rec)?
        }
    };
    let written = quote_at(cx, depth, &value, QuoteMode::Folded, rec)?;
    // A solution may hold a decided hole whose goal was written before an
    // unknown in it was solved, and quoting writes that hole as it stands.
    // So what was written is read again: a solved unknown is replaced
    // wherever it stands, inside a solution too.
    zonk_at(cx, depth, written, rec.saturating_add(1))
}

/// The value a solved meta read alone in its own scope stands for under
/// fresh variables, as [`eval_at`] gives it there, or `None` where the
/// store cannot tell it at once. Each level a solution may name is then
/// its variable, so a meta whose scope holds no transparent binding is its
/// solution as it was given; any other is the term of its solution read in
/// [`crate::meta::MetaStore::open_env`]. Neither reads one value per level
/// of the scope, as the reading of [`eval_at`] under fresh variables does,
/// so a definition's metas are written back in the size of their solutions
/// and not in that times the depth of the body.
fn read_open<'r>(cx: &Cx<'r>, meta: MetaId, rec: u32) -> Result<Option<Value<'r>>, CoreError> {
    let metas = cx.metas();
    let (Some(depth), Some(term)) = (
        metas.scope(meta).map(|scope| scope.depth),
        metas.solution_term(meta),
    ) else {
        return Ok(None);
    };
    if metas.reads_own_scope(meta, &metas.fresh_env(cx.region(), depth)) {
        return match metas.lookup(meta) {
            Some(value) => Ok(Some(*value)),
            // A meta of a definition left behind kept its solution as a term
            // only, which its own variables read as the value was written.
            None => Ok(Some(eval_at(
                cx,
                &metas.fresh_env(cx.region(), depth),
                term,
                rec,
            )?)),
        };
    }
    match metas.open_env(cx.region(), meta) {
        Some(env) => Ok(Some(eval_at(cx, &env, term, rec)?)),
        None => Ok(None),
    }
}

/// Adds a node in the place of another one, with the origin that one had. A
/// zonked term stands where the term it was copied from stood.
fn add_like<'r>(cx: &mut Cx<'r>, old: TermId, node: Term) -> Result<TermId, CoreError> {
    let origin = cx.store().origin(old).ok_or(CoreError::BadId)?;
    Ok(cx.store_mut().add(node, origin))
}

/// One binder more.
fn one_more(depth: Lvl) -> Lvl {
    Lvl(depth.0.saturating_add(1))
}

// ---- looking for an unsolved meta ------------------------------------------

/// The first unsolved meta of a term, in the order the term is written. A term
/// nested past `MAX_DEPTH` gives `None`: `zonk` reports `TooDeep` on it first.
fn unsolved_in_term<'r>(cx: &Cx<'r>, term: TermId, rec: u32) -> Option<MetaId> {
    if rec >= MAX_DEPTH {
        note_open(cx);
        return None;
    }
    if cx.meta_free().borrow().is_free(cx, term) {
        debug_assert!(
            free_again(cx, term, rec),
            "a term found free of metas holds an unsolved one"
        );
        return None;
    }
    let open = cx.meta_free().borrow().open;
    let found = unsolved_in_node(cx, term, rec);
    let mut free = cx.meta_free().borrow_mut();
    if found.is_none()
        && free.open == open
        && free
            .stamp
            .is_some_and(|stamp| stamp.rewrites() == cx.store().rewrites() && stamp.holds(term))
    {
        free.terms.insert(term);
    }
    found
}

/// [`unsolved_in_term`] of the node under `term`, read again.
fn unsolved_in_node<'r>(cx: &Cx<'r>, term: TermId, rec: u32) -> Option<MetaId> {
    let next = rec.saturating_add(1);
    let Some(node) = cx.store().term(term) else {
        note_open(cx);
        return None;
    };
    if matches!(node, Term::Meta(_) | Term::MetaIn(..)) {
        note_open(cx);
    }
    match node {
        // A solved meta stands for its solution, so what counts is what the
        // solution still leaves open.
        Term::Meta(meta) => match cx.metas().lookup(meta) {
            Some(solution) => unsolved_in_value(cx, solution, next),
            // A meta of a definition left behind: its solution as a term.
            None => match cx.metas().solution_term(meta) {
                Some(solution) => unsolved_in_term(cx, solution, next),
                None => Some(meta),
            },
        },
        Term::MetaIn(meta, args) => match cx.metas().lookup(meta) {
            Some(solution) => unsolved_in_value(cx, solution, next)
                .or_else(|| unsolved_in_terms(cx, cx.store().terms(args), next)),
            None => match cx.metas().solution_term(meta) {
                Some(solution) => unsolved_in_term(cx, solution, next)
                    .or_else(|| unsolved_in_terms(cx, cx.store().terms(args), next)),
                None => Some(meta),
            },
        },
        // The goal of a decided hole is part of the term: a goal with an
        // unknown left in it is a hole nothing settled.
        Term::Decided(id) => {
            let data = cx.store().decided(id)?;
            let proof = match data.certificate.and_then(|id| cx.store().evidence(id)) {
                Some(crate::store::Evidence::Term(proof)) => Some(*proof),
                _ => None,
            };
            unsolved_in_term(cx, data.goal, next)
                .or_else(|| unsolved_in_terms(cx, cx.store().terms(data.hypotheses), next))
                .or_else(|| proof.and_then(|proof| unsolved_in_term(cx, proof, next)))
        }
        // The proof a list carries of its length is erased, and is decided
        // with the holes of the definition: what is open is the list.
        Term::Form(id) if let Some(Form::Sized(list, _)) = cx.store().form(id) => {
            unsolved_in_term(cx, list, next)
        }
        _ => {
            let mut found = None;
            let walked = each_child(cx.store(), cx.signature(), node, &mut |child| {
                if found.is_none() {
                    found = unsolved_in_term(cx, child.term, next);
                }
            });
            if walked.is_err() {
                note_open(cx);
                return None;
            }
            found
        }
    }
}

/// The first unsolved meta of a list of terms.
fn unsolved_in_terms<'r>(cx: &Cx<'r>, terms: &[TermId], rec: u32) -> Option<MetaId> {
    terms
        .iter()
        .find_map(|&term| unsolved_in_term(cx, term, rec))
}

/// The first unsolved meta in the types and the defaults of a telescope's
/// binders.
fn unsolved_in_telescope<'r>(cx: &Cx<'r>, id: TelescopeId, rec: u32) -> Option<MetaId> {
    cx.store().telescope(id)?.iter().find_map(|binder| {
        unsolved_in_term(cx, binder.ty, rec).or_else(|| {
            binder
                .default
                .and_then(|default| unsolved_in_term(cx, default, rec))
        })
    })
}

/// The first unsolved meta in the parts of a local function.
fn unsolved_in_fix<'r>(cx: &Cx<'r>, id: FixId, rec: u32) -> Option<MetaId> {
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
fn unsolved_in_value<'r>(cx: &Cx<'r>, value: &Value<'r>, rec: u32) -> Option<MetaId> {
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
                Head::Form(form) => match &**form {
                    FormValue::Sized(list, _) => unsolved_in_value(cx, list, next),
                    _ => unsolved_in_values(cx, &form.values(), next),
                },
            };
            inside.or_else(|| unsolved_in_spine(cx, spine, next))
        }
        Value::Flex(meta, spine) => match cx.metas().lookup(*meta) {
            Some(solution) => {
                unsolved_in_value(cx, solution, next).or_else(|| unsolved_in_spine(cx, spine, next))
            }
            // A meta of a definition left behind: its solution as a term.
            None => match cx.metas().solution_term(*meta) {
                Some(solution) => unsolved_in_term(cx, solution, next)
                    .or_else(|| unsolved_in_spine(cx, spine, next)),
                None => Some(*meta),
            },
        },
        Value::Unfold(head, spine, work) => {
            let inside = match head {
                UnfoldHead::Global(_) => None,
                UnfoldHead::Fix(id, env) => unsolved_in_closed_fix(cx, *id, env, next),
                UnfoldHead::Local(level) => crate::eval::local_value(cx, *level, work, next)
                    .ok()
                    .and_then(|value| unsolved_in_value(cx, &value, next)),
            };
            inside.or_else(|| unsolved_in_spine(cx, spine, next))
        }
        Value::Sort(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_) => None,
        Value::Pi(closure, _) | Value::Lam(closure) | Value::TupleTy(closure, _) => {
            unsolved_in_closure(cx, closure, next)
        }
        Value::Tuple(_, fields) => unsolved_in_values(cx, fields, next),
        Value::TypeCon(_, args) | Value::Ctor(_, args) => unsolved_in_values(cx, args, next),
        Value::Array(parts) => unsolved_in_values(cx, &[parts.0, parts.1], next),
    }
}

/// The first unsolved meta of a list of values.
fn unsolved_in_values<'r>(cx: &Cx<'r>, values: &[Value<'r>], rec: u32) -> Option<MetaId> {
    values
        .iter()
        .find_map(|value| unsolved_in_value(cx, value, rec))
}

/// The first unsolved meta of a closure: the terms it points at, and the values
/// its free variables stand for.
fn unsolved_in_closure<'r>(cx: &Cx<'r>, closure: &Closure<'r>, rec: u32) -> Option<MetaId> {
    unsolved_in_telescope(cx, closure.telescope, rec)
        .or_else(|| unsolved_in_term(cx, closure.body, rec))
        .or_else(|| unsolved_in_env(cx, &closure.env, rec))
}

/// The same for a local function that a value carries with the environment it
/// was made in.
fn unsolved_in_closed_fix<'r>(cx: &Cx<'r>, id: FixId, env: &Env<'r>, rec: u32) -> Option<MetaId> {
    unsolved_in_fix(cx, id, rec).or_else(|| unsolved_in_env(cx, env, rec))
}

/// The first unsolved meta in what an environment holds, innermost first.
fn unsolved_in_env<'r>(cx: &Cx<'r>, env: &Env<'r>, rec: u32) -> Option<MetaId> {
    (0..env.len())
        .filter_map(|index| env.lookup(crate::ids::Ix(index)))
        .find_map(|value| unsolved_in_value(cx, value, rec))
}

/// The first unsolved meta in the eliminations that wait on a stuck value.
fn unsolved_in_spine<'r>(cx: &Cx<'r>, spine: &Spine<'r>, rec: u32) -> Option<MetaId> {
    spine.iter().find_map(|elim| match elim {
        Elim::App(args) | Elim::Scope(args) => unsolved_in_values(cx, args, rec),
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
                .or_else(|| {
                    data.place.and_then(|place| {
                        unsolved_in_term(cx, place.at, rec)
                            .or_else(|| unsolved_in_term(cx, place.access, rec))
                    })
                })
                .or_else(|| unsolved_in_env(cx, env, rec))
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Origin;
    use crate::integer::IntegerType;

    #[test]
    fn a_term_the_store_does_not_hold_is_an_error_and_not_a_panic() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        assert_eq!(
            zonk(&mut cx, Lvl(0), TermId::new(0)).err(),
            Some(CoreError::BadId)
        );
        assert_eq!(has_unsolved_meta(&cx, TermId::new(0)), None);
    }

    #[test]
    fn zonking_stops_at_the_depth_limit() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        let term = cx
            .store_mut()
            .add(Term::Integer(IntegerType::U64, 1), Origin::CHECKER);
        assert_eq!(
            zonk_at(&mut cx, Lvl(0), term, MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
    }

    #[test]
    fn a_declaration_or_a_list_that_is_not_there_is_an_error() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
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
}
