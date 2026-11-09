//! Globals polymorphic in their levels (`lang.md` 1.4).
//!
//! At the end of each statement [`close`] reads the scheme of the global it
//! made, from the levels and the constraints its elaboration added. A later
//! mention of a definition with a scheme writes an instance, one new level
//! for each own level, under the scheme: [`mention`]. A mention in the
//! statement that made the definition stands at its own levels, since the
//! scheme is read only once the statement ends.

use std::collections::BTreeSet;

use lus_core::instance::Skip;
use lus_core::value::{Env, Value};
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, LevelId, Origin, TermId, TypeConId};
use lus_term::level::Variance;
use lus_term::signature::GlobalKind;
use lus_term::term::{SortClass, Term};

use crate::ctx::Ctx;
use crate::error::Elab;
use crate::items::ItemRef;

/// How much of the run there was when a statement began: what it made is
/// what lies past these.
#[derive(Clone, Copy, Debug)]
pub struct Window {
    levels: u32,
    edges: u32,
    globals: u32,
    type_cons: u32,
}

impl Window {
    /// The run as it stands now.
    pub fn open(ctx: &Ctx<'_, '_>) -> Window {
        Window {
            levels: ctx.levels().level_count(),
            edges: ctx.levels().edge_count(),
            globals: ctx.cx().signature().global_count(),
            type_cons: ctx.cx().signature().type_con_count(),
        }
    }
}

/// The end of the statement that began at `window` and made `item`.
///
/// The types the checker wrote in the terms of every global the statement
/// made join the graph first, since the scheme reads them. Then the global
/// it made keeps its scheme, when the statement made it alone, with its
/// former if it is the name of a `type`, and each mention of it writes an
/// instance under the scheme (`lang.md` 1.4). What tells two mentions apart:
///
/// - of a definition with a body, the levels its body names outside a
///   proof, and each level of a lemma or of a name of the library the
///   checker knows;
/// - of an `external`, none;
/// - of the name of a `type`, the levels a field or a result of a
///   constructor names outside a proof.
///
/// # Cost
///
/// One pass of [`lus_core::check::written::check_group`] over the global,
/// one walk of its type and its body, and of the telescopes of its former,
/// and one [`lus_core::level::LevelGraph::read_through`] of the constraints
/// it added.
///
/// # Called by
///
/// `crate::top::attempts_short`.
pub fn close<'r>(ctx: &mut Ctx<'_, 'r>, item: ItemRef, window: Window) -> Elab<'r, ()> {
    // A reading starts a path read through at the lowest level, so it is
    // made before any reading.
    ctx.levels_mut().bottom();
    written_levels(ctx, item, window)?;
    freeze(ctx, window)?;
    let Some(global) = ctx.global_of_item(item) else {
        return Ok(());
    };
    let signature = ctx.cx().signature();
    let Some(decl) = signature.global(global).copied() else {
        return Ok(());
    };
    let former = ctx.type_of_item(item);
    if !made_alone(ctx, window, global, former) {
        return Ok(());
    }
    if decl.kind == GlobalKind::Extern || former.is_some() {
        match former {
            Some(id) => minimize_former(ctx, window, global, id)?,
            None => minimize_external(ctx, window, global)?,
        }
    }
    let store = ctx.cx().store();
    let signature = ctx.cx().signature();
    let Some(decl) = signature.global(global).copied() else {
        return Ok(());
    };
    let roots: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
    let (scheme, mention) = if decl.kind == GlobalKind::Extern || former.is_some() {
        // A `type`, its constructors and an `external` are mentioned at an
        // instance of every level of their statement, as a definition is;
        // the levels a field names are marked, since two mentions of a type
        // are one where those are one (`lang.md` 1.4).
        let mut roots = roots;
        // An `external` is one value at every level its mentions stand at:
        // no level of it tells two mentions apart.
        let mut kept = BTreeSet::new();
        if let Some(id) = former {
            let (outer, fields) = lus_core::instance::former_parts(store, signature, id)?;
            roots.extend(outer);
            roots.extend(fields.iter().copied());
            // A level a field names only in a proof is read by no value.
            kept =
                lus_core::instance::relevant_levels_of(store, signature, &fields, Skip::Proofs)?.0;
        }
        let scheme = read_global(ctx, window, global, (&roots, &[]), BTreeSet::new())?;
        let scheme = scheme.map(|mut scheme| {
            scheme.variance = scheme
                .levels
                .iter()
                .map(|level| told(kept.contains(level)))
                .collect();
            scheme
        });
        (scheme, true)
    } else {
        if decl.body().is_none() {
            return Ok(());
        }
        if decl.kind != GlobalKind::Def
            || signature.static_cell(global).is_some()
            || signature.static_of_access(global).is_some()
        {
            return Ok(());
        }
        // A name the library knows keeps the terms the checker reads it by.
        let decl = match signature.builtins().known_of(global) {
            None => minimize(ctx, window, global, decl)?.unwrap_or(decl),
            Some(_) => decl,
        };
        let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
        let roots: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
        // A level a decided hole names stays one at every mention: no rule
        // reads a proof, and a decided hole is read at no instance.
        let held = lus_core::instance::levels_of(store, signature, &roots, Skip::Nothing)?.1;
        if signature.builtins().known_of(global).is_none() || signature.is_lemma(global) {
            // A lemma never unfolds (`lang.md` 1.5), so a level only its body
            // names is no part of its instance: the scheme reads through it,
            // as Rocq keeps the universes of an opaque body private.
            let lemma = signature.is_lemma(global);
            let body: Vec<TermId> = match lemma {
                true => Vec::new(),
                false => decl.body().into_iter().collect(),
            };
            // Two mentions of a definition are one term where the levels its
            // body names outside a proof are one: elsewhere the two bodies
            // differ in no place a rule reads (`lang.md` 1.4). A lemma never
            // unfolds, so each of its levels tells two mentions apart.
            let read = match lemma {
                true => None,
                false => {
                    let body: Vec<TermId> = decl.body().into_iter().collect();
                    Some(
                        lus_core::instance::relevant_levels_of(
                            store,
                            signature,
                            &body,
                            Skip::Proofs,
                        )?
                        .0,
                    )
                }
            };
            let scheme = read_global(ctx, window, global, (&[decl.ty], &body), held)?;
            let scheme = scheme.map(|mut scheme| {
                scheme.variance = scheme
                    .levels
                    .iter()
                    .map(|level| {
                        told(
                            Some(*level) != scheme.mark
                                && read.as_ref().is_none_or(|read| read.contains(level)),
                        )
                    })
                    .collect();
                scheme
            });
            (scheme, false)
        } else {
            // A name the library knows that is no lemma is read by its terms,
            // so each of its levels but the mark tells two mentions apart. A
            // level only its body names is an inner level, as of any
            // definition.
            let body: Vec<TermId> = decl.body().into_iter().collect();
            let scheme = read_global(ctx, window, global, (&[decl.ty], &body), held)?;
            let scheme = scheme.map(|mut scheme| {
                scheme.variance = scheme
                    .levels
                    .iter()
                    .map(|level| told(Some(*level) != scheme.mark))
                    .collect();
                scheme
            });
            (scheme, false)
        }
    };
    let Some(scheme) = scheme else {
        return Ok(());
    };
    let signature = ctx.cx_mut().signature_mut();
    let context = signature.add_context(scheme);
    if let (Some(id), true) = (former, mention) {
        signature.set_former_context(id, global, context);
    }
    signature.set_context(global, context);
    Ok(())
}

/// The variance of a level that tells two mentions apart, or tells none.
fn told(apart: bool) -> Variance {
    match apart {
        true => Variance::Invariant,
        false => Variance::Irrelevant,
    }
}

/// The definition `global`, of declaration `decl`, with each level its
/// statement made named at the least it can be, as Rocq minimizes the
/// universes of a definition (`engine/univMinim.ml`), before the scheme is
/// read (`lang.md` 1.4):
///
/// - the levels of a cycle of `<=` are one level, named by a level made
///   before the statement where one is among them, else one its type names;
/// - a level no constraint bounds from above is the greatest of its bounds
///   from below, each raised by its steps, and the lowest level where
///   nothing bounds it. With cumulativity the least solution of a level
///   bounded only from below is the most general one, so nothing is lost. A
///   level that the type of a binder of its type names stays a level of its
///   own: lower, the definition would take fewer arguments;
/// - a level the terms name only where it tells no two mentions apart is
///   put at its least even where a constraint bounds it from above.
///
/// A level that no term names can always be raised, so it bounds nothing
/// from above; the bounds from below are read through the levels no term
/// names. Each level named anew is made equal to its new name in the graph,
/// so the terms stay those the check accepted. `None` where no level is
/// named anew.
///
/// # Cost
///
/// One walk of the type and the body for their levels, one
/// [`lus_core::level::LevelGraph::read_through`] of the constraints of the
/// statement, then, where a level is named anew, one walk of the type and
/// the body.
fn minimize<'r>(
    ctx: &mut Ctx<'_, 'r>,
    window: Window,
    global: GlobalId,
    decl: lus_term::signature::GlobalDecl,
) -> Elab<'r, Option<lus_term::signature::GlobalDecl>> {
    let Some(body) = decl.body() else {
        return Ok(None);
    };
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let named = lus_core::instance::levels_of(store, signature, &[decl.ty, body], Skip::Nothing)?.0;
    let typed = lus_core::instance::levels_of(store, signature, &[decl.ty], Skip::Nothing)?.0;
    let read = told_apart(ctx, &[decl.ty, body])?;
    let binders = binder_levels(ctx, decl.ty)?;
    let origin = ctx.cx().store().origin(body).unwrap_or(Origin::CHECKER);
    let renamed = least_levels(ctx, window, (&named, &typed, &binders, &read), origin)?;
    if renamed.is_empty() {
        return Ok(None);
    }
    let ty = lus_core::instance::rename(ctx.cx_mut(), decl.ty, &renamed)?;
    let body = lus_core::instance::rename(ctx.cx_mut(), body, &renamed)?;
    let signature = ctx.cx_mut().signature_mut();
    signature.set_global_terms(global, ty, Some(body))?;
    Ok(signature.global(global).copied())
}

/// The levels the statement of the former `id`, named by `global`, made,
/// each named at the least it can be (`lang.md` 1.4). The levels the types
/// of its parameters, its indices and the fields of its constructors name
/// stay levels of their own, as the levels of the types of the binders of a
/// definition do: a field is a binder of its constructor.
///
/// # Cost
///
/// One walk of the statement's terms, [`least_levels`], and where a level
/// is named anew one walk of each term to rename it.
fn minimize_former<'r>(
    ctx: &mut Ctx<'_, 'r>,
    window: Window,
    global: GlobalId,
    id: TypeConId,
) -> Elab<'r, ()> {
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let decl = *signature.global(global).ok_or(CoreError::BadId)?;
    let former = signature.type_con(id).ok_or(CoreError::BadId)?.clone();
    let (outer, fields) = lus_core::instance::former_parts(store, signature, id)?;
    let mut roots: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
    roots.extend(outer.iter().copied());
    roots.extend(fields.iter().copied());
    let mut named = lus_core::instance::levels_of(store, signature, &roots, Skip::Nothing)?.0;
    named.insert(former.own_level);
    let typed = lus_core::instance::levels_of(store, signature, &[decl.ty], Skip::Nothing)?.0;
    let mut kept: Vec<TermId> = outer;
    kept.extend(fields);
    let binders = lus_core::instance::relevant_levels_of(store, signature, &kept, Skip::Nothing)?.0;
    let mut read = told_apart(ctx, &roots)?;
    read.insert(former.own_level);
    let origin = store.origin(decl.ty).unwrap_or(Origin::CHECKER);
    let renamed = least_levels(ctx, window, (&named, &typed, &binders, &read), origin)?;
    if renamed.is_empty() {
        return Ok(());
    }
    let rename = |ctx: &mut Ctx<'_, 'r>, term: TermId| {
        lus_core::instance::rename(ctx.cx_mut(), term, &renamed)
    };
    let ty = rename(ctx, decl.ty)?;
    let body = decl.body().map(|body| rename(ctx, body)).transpose()?;
    ctx.cx_mut()
        .signature_mut()
        .set_global_terms(global, ty, body)?;
    let params = rename_telescope(ctx, former.own_params, &renamed)?;
    let indices = rename_telescope(ctx, former.own_indices, &renamed)?;
    let signature = ctx.cx_mut().signature_mut();
    signature.set_type_con_telescopes(id, params, indices)?;
    if let Some(&level) = renamed.get(&former.own_level) {
        signature.set_type_con_level(id, level)?;
    }
    for &ctor in &former.ctors {
        let data = *ctx.cx().signature().ctor(ctor).ok_or(CoreError::BadId)?;
        let fields = rename_telescope(ctx, data.own_fields, &renamed)?;
        let written = ctx.cx().store().terms(data.own_result_indices).to_vec();
        let mut indices = Vec::with_capacity(written.len());
        for term in written {
            indices.push(rename(ctx, term)?);
        }
        let indices = ctx.cx_mut().store_mut().add_terms(&indices);
        ctx.cx_mut()
            .signature_mut()
            .set_ctor_telescopes(ctor, fields, indices)?;
    }
    Ok(())
}

/// The levels the statement of the `external` `global` made, each named at
/// the least it can be, the levels the types of its binders name staying
/// levels of their own (`lang.md` 1.4).
///
/// # Cost
///
/// As [`minimize_former`], over its type alone.
fn minimize_external<'r>(ctx: &mut Ctx<'_, 'r>, window: Window, global: GlobalId) -> Elab<'r, ()> {
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let decl = *signature.global(global).ok_or(CoreError::BadId)?;
    let named = lus_core::instance::levels_of(store, signature, &[decl.ty], Skip::Nothing)?.0;
    let binders = binder_levels(ctx, decl.ty)?;
    let read = told_apart(ctx, &[decl.ty])?;
    let origin = ctx.cx().store().origin(decl.ty).unwrap_or(Origin::CHECKER);
    let renamed = least_levels(ctx, window, (&named, &named, &binders, &read), origin)?;
    if renamed.is_empty() {
        return Ok(());
    }
    let ty = lus_core::instance::rename(ctx.cx_mut(), decl.ty, &renamed)?;
    ctx.cx_mut().signature_mut().set_global_ty(global, ty)?;
    Ok(())
}

/// `telescope` with each level of `renamed` renamed in the type of each of
/// its binders.
fn rename_telescope<'r>(
    ctx: &mut Ctx<'_, 'r>,
    telescope: lus_term::ids::TelescopeId,
    renamed: &std::collections::BTreeMap<LevelId, LevelId>,
) -> Elab<'r, lus_term::ids::TelescopeId> {
    let binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut out = Vec::with_capacity(binders.len());
    for binder in binders {
        let ty = lus_core::instance::rename(ctx.cx_mut(), binder.ty, renamed)?;
        out.push(lus_term::term::Binder { ty, ..binder });
    }
    Ok(ctx.cx_mut().store_mut().add_telescope(&out))
}

/// The levels the types of the binders of the function type `ty` name: a
/// level of its own at every minimization, since lower the function would
/// take fewer arguments.
fn binder_levels<'r>(ctx: &Ctx<'_, 'r>, ty: TermId) -> Elab<'r, BTreeSet<LevelId>> {
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let mut binders = BTreeSet::new();
    let mut at = ty;
    while let Some(Term::Pi(telescope, result, _)) = store.term(at) {
        let types: Vec<TermId> = store
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .iter()
            .map(|binder| binder.ty)
            .collect();
        binders.extend(
            lus_core::instance::relevant_levels_of(store, signature, &types, Skip::Nothing)?.0,
        );
        at = result;
    }
    Ok(binders)
}

/// The levels `roots` name outside a proof in a place where they tell two
/// mentions apart. A level its terms name only elsewhere can be any level its
/// constraints allow: each value of it gives terms that are one, and no rule
/// reads a proof (`lang.md` 1.5).
fn told_apart<'r>(ctx: &Ctx<'_, 'r>, roots: &[TermId]) -> Elab<'r, BTreeSet<LevelId>> {
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    Ok(lus_core::instance::relevant_levels_of(store, signature, roots, Skip::Proofs)?.0)
}

/// The least level for each level a statement made that its terms name
/// (`lang.md` 1.4), as a renaming, with each renamed level made equal to its
/// new name in the graph. `named` are the levels the terms name, `typed` those
/// its type names, `binders` those the types of its binders name, which
/// stay levels of their own, and `read` those the terms name where they tell
/// two mentions apart. A level named only elsewhere is put at its least even
/// where a constraint bounds it from above: lower, it keeps every constraint
/// above it, and the terms stay one with those it was in.
///
/// # Cost
///
/// One [`lus_core::level::LevelGraph::read_through`] of the constraints the
/// statement added, then one pass over its classes, the smaller first.
fn least_levels<'r>(
    ctx: &mut Ctx<'_, 'r>,
    window: Window,
    (named, typed, binders, read): (
        &BTreeSet<LevelId>,
        &BTreeSet<LevelId>,
        &BTreeSet<LevelId>,
        &BTreeSet<LevelId>,
    ),
    origin: Origin,
) -> Elab<'r, std::collections::BTreeMap<LevelId, LevelId>> {
    use std::collections::BTreeMap;
    let lowest = ctx.levels().lowest();
    let made = |level: LevelId| level.index() >= window.levels && Some(level) != lowest;
    // A mark, and an inner level of a mention the statement gave a level,
    // stay as they are: they name what a mention reads (`lang.md` 1.4).
    let mut binders = binders.clone();
    binders.extend(ctx.levels().marks_from(window.levels));
    binders.extend(
        ctx.levels()
            .inners_from(window.levels)
            .into_iter()
            .map(|(_, node)| node),
    );
    let binders = &binders;
    // A level the statement made that no term names is read through: it can
    // be raised, so it bounds nothing from above, and what is below it is
    // below what is above it.
    let through = |level: LevelId| made(level) && !named.contains(&level);
    let more: Vec<LevelId> = named.iter().copied().collect();
    let reading = ctx.levels().read_through(window.edges, &more, &through);
    let mut least: BTreeMap<LevelId, LevelId> = BTreeMap::new();
    let mut head: BTreeMap<LevelId, LevelId> = BTreeMap::new();
    // The least a class can be: the greatest of its bounds from below, each
    // raised by its steps and named as it is named by then, the lowest level
    // for none.
    let least_of = |ctx: &mut Ctx<'_, 'r>,
                    least: &BTreeMap<LevelId, LevelId>,
                    head: &BTreeMap<LevelId, LevelId>,
                    below: &BTreeMap<LevelId, u32>|
     -> Elab<'r, LevelId> {
        let parts: Vec<(LevelId, u32)> = below
            .iter()
            .map(|(&part, &steps)| (*head.get(&part).unwrap_or(&part), steps))
            .map(|(part, steps)| (*least.get(&part).unwrap_or(&part), steps))
            .collect();
        Ok(ctx.levels_mut().above(&parts, origin)?)
    };
    // The classes that stay nearest above each class, by the levels that
    // stand for them.
    let mut above: BTreeMap<LevelId, Vec<LevelId>> = BTreeMap::new();
    for (stands, below) in reading.heads.iter().zip(&reading.below) {
        if let Some(stands) = *stands {
            for &part in below.keys() {
                above.entry(part).or_default().push(stands);
            }
        }
    }
    // One pass, the smaller first: every bound from below of a level is
    // named before it, so what it is named is already known. The levels of a
    // class are one level, named by a level made before the statement where
    // one is among them, else by one its type names.
    for (members, below) in reading.classes.iter().zip(&reading.below) {
        let staying: Vec<LevelId> = members
            .iter()
            .copied()
            .filter(|&level| !through(level))
            .collect();
        let chosen = staying
            .iter()
            .copied()
            .filter(|&level| !made(level))
            .min()
            .or_else(|| {
                staying
                    .iter()
                    .copied()
                    .filter(|level| typed.contains(level))
                    .min()
            })
            .or_else(|| staying.iter().copied().min());
        if let Some(chosen) = chosen {
            head.extend(staying.iter().map(|&member| (member, chosen)));
            // A level is put at its least where no binder's type names it,
            // and where nothing that stays bounds it from above or it tells
            // no two mentions apart: lower, it keeps every constraint above
            // it, and the terms stay one with those it was in.
            let binder = staying.iter().any(|member| binders.contains(member));
            let bounded = staying.iter().any(|member| above.contains_key(member));
            let told = staying.iter().any(|member| read.contains(member));
            if made(chosen) && !binder && !(bounded && told) {
                let to = least_of(ctx, &least, &head, below)?;
                if to != chosen {
                    least.insert(chosen, to);
                }
            }
        }
    }
    let mut renamed: BTreeMap<LevelId, LevelId> = BTreeMap::new();
    for &level in named {
        let own = *head.get(&level).unwrap_or(&level);
        let to = *least.get(&own).unwrap_or(&own);
        if to != level {
            renamed.insert(level, to);
        }
    }
    for (&level, &to) in &renamed {
        ctx.level_le(level, to, origin)?;
        ctx.level_le(to, level, origin)?;
    }
    Ok(renamed)
}

/// Records the levels of the types the checker wrote in the bodies of the
/// globals the statement begun at `window` made, and in that of the global
/// of `item`, which a forward declaration made before (`lang.md` 1.4). They
/// join the graph before any level of the statement is named at its least,
/// so that minimizing keeps every bound they put.
///
/// # Cost
///
/// One [`lus_core::check::written::check_group`] over those bodies.
fn written_levels<'r>(ctx: &mut Ctx<'_, 'r>, item: ItemRef, window: Window) -> Elab<'r, ()> {
    let count = ctx.cx().signature().global_count();
    let declared = ctx
        .global_of_item(item)
        .filter(|global| global.index() < window.globals);
    let set: Vec<GlobalId> = (window.globals..count)
        .map(GlobalId::new)
        .chain(declared)
        .collect();
    let (cx, levels) = ctx.core_mut();
    match lus_core::check::written::check_group(cx, levels, &set) {
        // A mention the checker wrote with no instance is a fault of the
        // compiler.
        Err(CoreError::NoInstance) => Err(CoreError::NoInstance.into()),
        // A body the checker cannot read here is one a pass over the core
        // reports.
        _ => Ok(()),
    }
}

/// The inner levels the terms of the statement begun at `window` name, each
/// put at its level of the graph: a term the run keeps names no inner level
/// (`lang.md` 1.4).
///
/// # Cost
///
/// One walk of the terms of each global and former the statement made, and
/// where one names an inner level, one walk of each to rename it.
fn freeze<'r>(ctx: &mut Ctx<'_, 'r>, window: Window) -> Elab<'r, ()> {
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let globals: Vec<GlobalId> = (window.globals..signature.global_count())
        .map(GlobalId::new)
        .collect();
    let formers: Vec<TypeConId> = (window.type_cons..signature.type_con_count())
        .map(TypeConId::new)
        .collect();
    let mut roots: Vec<TermId> = Vec::new();
    for &global in &globals {
        if let Some(decl) = signature.global(global) {
            roots.push(decl.ty);
            roots.extend(decl.body());
        }
    }
    for &former in &formers {
        let (outer, fields) = lus_core::instance::former_parts(store, signature, former)?;
        roots.extend(outer);
        roots.extend(fields);
    }
    let (named, held) = lus_core::instance::levels_of(store, signature, &roots, Skip::Nothing)?;
    let names: Vec<LevelId> = named
        .into_iter()
        .chain(held)
        .filter(|level| level.is_named())
        .collect();
    if names.is_empty() {
        return Ok(());
    }
    let mut renamed = std::collections::BTreeMap::new();
    for name in names {
        let (cx, levels) = ctx.core_mut();
        renamed.insert(name, levels.resolve(cx, name)?);
    }
    for &global in &globals {
        rename_statement(ctx, global, &renamed)?;
    }
    for &former in &formers {
        rename_former(ctx, former, &renamed)?;
    }
    Ok(())
}

/// The type and the body of `global` with each level of `renamed` renamed.
fn rename_statement<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: GlobalId,
    renamed: &std::collections::BTreeMap<LevelId, LevelId>,
) -> Elab<'r, ()> {
    let Some(decl) = ctx.cx().signature().global(global).copied() else {
        return Ok(());
    };
    let ty = lus_core::instance::rename(ctx.cx_mut(), decl.ty, renamed)?;
    let body = match decl.body() {
        Some(body) => Some(lus_core::instance::rename(ctx.cx_mut(), body, renamed)?),
        None => None,
    };
    if ty != decl.ty || body != decl.body() {
        ctx.cx_mut()
            .signature_mut()
            .set_global_terms(global, ty, body)?;
    }
    Ok(())
}

/// The telescopes of the former `id` and of its constructors with each level
/// of `renamed` renamed, its own level too.
fn rename_former<'r>(
    ctx: &mut Ctx<'_, 'r>,
    id: TypeConId,
    renamed: &std::collections::BTreeMap<LevelId, LevelId>,
) -> Elab<'r, ()> {
    let former = ctx
        .cx()
        .signature()
        .type_con(id)
        .ok_or(CoreError::BadId)?
        .clone();
    let params = rename_telescope(ctx, former.own_params, renamed)?;
    let indices = rename_telescope(ctx, former.own_indices, renamed)?;
    let signature = ctx.cx_mut().signature_mut();
    signature.set_type_con_telescopes(id, params, indices)?;
    if let Some(&level) = renamed.get(&former.own_level) {
        signature.set_type_con_level(id, level)?;
    }
    for &ctor in &former.ctors {
        let data = *ctx.cx().signature().ctor(ctor).ok_or(CoreError::BadId)?;
        let fields = rename_telescope(ctx, data.own_fields, renamed)?;
        let written = ctx.cx().store().terms(data.own_result_indices).to_vec();
        let mut indices = Vec::with_capacity(written.len());
        for term in written {
            indices.push(lus_core::instance::rename(ctx.cx_mut(), term, renamed)?);
        }
        let indices = ctx.cx_mut().store_mut().add_terms(&indices);
        ctx.cx_mut()
            .signature_mut()
            .set_ctor_telescopes(ctor, fields, indices)?;
    }
    Ok(())
}

/// The scheme of `global`, whose statement began at `window` (`lang.md`
/// 1.4). Its own levels are those `typed` names, the terms a mention reads
/// at its instance, but for the marks of the mentions its statement wrote
/// and the levels its check gave the inner levels of those: each of these
/// names a mention, and is read anew at the mark of each mention of
/// `global`. So are the levels `body` names that `typed` does not. These
/// are its inner levels, which a mention writes none of; where it has one,
/// a mark is an own level too. `held` are the levels a decided hole names,
/// which stay as they are at every mention. `None` with no own level.
///
/// # Cost
///
/// One walk of `typed` and `body`, and two [`lus_core::instance::scheme`] of
/// the constraints the statement added.
fn read_global<'r>(
    ctx: &mut Ctx<'_, 'r>,
    window: Window,
    global: GlobalId,
    (typed_roots, body): (&[TermId], &[TermId]),
    held: BTreeSet<LevelId>,
) -> Elab<'r, Option<lus_term::level::LevelContext>> {
    let typed = typed_roots;
    let lowest = ctx.levels().lowest();
    let made = |level: LevelId| {
        level.index() >= window.levels && Some(level) != lowest && !held.contains(&level)
    };
    // The mentions the statement wrote, and the inner levels of each that
    // its check gave a level, by their path out to the mention.
    let written = ctx.levels_mut().marks_written(window.levels, global);
    let marks: BTreeSet<LevelId> = written.iter().map(|(mark, _)| *mark).collect();
    let mut aliases: Vec<(Vec<LevelId>, LevelId)> = Vec::new();
    for ((mark, level), node) in ctx.levels().inners_from(window.levels) {
        let path = ctx.levels().path_of(level, mark);
        if path.last().is_some_and(|at| marks.contains(at)) && made(node) {
            aliases.push((path, node));
        }
    }
    let aliased: BTreeSet<LevelId> = aliases.iter().map(|(_, node)| *node).collect();
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let typed: BTreeSet<LevelId> =
        lus_core::instance::levels_of(store, signature, typed, Skip::Nothing)?
            .0
            .into_iter()
            .filter(|&level| made(level))
            .collect();
    let mut inner: BTreeSet<LevelId> =
        lus_core::instance::levels_of(store, signature, body, Skip::Nothing)?
            .0
            .into_iter()
            .filter(|&level| made(level))
            .chain(typed.iter().copied())
            .filter(|level| {
                marks.contains(level) || aliased.contains(level) || !typed.contains(level)
            })
            .collect();
    inner.extend(aliased.iter().copied());
    let typed: BTreeSet<LevelId> = typed.difference(&inner).copied().collect();
    let mark = match inner.is_empty() {
        true => None,
        false => Some(ctx.fresh_level()),
    };
    let own: Vec<LevelId> = typed.iter().copied().chain(mark).collect();
    if own.is_empty() {
        return Ok(None);
    }
    let both: Vec<LevelId> = {
        let mut both: Vec<LevelId> = own.iter().copied().chain(inner.iter().copied()).collect();
        both.sort_unstable();
        both
    };
    let first_edge = window.edges as usize;
    let mut scheme =
        lus_core::instance::scheme(ctx.levels(), own, window.levels, first_edge, &held);
    let within = lus_core::instance::scheme(ctx.levels(), both, window.levels, first_edge, &held);
    scheme.inner = inner.into_iter().collect();
    scheme.mark = mark;
    scheme.within = within.edges;
    aliases.sort();
    aliases.dedup_by(|one, other| one.0 == other.0);
    scheme.aliases = aliases;
    Ok(Some(scheme))
}

/// True when the statement begun at `window` made `global` and no other
/// global, and `former` if it is given and no other former. A statement
/// that made more keeps one level for each own level of what it made
/// (`lang.md` 1.4).
fn made_alone(
    ctx: &Ctx<'_, '_>,
    window: Window,
    global: GlobalId,
    former: Option<TypeConId>,
) -> bool {
    let signature = ctx.cx().signature();
    let formers = signature.type_con_count().saturating_sub(window.type_cons);
    global.index() >= window.globals
        && signature.global_count() == global.index().saturating_add(1)
        && formers == u32::from(former.is_some())
        && former.is_none_or(|id| id.index() >= window.type_cons)
}

/// The term and the type of a mention of `global` at `origin`. A global
/// with a scheme stands at an instance: a new level for each own level,
/// under the constraints of its scheme, written on the mention, and its type
/// read there. Any other stands at its own levels: one with no scheme, or
/// one of the statement being checked, whose scheme is not read yet
/// (`lang.md` 1.4).
///
/// # Cost
///
/// With no scheme, one evaluation of the declared type. With one, a new
/// level and a sort for each own level, one constraint for each edge of the
/// scheme, and the evaluation of the type at those levels; a scheme of new
/// levels at each typing also walks the type once.
///
/// # Called by
///
/// `crate::expr::value_of`, `crate::call::apply_named`, and every other
/// place that writes a mention of a global named in the source.
pub fn mention<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: GlobalId,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let Some(scheme) = ctx
        .cx()
        .signature()
        .level_context(global)
        .filter(|scheme| !scheme.levels.is_empty())
        .cloned()
    else {
        let ty = crate::expr::global_type(ctx, global)?;
        let term = Term::Global(global, lus_term::term::Range::empty());
        return Ok((ctx.add(term, origin), ty));
    };
    let ty = ctx
        .cx()
        .signature()
        .global(global)
        .ok_or(CoreError::BadId)?
        .ty;
    // The new mark marks this mention (`lang.md` 1.4).
    let renamed = {
        let (_, levels) = ctx.core_mut();
        lus_core::instance::mention(levels, &scheme, Some(global), origin)?
    };
    let levels: Vec<LevelId> = scheme
        .levels
        .iter()
        .map(|own| renamed.get(own).copied().unwrap_or(*own))
        .collect();
    let sorts: Vec<TermId> = levels
        .iter()
        .map(|&level| ctx.add(Term::Sort(level, SortClass::Any), origin))
        .collect();
    let instance = ctx.cx_mut().store_mut().add_terms(&sorts);
    let term = ctx.add(Term::Global(global, instance), origin);
    let at = ctx.cx().region().run_of(&levels);
    let env = Env::at_levels(
        ctx.cx().region(),
        &scheme.levels,
        at,
        &scheme.inner,
        scheme.mark,
    );
    let ty = ctx.eval_in(&env, ty)?;
    Ok((term, ty))
}
