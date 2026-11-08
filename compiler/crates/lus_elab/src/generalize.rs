//! Globals polymorphic in their levels (`lang.md` 1.4).
//!
//! At the end of each statement [`close`] reads the scheme of the global it
//! made, from the levels and the constraints its elaboration added. A later
//! mention of a definition with a scheme writes an instance, one new level
//! for each own level, under the scheme: [`mention`]. A mention in the
//! statement that made the definition stands at its own levels, since the
//! scheme is read only once the statement ends.

use std::collections::BTreeSet;

use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, LevelId, Origin, TermId, TypeConId};
use lus_core::instance::{Mention, Skip};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Term};
use lus_core::value::{Env, Value};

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
/// The types the checker wrote in its body join the graph first, as at the
/// end of the run, since the scheme reads them. Then the global it made
/// keeps its scheme, when the statement made it alone, with its former if
/// it is the name of a `type` (`lang.md` 1.4):
///
/// - a definition with a body, which no other term names, is read at the
///   instance each mention writes;
/// - an `external` and the name of a `type` stand at new levels at each
///   mention, but for the levels a field or a result of a constructor
///   names outside a proof, which are kept;
/// - a name of the library the checker knows stands at new levels at each
///   mention where its body names its own levels only in the types of the
///   binders of the function it is, and keeps them otherwise.
///
/// # Cost
///
/// One pass of [`lus_core::check::written::check_group`] over the global,
/// one walk of its type and its body, and of the telescopes of its former,
/// and two searches from each own level over the constraints it added.
///
/// # Called by
///
/// `crate::top::attempts_short`.
pub fn close<'r>(ctx: &mut Ctx<'_, 'r>, item: ItemRef, window: Window) -> Elab<'r, ()> {
    let Some(global) = ctx.global_of_item(item) else {
        return Ok(());
    };
    {
        let (cx, levels) = ctx.core_mut();
        // A body the checker cannot read here is one a pass over the core
        // reports.
        let _ = lus_core::check::written::check_group(cx, levels, &[global]);
    }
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
        let mut kept = BTreeSet::new();
        if let Some(id) = former {
            let (outer, fields) = lus_core::instance::former_parts(store, signature, id)?;
            roots.extend(outer);
            roots.extend(fields.iter().copied());
            // A level a field names only in a proof is read by no value.
            kept = lus_core::instance::levels_of(store, signature, &fields, Skip::Proofs)?.0;
        }
        let scheme = read_scheme(ctx, window, &roots, BTreeSet::new(), Mention::Instance)?;
        let scheme = scheme.map(|mut scheme| {
            scheme.kept = scheme
                .own
                .iter()
                .copied()
                .filter(|level| kept.contains(level))
                .collect();
            scheme
        });
        (scheme, true)
    } else {
        let Some(body) = decl.body() else {
            return Ok(());
        };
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
        if signature.builtins().known_of(global).is_none() {
            // A lemma never unfolds (`lang.md` 1.5), so a level only its body
            // names is no part of its instance: the scheme reads through it,
            // as Rocq keeps the universes of an opaque body private.
            let named = match signature.is_lemma(global) {
                true => vec![decl.ty],
                false => roots,
            };
            let scheme = read_scheme(ctx, window, &named, held, Mention::Instance)?;
            (scheme, false)
        } else {
            let past = match store.term(body) {
                Some(Term::Lam(_, inner)) => inner,
                _ => body,
            };
            let read = lus_core::instance::levels_of(store, signature, &[past], Skip::Proofs)?.0;
            let scheme = read_scheme(ctx, window, &roots, BTreeSet::new(), Mention::Fresh)?
                .filter(|scheme| scheme.own.iter().all(|level| !read.contains(level)));
            (scheme, true)
        }
    };
    let Some(scheme) = scheme else {
        return Ok(());
    };
    let signature = ctx.cx_mut().signature_mut();
    if let (Some(id), true) = (former, mention) {
        signature.set_former_scheme(id, scheme.clone());
    }
    signature.set_scheme(global, scheme);
    Ok(())
}

/// The definition `global`, of declaration `decl`, with each level its
/// statement made named at the least it can be, as Rocq minimizes the
/// universes of a definition (`engine/univMinim.ml`), before the scheme is
/// read (`lang.md` 1.4):
///
/// - the levels of a cycle of `<=` are one level, named by a level made
///   before the statement where one is among them, else one its type names;
/// - a level no constraint bounds from above, and that only `<=` bound from
///   below, is the lowest level where nothing bounds it, the one level that
///   does where one does, and the greatest of those levels where several
///   do. With cumulativity the least solution of a level bounded only from
///   below is the most general one, so nothing is lost. A level that the
///   type of a binder of its type names stays a level of its own: lower,
///   the definition would take fewer arguments.
///
/// A level that no term names and that nothing named or older bounds from
/// above can always be raised, so it bounds nothing from above; the bounds
/// from below are read through the levels no term names. Each level named
/// anew is made equal to its new name in the graph, so the terms stay those
/// the check accepted. `None` where no level is named anew.
///
/// # Cost
///
/// One search for the strongly connected components of what the
/// constraints of the statement touch, passes over those components until
/// no level is named anew, then, where one is, one walk of the type and the
/// body.
fn minimize<'r>(
    ctx: &mut Ctx<'_, 'r>,
    window: Window,
    global: GlobalId,
    decl: lus_core::signature::GlobalDecl,
) -> Elab<'r, Option<lus_core::signature::GlobalDecl>> {
    let Some(body) = decl.body() else {
        return Ok(None);
    };
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let named = lus_core::instance::levels_of(store, signature, &[decl.ty, body], Skip::Nothing)?.0;
    let typed = lus_core::instance::levels_of(store, signature, &[decl.ty], Skip::Nothing)?.0;
    let binders = binder_levels(ctx, decl.ty)?;
    let origin = ctx.cx().store().origin(body).unwrap_or(Origin::CHECKER);
    let renamed = least_levels(ctx, window, (&named, &typed, &binders), origin)?;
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
    named.insert(former.level);
    let typed = lus_core::instance::levels_of(store, signature, &[decl.ty], Skip::Nothing)?.0;
    let mut kept: Vec<TermId> = outer;
    kept.extend(fields);
    let binders = lus_core::instance::levels_of(store, signature, &kept, Skip::Nothing)?.0;
    let origin = store.origin(decl.ty).unwrap_or(Origin::CHECKER);
    let renamed = least_levels(ctx, window, (&named, &typed, &binders), origin)?;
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
    let params = rename_telescope(ctx, former.params, &renamed)?;
    let indices = rename_telescope(ctx, former.indices, &renamed)?;
    let signature = ctx.cx_mut().signature_mut();
    signature.set_type_con_telescopes(id, params, indices)?;
    if let Some(&level) = renamed.get(&former.level) {
        signature.set_type_con_level(id, level)?;
    }
    for &ctor in &former.ctors {
        let data = *ctx.cx().signature().ctor(ctor).ok_or(CoreError::BadId)?;
        let fields = rename_telescope(ctx, data.fields, &renamed)?;
        let written = ctx.cx().store().terms(data.result_indices).to_vec();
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
    let origin = ctx.cx().store().origin(decl.ty).unwrap_or(Origin::CHECKER);
    let renamed = least_levels(ctx, window, (&named, &named, &binders), origin)?;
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
    telescope: lus_core::ids::TelescopeId,
    renamed: &std::collections::BTreeMap<LevelId, LevelId>,
) -> Elab<'r, lus_core::ids::TelescopeId> {
    let binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut out = Vec::with_capacity(binders.len());
    for binder in binders {
        let ty = lus_core::instance::rename(ctx.cx_mut(), binder.ty, renamed)?;
        out.push(lus_core::term::Binder { ty, ..binder });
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
        binders.extend(lus_core::instance::levels_of(store, signature, &types, Skip::Nothing)?.0);
        at = result;
    }
    Ok(binders)
}

/// The least level for each level a statement made that its terms name
/// (`lang.md` 1.4), as a renaming, with each renamed level made equal to its
/// new name in the graph. `named` are the levels the terms name, `typed` those
/// its type names, and `binders` those the types of its binders name, which
/// stay levels of their own.
///
/// # Cost
///
/// As [`minimize`] without the walk of the terms.
fn least_levels<'r>(
    ctx: &mut Ctx<'_, 'r>,
    window: Window,
    (named, typed, binders): (&BTreeSet<LevelId>, &BTreeSet<LevelId>, &BTreeSet<LevelId>),
    origin: Origin,
) -> Elab<'r, std::collections::BTreeMap<LevelId, LevelId>> {
    use std::collections::BTreeMap;
    /// How many levels a bound from below may name before the level stays a
    /// level of its own.
    const MOST_INPUTS: usize = 16;
    let lowest = ctx.levels().lowest();
    let made = |level: LevelId| level.index() >= window.levels && Some(level) != lowest;
    let edges: Vec<lus_core::level::LevelEdge> = ctx
        .levels()
        .edges()
        .get(window.edges as usize..)
        .unwrap_or(&[])
        .to_vec();
    // The classes of levels equal around a cycle of `<=`, in the order of
    // Tarjan's search: a class after every class it bounds from below.
    let mut nodes: Vec<LevelId> = edges.iter().flat_map(|edge| [edge.from, edge.to]).collect();
    nodes.extend(named.iter().copied());
    nodes.sort();
    nodes.dedup();
    let place: BTreeMap<LevelId, usize> = nodes
        .iter()
        .enumerate()
        .map(|(at, &level)| (level, at))
        .collect();
    let mut targets: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    for edge in &edges {
        if let (Some(&from), Some(&to)) = (place.get(&edge.from), place.get(&edge.to))
            && let Some(list) = targets.get_mut(from)
        {
            list.push(to);
        }
    }
    let classes: Vec<Vec<LevelId>> = lus_core::components::components(nodes.len(), &targets)
        .into_iter()
        .map(|members| {
            members
                .iter()
                .filter_map(|&at| nodes.get(at).copied())
                .collect()
        })
        .collect();
    let mut head: BTreeMap<LevelId, LevelId> = BTreeMap::new();
    for members in &classes {
        let chosen = members
            .iter()
            .copied()
            .filter(|level| !made(*level))
            .min()
            .or_else(|| {
                members
                    .iter()
                    .copied()
                    .filter(|level| typed.contains(level))
                    .min()
            })
            .or_else(|| {
                members
                    .iter()
                    .copied()
                    .filter(|level| named.contains(level))
                    .min()
            })
            .or_else(|| members.iter().copied().min());
        if let Some(chosen) = chosen {
            head.extend(members.iter().map(|&member| (member, chosen)));
        }
    }
    let of = |level: LevelId| *head.get(&level).unwrap_or(&level);
    let named_heads: BTreeSet<LevelId> = named.iter().map(|&level| of(level)).collect();
    let mut below: BTreeMap<LevelId, Vec<(LevelId, bool)>> = BTreeMap::new();
    let mut above: BTreeMap<LevelId, Vec<LevelId>> = BTreeMap::new();
    for edge in &edges {
        let (from, to) = (of(edge.from), of(edge.to));
        if from != to {
            below.entry(to).or_default().push((from, edge.strict));
            above.entry(from).or_default().push(to);
        }
    }
    // A level no term names that the statement made: the scheme reads
    // through it.
    let unnamed = |level: LevelId| made(level) && !named_heads.contains(&level);
    // The heads in the order of the search, the larger first: what such a
    // level bounds from above is known before it.
    let order: Vec<LevelId> = classes
        .iter()
        .filter_map(|members| members.first().map(|&member| of(member)))
        .collect();
    let mut raised: BTreeSet<LevelId> = BTreeSet::new();
    for &level in &order {
        let free = above
            .get(&level)
            .is_none_or(|ups| ups.iter().all(|up| raised.contains(up)));
        if unnamed(level) && free {
            raised.insert(level);
        }
    }
    // The bounds from below of each head, read through the levels no term
    // names, the smaller first: `None` where one is strict or they are too
    // many.
    let mut lower: BTreeMap<LevelId, Option<BTreeSet<LevelId>>> = BTreeMap::new();
    for &level in order.iter().rev() {
        let mut found = Some(BTreeSet::new());
        for &(from, strict) in below.get(&level).map(Vec::as_slice).unwrap_or(&[]) {
            let part = match (strict, unnamed(from)) {
                (true, _) => None,
                (false, true) => lower.get(&from).cloned().flatten(),
                (false, false) => Some(BTreeSet::from([from])),
            };
            found = match (found, part) {
                (Some(mut all), Some(part)) => {
                    all.extend(part);
                    (all.len() <= MOST_INPUTS).then_some(all)
                }
                _ => None,
            };
        }
        lower.insert(level, found);
    }
    let candidates: BTreeSet<LevelId> = named_heads
        .iter()
        .copied()
        .filter(|&level| made(level) && !binders.iter().any(|binder| of(*binder) == level))
        .collect();
    let mut least: BTreeMap<LevelId, LevelId> = BTreeMap::new();
    let find = |least: &BTreeMap<LevelId, LevelId>, mut level: LevelId| {
        while let Some(&to) = least.get(&level) {
            level = to;
        }
        level
    };
    loop {
        let mut changed = false;
        for &level in &candidates {
            if least.contains_key(&level) {
                continue;
            }
            let bounded = above
                .get(&level)
                .is_some_and(|ups| ups.iter().any(|up| !raised.contains(up)));
            let inputs = match lower.get(&level) {
                Some(Some(inputs)) => inputs.clone(),
                Some(None) => continue,
                None => BTreeSet::new(),
            };
            if bounded {
                continue;
            }
            // A level bound from below by one still to be named waits for it.
            if inputs
                .iter()
                .any(|input| candidates.contains(input) && !least.contains_key(input))
            {
                continue;
            }
            let inputs: Vec<LevelId> = inputs.iter().map(|&input| find(&least, input)).collect();
            let to = ctx.levels_mut().max(&inputs, origin)?;
            if to != level {
                least.insert(level, to);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut renamed: BTreeMap<LevelId, LevelId> = BTreeMap::new();
    for &level in named {
        let to = find(&least, of(level));
        if to != level {
            renamed.insert(level, to);
        }
    }
    for (&level, &to) in &renamed {
        ctx.level_le(level, to, origin)?;
    }
    Ok(renamed)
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

/// The scheme of the global whose statement began at `window`, whose own
/// levels are those `roots` name that the statement made and `kept` does
/// not hold, and the lowest level is not; `mention` says how a mention
/// stands at them. `None` when it has no own level.
///
/// # Cost
///
/// One walk of `roots`, and two searches from each own level over the
/// constraints the statement added.
fn read_scheme<'r>(
    ctx: &Ctx<'_, 'r>,
    window: Window,
    roots: &[TermId],
    kept: BTreeSet<LevelId>,
    mention: Mention,
) -> Elab<'r, Option<lus_core::instance::Scheme>> {
    let signature = ctx.cx().signature();
    let named = lus_core::instance::levels_of(ctx.cx().store(), signature, roots, Skip::Nothing)?.0;
    let lowest = ctx.levels().lowest();
    let own: Vec<LevelId> = named
        .into_iter()
        .filter(|level| {
            level.index() >= window.levels && !kept.contains(level) && Some(*level) != lowest
        })
        .collect();
    if own.is_empty() {
        return Ok(None);
    }
    Ok(Some(lus_core::instance::scheme(
        ctx.levels(),
        own,
        window.levels,
        window.edges as usize,
        &kept,
        mention,
    )))
}

/// The term and the type of a mention of `global` at `origin`. A definition
/// with a scheme stands at an instance: a new level for each own level,
/// under the constraints of its scheme, written on the mention, and its type
/// read there. A global whose every mention stands at levels of its own
/// writes none, and its type is read at new levels. Any other stands at its
/// own levels (`lang.md` 1.4).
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
    let Some(scheme) = ctx.cx().signature().instance_scheme(global).cloned() else {
        let ty = crate::expr::mention_type(ctx, global, origin)?;
        return Ok((ctx.add(Term::global(global), origin), ty));
    };
    let ty = ctx
        .cx()
        .signature()
        .global(global)
        .ok_or(CoreError::BadId)?
        .ty;
    let renamed = {
        let (_, levels) = ctx.core_mut();
        lus_core::instance::mention(levels, &scheme, origin)?
    };
    let levels: Vec<LevelId> = scheme
        .own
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
    let env = Env::at_levels(ctx.cx().region(), &scheme.own, at);
    let ty = ctx.eval_in(&env, ty)?;
    Ok((term, ty))
}
