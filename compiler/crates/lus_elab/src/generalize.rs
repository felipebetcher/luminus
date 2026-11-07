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
    let store = ctx.cx().store();
    let roots: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
    let (scheme, mention) = if decl.kind == GlobalKind::Extern || former.is_some() {
        let mut roots = roots;
        let mut kept = BTreeSet::new();
        if let Some(id) = former {
            let (outer, fields) = lus_core::instance::former_parts(store, signature, id)?;
            roots.extend(outer);
            // A level a field names only in a proof is read by no value.
            kept = lus_core::instance::levels_of(store, signature, &fields, Skip::Proofs)?.0;
        }
        (read_scheme(ctx, window, &roots, kept, None)?, true)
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
            None => collapse_equal(ctx, window, global, decl)?.unwrap_or(decl),
            Some(_) => decl,
        };
        let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
        let roots: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
        // A level a decided hole names stays one at every mention: no rule
        // reads a proof, and a decided hole is read at no instance.
        let held = lus_core::instance::levels_of(store, signature, &roots, Skip::Nothing)?.1;
        if signature.builtins().known_of(global).is_none() {
            let typed =
                lus_core::instance::levels_of(store, signature, &[decl.ty], Skip::Nothing)?.0;
            let scheme = read_scheme(ctx, window, &roots, held, Some(&typed))?;
            (scheme, false)
        } else {
            let past = match store.term(body) {
                Some(Term::Lam(_, inner)) => inner,
                _ => body,
            };
            let read = lus_core::instance::levels_of(store, signature, &[past], Skip::Proofs)?.0;
            let scheme = read_scheme(ctx, window, &roots, BTreeSet::new(), None)?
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

/// The definition `global`, of declaration `decl`, with each set of levels
/// its statement made equal, around a cycle of `<=`, named by one of them:
/// a level made before the statement where one is among them, else one its
/// type names, as Rocq minimizes the universes of a polymorphic constant
/// before it generalizes them (`lang.md` 1.4). The levels are equal in the
/// graph, so the terms are the ones the check accepted. `None` where no
/// two levels are one.
///
/// # Cost
///
/// One search for the strongly connected components of what the
/// constraints of the statement touch, then, where it renames a level, one
/// walk of the type and the body.
fn collapse_equal<'r>(
    ctx: &mut Ctx<'_, 'r>,
    window: Window,
    global: GlobalId,
    decl: lus_core::signature::GlobalDecl,
) -> Elab<'r, Option<lus_core::signature::GlobalDecl>> {
    let edges = ctx
        .levels()
        .edges()
        .get(window.edges as usize..)
        .unwrap_or(&[]);
    let mut nodes: Vec<LevelId> = edges.iter().flat_map(|edge| [edge.from, edge.to]).collect();
    nodes.sort();
    nodes.dedup();
    let place: std::collections::BTreeMap<LevelId, usize> = nodes
        .iter()
        .enumerate()
        .map(|(at, &level)| (level, at))
        .collect();
    let mut targets: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    for edge in edges {
        if let (Some(&from), Some(&to)) = (place.get(&edge.from), place.get(&edge.to))
            && let Some(list) = targets.get_mut(from)
        {
            list.push(to);
        }
    }
    let typed = lus_core::instance::levels_of(
        ctx.cx().store(),
        ctx.cx().signature(),
        &[decl.ty],
        Skip::Nothing,
    )?
    .0;
    let made = |level: &LevelId| level.index() >= window.levels;
    let mut renamed = std::collections::BTreeMap::new();
    for members in lus_core::components::components(nodes.len(), &targets) {
        let members: Vec<LevelId> = members
            .iter()
            .filter_map(|&at| nodes.get(at).copied())
            .collect();
        let head = members
            .iter()
            .copied()
            .filter(|level| !made(level))
            .min()
            .or_else(|| {
                members
                    .iter()
                    .copied()
                    .filter(|level| typed.contains(level))
                    .min()
            })
            .or_else(|| members.iter().copied().min());
        let Some(head) = head else { continue };
        renamed.extend(
            members
                .into_iter()
                .filter(|level| *level != head && made(level))
                .map(|level| (level, head)),
        );
    }
    if renamed.is_empty() {
        return Ok(None);
    }
    let ty = lus_core::instance::rename(ctx.cx_mut(), decl.ty, &renamed)?;
    let body = match decl.body() {
        Some(body) => Some(lus_core::instance::rename(ctx.cx_mut(), body, &renamed)?),
        None => None,
    };
    let signature = ctx.cx_mut().signature_mut();
    signature.set_global_terms(global, ty, body)?;
    Ok(signature.global(global).copied())
}

/// The own levels of a definition each mention writes as they are, rather
/// than at new levels (`lang.md` 1.4): those the statement bounds by no
/// other level, and those from which no path of its constraints reaches a
/// level `typed`, which the type names. Neither tells one mention from
/// another in what the type says, and a level for each of them at each
/// mention would make every definition hold the levels of every mention in
/// it.
///
/// # Cost
///
/// One search back over the constraints the statement added, from the
/// levels the type names.
fn fixed_levels(
    ctx: &Ctx<'_, '_>,
    window: Window,
    own: &[LevelId],
    typed: &BTreeSet<LevelId>,
) -> Vec<LevelId> {
    let edges = ctx
        .levels()
        .edges()
        .get(window.edges as usize..)
        .unwrap_or(&[]);
    let mut into: std::collections::BTreeMap<LevelId, Vec<LevelId>> =
        std::collections::BTreeMap::new();
    let mut bounded = BTreeSet::new();
    for edge in edges.iter().filter(|edge| edge.from != edge.to) {
        into.entry(edge.to).or_default().push(edge.from);
        bounded.insert(edge.from);
        bounded.insert(edge.to);
    }
    let mut reaches: BTreeSet<LevelId> = BTreeSet::new();
    let mut todo: Vec<LevelId> = typed.iter().copied().collect();
    while let Some(level) = todo.pop() {
        if reaches.insert(level) {
            todo.extend(into.get(&level).map(Vec::as_slice).unwrap_or(&[]));
        }
    }
    own.iter()
        .copied()
        .filter(|level| !bounded.contains(level) || !reaches.contains(level))
        .collect()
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
/// not hold. With `typed`, the levels its type names, it is a definition a
/// mention reads at an instance, which fixes some of them
/// ([`fixed_levels`]); without, each mention stands at new levels for all
/// of them. `None` when it has no own level.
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
    typed: Option<&BTreeSet<LevelId>>,
) -> Elab<'r, Option<lus_core::instance::Scheme>> {
    let signature = ctx.cx().signature();
    let named = lus_core::instance::levels_of(ctx.cx().store(), signature, roots, Skip::Nothing)?.0;
    let own: Vec<LevelId> = named
        .into_iter()
        .filter(|level| level.index() >= window.levels && !kept.contains(level))
        .collect();
    if own.is_empty() {
        return Ok(None);
    }
    // A level a mention leaves as it is stays one level at every mention,
    // as a level the scheme keeps does.
    let mut kept = kept;
    let (own, mention) = match typed {
        Some(typed) => {
            let fixed = fixed_levels(ctx, window, &own, typed);
            kept.extend(fixed.iter().copied());
            let own: Vec<LevelId> = own
                .into_iter()
                .filter(|level| !kept.contains(level))
                .collect();
            (own, Mention::Instance)
        }
        None => (own, Mention::Fresh),
    };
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
