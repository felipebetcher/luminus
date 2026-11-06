//! Definitions polymorphic in their levels (`lang.md` 1.4).
//!
//! A statement is elaborated with each definition it mentions at the levels
//! that definition was checked at, as before. When its end closes a cycle of
//! levels through `<`, it is elaborated again, and each mention of a
//! definition whose scheme is known is then a copy of that definition at
//! levels of its own: [`at_use`]. A copy that no cycle asks for would change
//! nothing a program can see, since levels are erased, and would cost the
//! checker and the kernel a definition each.
//!
//! At the end of each statement [`close`] reads the scheme of the definition
//! it made, from the levels and the constraints its elaboration added.

use std::collections::{BTreeMap, BTreeSet};

use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, Origin};
use lus_core::instance::Instance;
use lus_core::signature::{GlobalDecl, GlobalKind};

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

/// What the end of a statement asks for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Closed {
    /// The statement stands as it was elaborated.
    Kept,
    /// The statement closed a cycle of levels with each definition it
    /// mentions at the levels it was checked at: it is elaborated again, with
    /// each mention at levels of its own.
    Again,
}

/// The end of the statement that began at `window` and made `item`.
///
/// The types the checker wrote in its body join the graph first, as at the
/// end of the run, since the scheme reads them. Then, if the statement
/// closed a cycle and its mentions were not copies yet, it asks to be
/// elaborated again. Otherwise the definition it made keeps its scheme, when
/// it can be copied: a definition with a body, made whole in this statement
/// with nothing else beside it but copies, which no other term names
/// (`lang.md` 1.4).
///
/// # Cost
///
/// One pass of [`lus_core::check::written::check_group`] over the
/// definition, one search for a cycle over what its constraints reach, one
/// walk of the definition and of the copies it made, and two searches from
/// each own level over the constraints it added.
///
/// # Called by
///
/// `crate::top::attempts_short`.
pub fn close<'r>(ctx: &mut Ctx<'_, 'r>, item: ItemRef, window: Window) -> Elab<'r, Closed> {
    let Some(global) = ctx.global_of_item(item) else {
        return Ok(Closed::Kept);
    };
    {
        let (cx, levels) = ctx.core_mut();
        // A body the checker cannot read here is one a pass over the core
        // reports.
        let _ = lus_core::check::written::check_group(cx, levels, &[global]);
    }
    if !ctx.level_copies() && lus_core::instance::closes_cycle(ctx.levels(), window.edges as usize)
    {
        return Ok(Closed::Again);
    }
    let signature = ctx.cx().signature();
    let Some(decl) = signature.global(global).copied() else {
        return Ok(Closed::Kept);
    };
    if decl.kind == GlobalKind::Extern || ctx.type_of_item(item).is_some() {
        mention_scheme(ctx, item, global, window)?;
        return Ok(Closed::Kept);
    }
    let Some(body) = decl.body else {
        return Ok(Closed::Kept);
    };
    let count = signature.global_count();
    let alone = global.index() >= window.globals
        && signature.type_con_count() == window.type_cons
        && (window.globals..count)
            .map(GlobalId::new)
            .all(|made| made == global || signature.instance(made).is_some());
    let known = signature.builtins().known_of(global).is_some();
    let special = decl.kind != GlobalKind::Def
        || known
        || signature.static_cell(global).is_some()
        || signature.static_of_access(global).is_some();
    if alone && known && decl.kind == GlobalKind::Def {
        known_scheme(ctx, global, body, window)?;
        return Ok(Closed::Kept);
    }
    if !alone || special {
        return Ok(Closed::Kept);
    }
    // The copies made here are named by this definition alone, so their
    // levels are its own too, and a copy of it copies them.
    let inner: Vec<GlobalId> = (window.globals..count)
        .map(GlobalId::new)
        .filter(|made| *made != global)
        .collect();
    let store = ctx.cx().store();
    let mut named = BTreeSet::new();
    let mut held = BTreeSet::new();
    lus_core::instance::levels_of(store, signature, &[decl.ty, body], &mut named, &mut held)?;
    for &made in &inner {
        if let Some(copy) = signature.global(made) {
            let roots: Vec<_> = [Some(copy.ty), copy.body].into_iter().flatten().collect();
            lus_core::instance::levels_of(store, signature, &roots, &mut named, &mut held)?;
        }
    }
    let own: Vec<_> = named
        .into_iter()
        .filter(|level| level.index() >= window.levels && !held.contains(level))
        .collect();
    if own.is_empty() {
        return Ok(Closed::Kept);
    }
    let scheme = lus_core::instance::scheme(
        ctx.levels(),
        own,
        window.levels,
        window.edges as usize,
        &held,
        inner,
    );
    ctx.cx_mut().signature_mut().set_scheme(global, scheme);
    Ok(Closed::Kept)
}

/// The scheme of a name of the library the checker knows, whose every mention
/// stands at levels of its own where its body names its own levels only in
/// the types of the binders of the function it is (`lang.md` 1.4). The
/// checker finds such a name by its name, so no copy may stand for it; and
/// once the function is applied, no rule reads the type of one of its
/// binders, so the function is the same at every level. A copy made in its
/// statement keeps its levels. Any other such name keeps one level.
///
/// # Cost
///
/// Two walks of the type and the body of the global and one of the copies
/// made here, and two searches from each own level over the constraints the
/// statement added.
fn known_scheme<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: GlobalId,
    body: lus_core::ids::TermId,
    window: Window,
) -> Elab<'r, ()> {
    let signature = ctx.cx().signature();
    let store = ctx.cx().store();
    let Some(decl) = signature.global(global).copied() else {
        return Ok(());
    };
    let inner = match store.term(body) {
        Some(lus_core::term::Term::Lam(_, inner)) => inner,
        _ => body,
    };
    // A level a decided hole names is read only in a proof, as below.
    let mut named = BTreeSet::new();
    let mut proofs = BTreeSet::new();
    lus_core::instance::levels_of(store, signature, &[decl.ty, body], &mut named, &mut proofs)?;
    let read = lus_core::instance::levels_read(store, signature, &[inner])?;
    let mut kept = BTreeSet::new();
    let count = signature.global_count();
    for made in (window.globals..count).map(GlobalId::new) {
        if let Some(copy) = signature.global(made).filter(|_| made != global) {
            let roots: Vec<_> = [Some(copy.ty), copy.body].into_iter().flatten().collect();
            let mut theirs = BTreeSet::new();
            lus_core::instance::levels_of(store, signature, &roots, &mut theirs, &mut kept)?;
            kept.extend(theirs);
        }
    }
    let own: Vec<_> = named
        .into_iter()
        .filter(|level| level.index() >= window.levels && !kept.contains(level))
        .collect();
    if own.is_empty() || own.iter().any(|level| read.contains(level)) {
        return Ok(());
    }
    let scheme = lus_core::instance::scheme(
        ctx.levels(),
        own,
        window.levels,
        window.edges as usize,
        &kept,
        Vec::new(),
    );
    ctx.cx_mut()
        .signature_mut()
        .set_mention_scheme(global, scheme);
    Ok(())
}

/// The scheme of the `external` or of the top-level `type` that the statement
/// begun at `window` made, whose every mention stands at levels of its own
/// (`lang.md` 1.4). The own levels of an `external` are those its type names.
/// Those of a `type` are those its name, its parameters, its indices and its
/// sort name, and a level that a field or the result of a constructor names
/// outside a proof is kept: it is one level at every mention, since the
/// values of the type are read at it. So is a level a copy made here names. A `type` declared
/// ahead, and a statement that made more than its one former or another
/// global but copies, keep their levels.
///
/// # Cost
///
/// One walk of the type of the global, of its body, and of the telescopes of
/// the former and of its constructors, and two searches from each own level
/// over the constraints the statement added.
fn mention_scheme<'r>(
    ctx: &mut Ctx<'_, 'r>,
    item: ItemRef,
    global: GlobalId,
    window: Window,
) -> Elab<'r, ()> {
    let signature = ctx.cx().signature();
    let Some(decl) = signature.global(global).copied() else {
        return Ok(());
    };
    let former = ctx.type_of_item(item);
    let formers = signature.type_con_count().saturating_sub(window.type_cons);
    let count = signature.global_count();
    let alone = global.index() >= window.globals
        && formers == u32::from(former.is_some())
        && former.is_none_or(|id| id.index() >= window.type_cons)
        && (window.globals..count)
            .map(GlobalId::new)
            .all(|made| made == global || signature.instance(made).is_some());
    if !alone {
        return Ok(());
    }
    let store = ctx.cx().store();
    let mut roots: Vec<_> = [Some(decl.ty), decl.body].into_iter().flatten().collect();
    let mut fields = Vec::new();
    if let Some(id) = former {
        let (outer, inner) = lus_core::instance::former_parts(store, signature, id)?;
        roots.extend(outer);
        fields.extend(inner);
    }
    let mut copies = Vec::new();
    for made in (window.globals..count).map(GlobalId::new) {
        if let Some(copy) = signature.global(made).filter(|_| made != global) {
            copies.extend([Some(copy.ty), copy.body].into_iter().flatten());
        }
    }
    // A level a decided hole names is read only in a proof, which no rule
    // reads, and nothing is copied: it is no reason to keep a level.
    let mut named = BTreeSet::new();
    let mut proofs = BTreeSet::new();
    lus_core::instance::levels_of(store, signature, &roots, &mut named, &mut proofs)?;
    // A level a field names only in a proof is read by no value.
    let mut kept = lus_core::instance::levels_read(store, signature, &fields)?;
    let mut fixed = BTreeSet::new();
    lus_core::instance::levels_of(store, signature, &copies, &mut fixed, &mut kept)?;
    kept.extend(fixed);
    let own: Vec<_> = named
        .into_iter()
        .filter(|level| level.index() >= window.levels && !kept.contains(level))
        .collect();
    if own.is_empty() {
        return Ok(());
    }
    let scheme = lus_core::instance::scheme(
        ctx.levels(),
        own,
        window.levels,
        window.edges as usize,
        &kept,
        Vec::new(),
    );
    let signature = ctx.cx_mut().signature_mut();
    if let Some(id) = former {
        signature.set_former_scheme(id, scheme.clone());
    }
    signature.set_mention_scheme(global, scheme);
    Ok(())
}

/// The global a mention of `global` at `origin` names: `global` itself, or,
/// while the statement is elaborated with copies and `global` has a scheme,
/// a new copy of it at levels of its own, under the constraints of its
/// scheme (`lang.md` 1.4).
///
/// # Cost
///
/// Nothing when no copy is made. A copy costs one new level for each own
/// level, one walk of the type and of the body of `global`, a node for each
/// node that names one of those levels or `global`, one new global, and one
/// constraint for each edge of the scheme.
///
/// # Called by
///
/// `crate::expr::value_of`.
pub fn at_use<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId, origin: Origin) -> Elab<'r, GlobalId> {
    if !ctx.level_copies() {
        return Ok(global);
    }
    let Some(scheme) = ctx.cx().signature().scheme(global).cloned() else {
        return Ok(global);
    };
    let levels: BTreeMap<_, _> = scheme
        .own
        .iter()
        .map(|&level| (level, ctx.fresh_level()))
        .collect();
    let copy = copy_at(ctx, global, &levels, 0)?;
    let at = |level| *levels.get(&level).unwrap_or(&level);
    for &(from, to, strict) in &scheme.edges {
        match strict {
            true => ctx.level_lt(at(from), at(to), origin)?,
            false => ctx.level_le(at(from), at(to), origin)?,
        }
    }
    Ok(copy)
}

/// A copy of `global` with its own levels renamed as `levels` says, which
/// covers every one of them, and with a copy of each copy its scheme names
/// as inner at the levels that renaming gives. The constraints are the
/// caller's: the scheme of `global` holds those of its inner copies.
fn copy_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: GlobalId,
    levels: &BTreeMap<lus_core::ids::LevelId, lus_core::ids::LevelId>,
    rec: u32,
) -> Elab<'r, GlobalId> {
    if rec >= lus_core::error::MAX_DEPTH {
        return Err(CoreError::TooDeep.into());
    }
    let signature = ctx.cx().signature();
    let decl = *signature.global(global).ok_or(CoreError::BadId)?;
    let inner = signature
        .scheme(global)
        .map(|scheme| scheme.inner.clone())
        .unwrap_or_default();
    let copy = ctx.declare_global(None, GlobalDecl { body: None, ..decl });
    let mut names = BTreeMap::from([(global, copy)]);
    for made in inner {
        let Some(instance) = ctx.cx().signature().instance(made).cloned() else {
            continue;
        };
        let at: BTreeMap<_, _> = instance
            .levels
            .iter()
            .map(|&(from, to)| (from, *levels.get(&to).unwrap_or(&to)))
            .collect();
        names.insert(
            made,
            copy_at(ctx, instance.base, &at, rec.saturating_add(1))?,
        );
    }
    let ty = lus_core::instance::rename(ctx.cx_mut(), decl.ty, levels, &names)?;
    let body = match decl.body {
        Some(body) => Some(lus_core::instance::rename(
            ctx.cx_mut(),
            body,
            levels,
            &names,
        )?),
        None => None,
    };
    let signature = ctx.cx_mut().signature_mut();
    signature.set_global_ty(copy, ty)?;
    if let Some(body) = body {
        signature.set_global_body(copy, body)?;
    }
    copy_marks(signature, global, copy)?;
    signature.set_instance(
        copy,
        Instance {
            base: global,
            levels: levels.iter().map(|(&from, &to)| (from, to)).collect(),
        },
    );
    Ok(copy)
}

/// What the signature says of `base` beside its declaration, said of `copy`
/// too: a copy is the same definition (`lang.md` 1.4).
fn copy_marks(
    signature: &mut lus_core::signature::Signature,
    base: GlobalId,
    copy: GlobalId,
) -> Result<(), CoreError> {
    if signature.is_ghost(base) {
        signature.set_ghost(copy)?;
    }
    if signature.runs_in_checker(base) {
        signature.set_runs_in_checker(copy)?;
    }
    if signature.is_action(base) {
        signature.set_action(copy)?;
    }
    signature.set_lemma(copy, signature.is_lemma(base))?;
    signature.set_compile(copy, signature.compile(base))?;
    if let Some(objective) = signature.objective_by_name(base) {
        signature.set_objective(copy, objective);
    }
    if let Some(module) = signature.module(base) {
        signature.set_module(copy, module)?;
    }
    Ok(())
}
