//! Globals polymorphic in their levels (`lang.md` 1.4).
//!
//! At the end of each block [`close`] reads the level context its globals
//! share, from the levels and the constraints its elaboration added. A later
//! mention of a global with a context writes an instance, one new level for
//! each level of the context, under its constraints: [`mention`]. A mention
//! inside the block stands at the block's own levels, since the context is
//! read only once the block ends.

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

/// How much of the run there was when a block began: what it made is what
/// lies past these.
#[derive(Clone, Copy, Debug)]
pub struct Window {
    levels: u32,
    edges: u32,
    inners: usize,
}

impl Window {
    /// The run as it stands now.
    pub fn open(ctx: &Ctx<'_, '_>) -> Window {
        Window {
            levels: ctx.levels().level_count(),
            edges: ctx.levels().edge_count(),
            inners: ctx.levels().inners_count(),
        }
    }
}

/// A block (`lang.md` 1.4) as it closes: where it began, and every global
/// and former its statements made, each former with the global of the
/// statement that made it.
#[derive(Clone, Debug)]
pub struct Block {
    /// The run where the block's first statement began.
    pub window: Window,
    /// The globals its statements made, in the order they were made.
    pub globals: Vec<GlobalId>,
    /// The formers its statements made, each with the global it is the
    /// `type` of, where it is the `type` of an item; a local former has
    /// none.
    pub formers: Vec<(TypeConId, Option<GlobalId>)>,
}

/// What one global of a block adds to the reading of its context: the
/// terms whose levels a mention writes, those it reads at a mark, and those
/// two mentions are told apart by.
struct Member {
    typed: Vec<TermId>,
    body: Vec<TermId>,
    /// What its levels are compared by where two mentions meet.
    told: Told,
}

/// What the variance of the levels of a member is read from (`lang.md` 1.4).
enum Told {
    /// Nothing: an `external` is one value at every level its mentions
    /// stand at.
    Nothing,
    /// Every level but the mark is invariant.
    Every,
    /// The body of the global, by the walk of `lus_kernel::variance`.
    Body(GlobalId),
    /// The constructors of the former, by the same walk.
    Former(TypeConId),
}

/// The end of a block (`lang.md` 1.4): its levels are generalized once, over
/// one level context that every global and former of the block names.
///
/// The types the checker wrote in its terms join the graph first, since the
/// context reads them. Then its levels are named at their least, and the
/// context is read off what its check said of them. What tells two mentions
/// apart:
///
/// - of a definition with a body, the levels its body names outside a
///   proof, and each level of a lemma or of a name of the library the
///   checker knows;
/// - of an `external`, none;
/// - of a `type`, the levels a field or a result of a constructor names
///   outside a proof.
///
/// A block that makes a cell of static memory or an access to one is
/// generalized in no level: the levels it made are levels of the program.
/// Each context also holds the constraints the block's check put between
/// levels of no context: those hold for the whole program.
///
/// # Cost
///
/// One pass of [`lus_core::check::written::check_group`] over the globals,
/// one walk of their terms and of the telescopes of the formers, and two
/// [`lus_core::level::LevelGraph::read_through`] of the constraints the
/// block added.
///
/// # Called by
///
/// `crate::top::attempts_short`.
pub fn close<'r>(ctx: &mut Ctx<'_, 'r>, block: &Block) -> Elab<'r, ()> {
    // A reading starts a path read through at the lowest level, so it is
    // made before any reading.
    let lowest = ctx.levels_mut().bottom();
    ctx.cx_mut().signature_mut().set_lowest(lowest);
    written_levels(ctx, &block.globals)?;
    freeze(ctx, block)?;
    let Some(&first) = block.globals.first() else {
        return Ok(());
    };
    // A cell of static memory is one place every mention reads and writes,
    // so the levels its type names are levels of the program: one at every
    // mention, in no instance (`lang.md` 1.4).
    let program = program_levels(ctx, block)?;
    if std::env::var_os("LUS_LEVEL_TRACE").is_some() && !program.is_empty() {
        eprintln!(
            "LUSPROGRAM {:?} {:?}",
            block.globals.first().map(|g| g.index()),
            program.iter().map(|l| l.index()).collect::<Vec<_>>()
        );
    }
    let signature = ctx.cx().signature();
    // A name the library knows keeps the terms the checker reads it by.
    let known = block
        .globals
        .iter()
        .any(|&global| signature.builtins().known_of(global).is_some());
    let renamed = match !known {
        true => minimize(ctx, block, &program)?,
        false => std::collections::BTreeMap::new(),
    };
    // The marks the block wrote read their instances at the levels its terms
    // name now: each level of an instance resolved, then named anew.
    {
        let (cx, levels) = ctx.core_mut();
        levels.rename_marks(cx, block.window.levels, &renamed)?;
    }
    let context = read_block(ctx, block, first, &program)?;
    if std::env::var_os("LUS_LEVEL_TRACE").is_some() {
        let signature = ctx.cx().signature();
        let store = ctx.cx().store();
        let mut owned = std::collections::BTreeMap::new();
        for index in 0..signature.context_count() {
            let id = lus_term::ids::ContextId::new(index);
            if let Some(other) = signature.context(id) {
                for &level in other.levels.iter().chain(&other.inner) {
                    owned.insert(level, index);
                }
            }
        }
        let mut roots = Vec::new();
        for &global in &block.globals {
            if let Some(decl) = signature.global(global) {
                roots.push(decl.ty);
                roots.extend(decl.body());
            }
        }
        for &(former, _) in &block.formers {
            let (outer, fields) = lus_core::instance::former_parts(store, signature, former)?;
            roots.extend(outer);
            roots.extend(fields);
        }
        let (named, held) = lus_core::instance::levels_of(store, signature, &roots, Skip::Nothing)?;
        let foreign: Vec<(u32, u32)> = named
            .iter()
            .chain(&held)
            .filter_map(|level| owned.get(level).map(|owner| (level.index(), *owner)))
            .collect();
        if !foreign.is_empty() {
            eprintln!("LUSFOREIGNTERM {} {:?}", first.index(), foreign);
        }
        let mine: BTreeSet<GlobalId> = block.globals.iter().copied().collect();
        let mut seen = BTreeSet::new();
        let mut todo = roots.clone();
        let mut empty = Vec::new();
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            let Some(node) = store.term(id) else { continue };
            let owner = match node {
                Term::Global(global, range) if range.is_empty() => Some(global),
                Term::TypeCon(former, range) if range.is_empty() => signature.former_global(former),
                Term::Ctor(ctor, range) if range.is_empty() => signature
                    .ctor(ctor)
                    .and_then(|data| signature.former_global(data.type_con)),
                _ => None,
            };
            if let Some(owner) = owner
                && !mine.contains(&owner)
                && signature
                    .level_context(owner)
                    .is_some_and(|c| !c.levels.is_empty())
            {
                empty.push((owner.index(), id.index()));
            }
            if let Term::Decided(decided) = node
                && let Some(data) = store.decided(decided)
            {
                todo.push(data.goal);
            }
            let _ = lus_term::children::each_child(store, signature, node, &mut |child| {
                todo.push(child.term)
            });
        }
        if !empty.is_empty() {
            eprintln!("LUSEMPTYTERM {} {:?}", first.index(), empty);
        }
        let edges: Vec<(u32, u32, u32)> = context
            .edges
            .iter()
            .chain(&context.within)
            .flat_map(|&(a, b, _)| [a, b])
            .filter_map(|level| owned.get(&level).map(|owner| (level.index(), *owner, 0)))
            .collect();
        if !edges.is_empty() {
            eprintln!("LUSFOREIGNEDGE {} {:?}", first.index(), edges);
        }
    }
    if std::env::var_os("LUS_LEVEL_TRACE").is_some() {
        lus_core::level::DEBUG_OWNED.with(|owned| {
            owned
                .borrow_mut()
                .0
                .extend(context.levels.iter().chain(&context.inner).copied())
        });
    }
    if std::env::var_os("LUS_LEVEL_TRACE").is_some() {
        let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
        let lowest = ctx.levels().lowest();
        for &global in &block.globals {
            let Some(decl) = signature.global(global) else {
                continue;
            };
            let roots: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
            let (named, held) =
                lus_core::instance::levels_of(store, signature, &roots, Skip::Nothing)?;
            let lost: Vec<u32> = named
                .iter()
                .chain(&held)
                .filter(|&&level| {
                    Some(level) != lowest
                        && context.levels.binary_search(&level).is_err()
                        && context.inner.binary_search(&level).is_err()
                        && !program.contains(&level)
                        && level.index() >= block.window.levels
                })
                .map(|level| level.index())
                .collect();
            if !lost.is_empty() {
                eprintln!(
                    "LUSLOST {} window={} {:?}",
                    global.index(),
                    block.window.levels,
                    lost
                );
            }
        }
    }
    let (contexts, of_global, of_former) = per_member(ctx, block, context)?;
    let signature = ctx.cx_mut().signature_mut();
    let mut ids = Vec::with_capacity(contexts.len());
    for mut context in contexts {
        context.block = ids.first().copied();
        ids.push(signature.add_context(context));
    }
    for (&global, &at) in block.globals.iter().zip(&of_global) {
        if let Some(&id) = ids.get(at) {
            signature.set_context(global, id);
        }
    }
    for (&(former, global), &at) in block.formers.iter().zip(&of_former) {
        if let (Some(global), Some(&id)) = (global.or(Some(first)), ids.get(at)) {
            signature.set_former_context(former, global, id);
        }
    }
    Ok(())
}

/// The contexts of the members of `block`, read off the context of the
/// whole block (`lang.md` 1.4, `docs/compiler.md` 3.3): a mention of a
/// member writes the levels its own type names and the mark of the block,
/// and every other level of the block is an inner level of the mention,
/// read at its mark. Members that write the same levels share one context.
/// Gives the contexts, the first one first, and the place of the context of
/// each global and of each former of the block, in their order.
///
/// # Cost
///
/// One walk of the type of each member, and for each context but the
/// first one, one [`lus_core::instance::scheme`] of the block's constraints
/// on a graph of their own.
#[allow(clippy::type_complexity)]
fn per_member<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: &Block,
    mut whole: lus_term::level::LevelContext,
) -> Elab<'r, (Vec<lus_term::level::LevelContext>, Vec<usize>, Vec<usize>)> {
    use std::collections::BTreeMap;
    let (members, _) = members(ctx, block)?;
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let block_levels: BTreeSet<LevelId> = whole.levels.iter().copied().collect();
    // What each member's own type names among the levels of the block: the
    // globals in order, then the formers by id, as `members` gives them.
    let mut written: Vec<BTreeSet<LevelId>> = Vec::with_capacity(members.len());
    for member in &members {
        let named =
            lus_core::instance::levels_of(store, signature, &member.typed, Skip::Nothing)?.0;
        written.push(named.intersection(&block_levels).copied().collect());
    }
    let sorted: Vec<TypeConId> = block
        .formers
        .iter()
        .map(|(id, _)| *id)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let globals = block.globals.len();
    let without_mark: BTreeSet<LevelId> = block_levels
        .iter()
        .copied()
        .filter(|&level| Some(level) != whole.mark)
        .collect();
    // A member that writes every level of the block reads the block as it
    // is; any other needs the mark, to read the rest at.
    let all = written.iter().all(|levels| *levels == without_mark)
        || std::env::var_os("LUS_NO_SPLIT").is_some();
    if all {
        let formers = block.formers.len();
        return Ok((vec![whole], vec![0; block.globals.len()], vec![0; formers]));
    }
    let variance: BTreeMap<LevelId, Variance> = whole
        .levels
        .iter()
        .copied()
        .zip(whole.variance.iter().copied())
        .collect();
    let mark = match whole.mark {
        Some(mark) => mark,
        None => {
            let mark = ctx.fresh_level();
            let at = whole.levels.partition_point(|&level| level < mark);
            whole.levels.insert(at, mark);
            whole.variance.insert(at, Variance::Irrelevant);
            whole.mark = Some(mark);
            mark
        }
    };
    let every: BTreeSet<LevelId> = whole.levels.iter().chain(&whole.inner).copied().collect();
    let mut contexts: Vec<lus_term::level::LevelContext> = Vec::new();
    let mut by_levels: BTreeMap<Vec<LevelId>, usize> = BTreeMap::new();
    let mut places = Vec::with_capacity(written.len());
    for levels in written {
        let mut levels: Vec<LevelId> = levels.into_iter().chain([mark]).collect();
        levels.sort_unstable();
        levels.dedup();
        if let Some(&at) = by_levels.get(&levels) {
            places.push(at);
            continue;
        }
        let edges = project(&whole.within, &levels, &every, ctx.levels().lowest());
        let inner: Vec<LevelId> = every
            .iter()
            .copied()
            .filter(|level| levels.binary_search(level).is_err())
            .collect();
        let context = lus_term::level::LevelContext {
            variance: levels
                .iter()
                .map(|level| variance.get(level).copied().unwrap_or_default())
                .collect(),
            levels: levels.clone(),
            edges,
            inner,
            mark: Some(mark),
            within: whole.within.clone(),
            aliases: whole.aliases.clone(),
            block: None,
            held: whole
                .held
                .iter()
                .copied()
                .filter(|level| levels.binary_search(level).is_err())
                .collect(),
        };
        by_levels.insert(levels, contexts.len());
        places.push(contexts.len());
        contexts.push(context);
    }
    let of_global = places
        .get(..globals)
        .map(<[usize]>::to_vec)
        .unwrap_or_default();
    // `members` gives the formers by id; the block lists them in its order.
    let of_former = block
        .formers
        .iter()
        .map(|(id, _)| {
            sorted
                .binary_search(id)
                .ok()
                .and_then(|at| places.get(globals + at).copied())
                .unwrap_or(0)
        })
        .collect();
    Ok((contexts, of_global, of_former))
}

/// The constraints `within` states, read onto `levels`: each constraint
/// between two of them, or between one of them and a level outside `every`,
/// along a path through the other levels of `every`, with the most steps
/// of such a path (`lang.md` 1.4). It is what a mention that writes `levels`
/// must satisfy, the rest read through at its mark. Every level is at least
/// `lowest`, so a path from a level nothing bounds from below starts there.
///
/// # Cost
///
/// One [`lus_core::instance::scheme`] of `within` on a graph of its own:
/// linear in its edges, with a lookup of each level.
fn project(
    within: &[(LevelId, LevelId, u32)],
    levels: &[LevelId],
    every: &BTreeSet<LevelId>,
    lowest: Option<LevelId>,
) -> Vec<(LevelId, LevelId, u32)> {
    use std::collections::BTreeMap;
    let mut graph = lus_core::level::LevelGraph::new();
    let mut to: BTreeMap<LevelId, LevelId> = BTreeMap::new();
    let mut back: BTreeMap<LevelId, LevelId> = BTreeMap::new();
    let mut node = |graph: &mut lus_core::level::LevelGraph, level: LevelId| {
        *to.entry(level).or_insert_with(|| {
            let made = graph.fresh();
            back.insert(made, level);
            made
        })
    };
    let own: Vec<LevelId> = levels
        .iter()
        .map(|&level| node(&mut graph, level))
        .collect();
    for &(from, upper, steps) in within {
        let (a, b) = (node(&mut graph, from), node(&mut graph, upper));
        // The levels are this graph's own, so no edge is refused.
        let _ = graph.add_steps(a, b, steps, Origin::CHECKER);
    }
    if let Some(lowest) = lowest {
        let bottom = node(&mut graph, lowest);
        for &level in every {
            let at = node(&mut graph, level);
            let _ = graph.add_steps(bottom, at, 0, Origin::CHECKER);
        }
    }
    let outside: BTreeSet<LevelId> = to
        .iter()
        .filter(|(level, _)| !every.contains(level))
        .map(|(_, &made)| made)
        .collect();
    let read = lus_core::instance::scheme(&graph, own, 0, 0, &outside, false);
    read.edges
        .into_iter()
        .filter_map(|(from, upper, steps)| Some((*back.get(&from)?, *back.get(&upper)?, steps)))
        // That the lowest level is below is no constraint.
        .filter(|&(from, _, steps)| !(Some(from) == lowest && steps == 0))
        .collect()
}

/// The terms of `block`, what each global adds to its reading, and the
/// levels a decided hole names, which stay as they are at every mention.
fn members<'r>(ctx: &Ctx<'_, 'r>, block: &Block) -> Elab<'r, (Vec<Member>, BTreeSet<LevelId>)> {
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let formers: BTreeSet<TypeConId> = block.formers.iter().map(|(id, _)| *id).collect();
    let mut members = Vec::with_capacity(block.globals.len() + formers.len());
    let mut all = Vec::new();
    for &global in &block.globals {
        let decl = signature.global(global).ok_or(CoreError::BadId)?;
        let roots: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
        all.extend(roots.iter().copied());
        let named_type = block.formers.iter().any(|&(_, of)| of == Some(global));
        let lemma = signature.is_lemma(global);
        let known = signature.builtins().known_of(global).is_some();
        let member = if decl.kind == GlobalKind::Extern || named_type {
            // An `external` is one value at every level its mentions stand
            // at. A `type` is told apart by its fields, read below, and its
            // global by its body, its former applied to its parameters,
            // which are read nowhere.
            Member {
                typed: roots,
                body: Vec::new(),
                told: match named_type {
                    true => Told::Body(global),
                    false => Told::Nothing,
                },
            }
        } else if lemma {
            // A lemma never unfolds (`lang.md` 1.5), so a level only its
            // body names is no part of its instance, as Rocq keeps the
            // universes of an opaque body private: it is an inner level,
            // which no mention reads. The context still says what the check
            // of the body said of it. Each of its levels tells two mentions
            // apart.
            Member {
                typed: vec![decl.ty],
                body: decl.body().into_iter().collect(),
                told: Told::Every,
            }
        } else if known {
            // A name the library knows that is no lemma is read by its
            // terms, so each of its levels but the mark tells two mentions
            // apart.
            Member {
                typed: vec![decl.ty],
                body: decl.body().into_iter().collect(),
                told: Told::Every,
            }
        } else {
            // Two mentions of a definition are one term where the levels its
            // body names outside a proof are one: elsewhere the two bodies
            // differ in no place a rule reads (`lang.md` 1.4).
            Member {
                typed: vec![decl.ty],
                body: decl.body().into_iter().collect(),
                told: Told::Body(global),
            }
        };
        members.push(member);
    }
    for &former in &formers {
        let (outer, fields) = lus_core::instance::former_parts(store, signature, former)?;
        all.extend(outer.iter().copied());
        all.extend(fields.iter().copied());
        let mut typed = outer;
        typed.extend(fields.iter().copied());
        // A level a field names only in a proof is read by no value.
        members.push(Member {
            typed,
            body: Vec::new(),
            told: Told::Former(former),
        });
    }
    let held = lus_core::instance::levels_of(store, signature, &all, Skip::Nothing)?.1;
    Ok((members, held))
}

/// The context of `block`, whose first global is `first`, read off the
/// levels and constraints its check made (`lang.md` 1.4).
fn read_block<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: &Block,
    first: GlobalId,
    program: &BTreeSet<LevelId>,
) -> Elab<'r, lus_term::level::LevelContext> {
    let (members, held) = members(ctx, block)?;
    let typed: Vec<TermId> = members
        .iter()
        .flat_map(|m| m.typed.iter().copied())
        .collect();
    let body: Vec<TermId> = members
        .iter()
        .flat_map(|m| m.body.iter().copied())
        .collect();
    let mut context = read_global(ctx, block.window, first, (&typed, &body), held, program)?;
    // How each level is compared where two mentions meet, by one walk the
    // kernel runs again to check it (`lus_kernel::variance`). A mention of a
    // member of the block counts for nothing there.
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let in_block = |member: lus_kernel::variance::Member| match member {
        lus_kernel::variance::Member::Global(id) => block.globals.contains(&id),
        lus_kernel::variance::Member::Former(id) => block.formers.iter().any(|(own, _)| *own == id),
    };
    let mut parts = Vec::with_capacity(members.len());
    for member in &members {
        match member.told {
            Told::Nothing => {}
            Told::Every => parts.push(None),
            Told::Body(id) => {
                let of_former = block.formers.iter().any(|&(_, of)| of == Some(id));
                if let Some(found) =
                    lus_kernel::variance::of_global(store, signature, id, of_former, &in_block)?
                {
                    parts.push(Some(found));
                }
            }
            Told::Former(id) => parts.push(Some(lus_kernel::variance::of_former(
                store, signature, id, &in_block,
            )?)),
        }
    }
    context.variance = lus_kernel::variance::declared(&context, &parts);
    Ok(context)
}

/// The levels the types of the cells of static memory `block` makes name:
/// levels of the program, one at every mention, in no instance (`lang.md`
/// 1.4). The access to a cell names them too, and is polymorphic in its
/// other levels.
///
/// # Cost
///
/// One walk of the type of each cell the block makes.
fn program_levels<'r>(ctx: &Ctx<'_, 'r>, block: &Block) -> Elab<'r, BTreeSet<LevelId>> {
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let mut roots: Vec<TermId> = Vec::new();
    for &global in &block.globals {
        if signature.static_cell(global).is_some() {
            roots.push(signature.global(global).ok_or(CoreError::BadId)?.ty);
        }
    }
    if roots.is_empty() {
        return Ok(BTreeSet::new());
    }
    let (mut named, held) = lus_core::instance::levels_of(store, signature, &roots, Skip::Nothing)?;
    named.extend(held);
    let lowest = ctx.levels().lowest();
    named.retain(|&level| Some(level) != lowest && level.index() >= block.window.levels);
    Ok(named)
}

/// The levels `block` made, each named at the least it can be, as Rocq
/// minimizes the universes of a definition (`engine/univMinim.ml`), before
/// the context is read (`lang.md` 1.4):
///
/// - the levels of a cycle of `<=` are one level, named by a level made
///   before the block where one is among them, else one a type names;
/// - a level no constraint bounds from above is the greatest of its bounds
///   from below, each raised by its steps, and the lowest level where
///   nothing bounds it. With cumulativity the least solution of a level
///   bounded only from below is the most general one, so nothing is lost. A
///   level that the type of a binder names stays a level of its own: lower,
///   a definition would take fewer arguments. A field is a binder of its
///   constructor, and a parameter or an index of its former;
/// - a level the terms name only where it tells no two mentions apart is
///   put at its least even where a constraint bounds it from above.
///
/// A level that no term names can always be raised, so it bounds nothing
/// from above; the bounds from below are read through the levels no term
/// names. Each level named anew is made equal to its new name in the graph,
/// so the terms stay those the check accepted.
///
/// # Cost
///
/// One walk of the block's terms for their levels, one
/// [`lus_core::level::LevelGraph::read_through`] of its constraints, then,
/// where a level is named anew, one walk of each term to rename it.
fn minimize<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: &Block,
    program: &BTreeSet<LevelId>,
) -> Elab<'r, std::collections::BTreeMap<LevelId, LevelId>> {
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let mut roots: Vec<TermId> = Vec::new();
    let mut types: Vec<TermId> = Vec::new();
    let mut binders = BTreeSet::new();
    for &global in &block.globals {
        let decl = signature.global(global).ok_or(CoreError::BadId)?;
        roots.push(decl.ty);
        roots.extend(decl.body());
        types.push(decl.ty);
        binders.extend(binder_levels(ctx, decl.ty)?);
    }
    let mut own_levels = Vec::new();
    for &(former, _) in &block.formers {
        let data = signature.type_con(former).ok_or(CoreError::BadId)?;
        own_levels.push(data.own_level);
        let (outer, fields) = lus_core::instance::former_parts(store, signature, former)?;
        let mut kept = outer;
        kept.extend(fields);
        binders.extend(
            lus_core::instance::relevant_levels_of(store, signature, &kept, Skip::Nothing)?.0,
        );
        roots.extend(kept);
    }
    let mut named = lus_core::instance::levels_of(store, signature, &roots, Skip::Nothing)?.0;
    named.extend(own_levels.iter().copied());
    let typed = lus_core::instance::levels_of(store, signature, &types, Skip::Nothing)?.0;
    let mut read = told_apart(ctx, &roots)?;
    read.extend(own_levels);
    let origin = types
        .first()
        .and_then(|&ty| ctx.cx().store().origin(ty))
        .unwrap_or(Origin::CHECKER);
    let renamed = least_levels(
        ctx,
        (block.window, program),
        (&named, &typed, &binders, &read),
        origin,
    )?;
    if renamed.is_empty() {
        return Ok(renamed);
    }
    for &global in &block.globals {
        rename_statement(ctx, global, &renamed)?;
    }
    for &(former, _) in &block.formers {
        rename_former(ctx, former, &renamed)?;
    }
    Ok(renamed)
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
    (window, program): (Window, &BTreeSet<LevelId>),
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
    // A level of the program is one at every mention: it is no level the
    // block made, and stays as it is.
    let made = |level: LevelId| {
        level.index() >= window.levels && Some(level) != lowest && !program.contains(&level)
    };
    // A mark, and an inner level of a mention the statement gave a level,
    // stay as they are: they name what a mention reads (`lang.md` 1.4).
    let mut binders = binders.clone();
    binders.extend(ctx.levels().marks_from(window.levels));
    binders.extend(
        ctx.levels()
            .inners_from(window.levels, window.inners)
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
/// globals of a block (`lang.md` 1.4). They join the graph before any level
/// of the block is named at its least, so that minimizing keeps every bound
/// they put.
///
/// # Cost
///
/// One [`lus_core::check::written::check_group`] over those bodies.
fn written_levels<'r>(ctx: &mut Ctx<'_, 'r>, globals: &[GlobalId]) -> Elab<'r, ()> {
    let (cx, levels) = ctx.core_mut();
    match lus_core::check::written::check_group(cx, levels, globals) {
        // A mention the checker wrote with no instance is a fault of the
        // compiler.
        Err(CoreError::NoInstance) => Err(CoreError::NoInstance.into()),
        // A body the checker cannot read here is one a pass over the core
        // reports.
        _ => Ok(()),
    }
}

/// The inner levels the terms of `block` name, each put at its level of the
/// graph: a term the run keeps names no inner level (`lang.md` 1.4).
///
/// # Cost
///
/// One walk of the terms of each global and former of the block, and where
/// one names an inner level, one walk of each to rename it.
fn freeze<'r>(ctx: &mut Ctx<'_, 'r>, block: &Block) -> Elab<'r, ()> {
    let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
    let globals = &block.globals;
    let formers: Vec<TypeConId> = block.formers.iter().map(|(id, _)| *id).collect();
    let mut roots: Vec<TermId> = Vec::new();
    for &global in globals {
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
        let to = levels.resolve(cx, name)?;
        if to.is_named() && std::env::var_os("LUS_LEVEL_TRACE").is_some() {
            eprintln!(
                "LUSUNRESOLVED {:?} {} -> {} inner={:?} written={:?}",
                block.globals.first().map(|g| g.index()),
                name.index(),
                to.index(),
                cx.inner_parts(name).map(|(a, b)| (a.index(), b.index())),
                cx.instance_parts(name).map(|(_, a, b)| (a, b)),
            );
        }
        renamed.insert(name, to);
    }
    for &global in globals {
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

/// The context of the block begun at `window`, whose first global is
/// `global` (`lang.md` 1.4). Its levels are those `typed` names, the terms
/// a mention reads at its instance, but for the marks of the mentions the
/// block wrote and the levels its check gave the inner levels of those:
/// each of these names a mention, and is read anew at the mark of each
/// mention of the block. So are the levels `body` names that `typed` does
/// not. These are its inner levels, which a mention writes none of; where
/// it has one, a mark is a level of the context too. `held` are the levels
/// a decided hole names, which are inner levels too. The variance is left
/// irrelevant for the caller to set.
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
    program: &BTreeSet<LevelId>,
) -> Elab<'r, lus_term::level::LevelContext> {
    let typed = typed_roots;
    let lowest = ctx.levels().lowest();
    // A level of the program is no level of the context (`lang.md` 1.4).
    let made = |level: LevelId| {
        level.index() >= window.levels && Some(level) != lowest && !program.contains(&level)
    };
    // The mentions the statement wrote, and the inner levels of each that
    // its check gave a level, by their path out to the mention.
    let written = ctx.levels_mut().marks_written(window.levels, global);
    let marks: BTreeSet<LevelId> = written.iter().map(|(mark, _)| *mark).collect();
    let mut aliases: Vec<(Vec<LevelId>, LevelId)> = Vec::new();
    for ((mark, level), node) in ctx.levels().inners_from(window.levels, window.inners) {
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
    let in_body = lus_core::instance::levels_of(store, signature, body, Skip::Nothing)?.0;
    // The levels named only inside a proof, which no rule reads.
    let held_only: Vec<LevelId> = held
        .iter()
        .copied()
        .filter(|&level| made(level) && !typed.contains(&level) && !in_body.contains(&level))
        .collect();
    let mut inner: BTreeSet<LevelId> = in_body
            .into_iter()
            .filter(|&level| made(level))
            .chain(typed.iter().copied())
            .filter(|level| {
                marks.contains(level) || aliased.contains(level) || !typed.contains(level)
            })
            .collect();
    inner.extend(aliased.iter().copied());
    // A level only a decided hole names is an inner level: the context
    // declares what the check said of it, and a mention reads it at its
    // mark, as any level a mention writes none of.
    inner.extend(
        held.iter()
            .copied()
            .filter(|&level| made(level) && !typed.contains(&level)),
    );
    if std::env::var_os("LUS_LEVEL_TRACE").is_some() {
        let bad = |set: &BTreeSet<LevelId>| {
            set.iter()
                .filter(|level| level.is_named())
                .map(|level| level.index())
                .collect::<Vec<_>>()
        };
        let (store, signature) = (ctx.cx().store(), ctx.cx().signature());
        let body_levels = lus_core::instance::levels_of(store, signature, body, Skip::Nothing)?.0;
        let typed_levels =
            lus_core::instance::levels_of(store, signature, typed_roots, Skip::Nothing)?.0;
        eprintln!(
            "LUSPLACE {} typed={:?} body={:?} held={:?} aliased={:?}",
            global.index(),
            bad(&typed_levels),
            bad(&body_levels),
            bad(&held),
            bad(&aliased)
        );
    }
    let typed: BTreeSet<LevelId> = typed.difference(&inner).copied().collect();
    let mark = match inner.is_empty() {
        true => None,
        false => Some(ctx.fresh_level()),
    };
    let own: Vec<LevelId> = typed.iter().copied().chain(mark).collect();
    let both: Vec<LevelId> = {
        let mut both: Vec<LevelId> = own.iter().copied().chain(inner.iter().copied()).collect();
        both.sort_unstable();
        both
    };
    let first_edge = window.edges as usize;
    // A path is read through no level of the program: what the block says
    // of one is said of the program.
    let mut scheme =
        lus_core::instance::scheme(ctx.levels(), own, window.levels, first_edge, program, false);
    let within =
        lus_core::instance::scheme(ctx.levels(), both, window.levels, first_edge, program, true);
    scheme.held = held_only
        .into_iter()
        .filter(|level| inner.contains(level))
        .collect();
    scheme.inner = inner.into_iter().collect();
    scheme.mark = mark;
    scheme.within = within.edges;
    aliases.sort();
    aliases.dedup_by(|one, other| one.0 == other.0);
    scheme.aliases = aliases;
    Ok(scheme)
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
