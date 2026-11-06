//! Level polymorphism (`lang.md` 1.4): the levels a definition holds as its
//! own, the constraints its check put on them, and a copy of the definition
//! at new levels.
//!
//! A definition is checked once. Its own levels are those its type and its
//! body name and nothing else of the program names. Its scheme is what its
//! check said of them: each constraint between two of them, or between one
//! of them and a level of the rest of the program, read through the levels
//! the check made and left in no term. An instance is the definition with its
//! own levels renamed to new ones, its scheme copied onto them, and every
//! mention of itself renamed to the instance. A cycle through `<` among the
//! copies is a cycle of the definition, so the copy keeps what the check
//! proved and nothing more.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::children::{each_child, map_children};
use crate::components::components;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::Cx;
use crate::ids::{GlobalId, LevelId, TermId};
use crate::level::{LevelEdge, LevelGraph};
use crate::signature::Signature;
use crate::store::Terms;
use crate::term::Term;

/// What the check of a definition said of its own levels.
///
/// # Invariants
///
/// `own` is sorted and holds no level twice. Each edge has at least one end
/// in `own`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Scheme {
    /// The levels of the definition: the ones an instance renames.
    pub own: Vec<LevelId>,
    /// `(from, to, strict)`: `from < to` when strict, `from <= to` otherwise.
    pub edges: Vec<(LevelId, LevelId, bool)>,
    /// The copies of other definitions that the check made for this one, and
    /// that no other term names: their levels are among `own`, so a copy of
    /// this definition makes a copy of each of them too.
    pub inner: Vec<GlobalId>,
}

/// A definition at levels of its own: which definition, and the level each
/// own level of it is renamed to.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Instance {
    /// The definition it is a copy of.
    pub base: GlobalId,
    /// Each own level of `base`, with the level of the copy, sorted by the
    /// first.
    pub levels: Vec<(LevelId, LevelId)>,
}

/// The levels the sorts of `roots` name, each node read once: those of the
/// terms in `named`, and those of the goals and hypotheses of decided holes
/// in `held`, which a copy cannot rename.
///
/// # Cost
///
/// One walk of the terms as a graph: each node of the store is read once,
/// through a set of the nodes seen.
pub fn levels_of<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    roots: &[TermId],
    named: &mut BTreeSet<LevelId>,
    held: &mut BTreeSet<LevelId>,
) -> Result<(), CoreError> {
    let mut seen: BTreeSet<(TermId, bool)> = BTreeSet::new();
    let mut todo: Vec<(TermId, bool)> = roots.iter().map(|&root| (root, false)).collect();
    while let Some((id, in_hole)) = todo.pop() {
        if !seen.insert((id, in_hole)) {
            continue;
        }
        let node = store.term(id).ok_or(CoreError::BadId)?;
        match node {
            Term::Sort(level, _) if in_hole => {
                held.insert(level);
            }
            Term::Sort(level, _) => {
                named.insert(level);
            }
            Term::Decided(decided) => {
                let data = store.decided(decided).ok_or(CoreError::BadId)?;
                todo.push((data.goal, true));
                todo.extend(
                    store
                        .terms(data.hypotheses)
                        .iter()
                        .map(|&term| (term, true)),
                );
            }
            _ => each_child(store, signature, node, &mut |child| {
                todo.push((child.term, in_hole));
            })?,
        }
    }
    Ok(())
}

/// The levels the sorts of `roots` name outside a proof. A decided hole, an
/// `ap` and the proof a cast is along are skipped: no rule reads a proof, and
/// the equality a cast is along is at every level (`lang.md` 1.4, 1.5).
///
/// # Cost
///
/// One walk of the terms as a graph, each node read once.
pub fn levels_read<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    roots: &[TermId],
) -> Result<BTreeSet<LevelId>, CoreError> {
    let mut found = BTreeSet::new();
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo: Vec<TermId> = roots.to_vec();
    while let Some(id) = todo.pop() {
        if !seen.insert(id) {
            continue;
        }
        let node = store.term(id).ok_or(CoreError::BadId)?;
        match node {
            Term::Sort(level, _) => {
                found.insert(level);
            }
            Term::Decided(_) | Term::Ap(_) => {}
            Term::Cast(range) => {
                // From, to, the proof, the value: all but the proof.
                let parts = store.terms(range);
                todo.extend(
                    parts
                        .iter()
                        .enumerate()
                        .filter(|(at, _)| *at != 2)
                        .map(|(_, &part)| part),
                );
            }
            _ => each_child(store, signature, node, &mut |child| todo.push(child.term))?,
        }
    }
    Ok(found)
}

/// The scheme of a definition whose check made the levels from
/// `first_level` and the edges from `first_edge` of `graph`: `own` are its
/// own levels, and `kept` the levels made since that some other term names,
/// which stay as they are in every copy. Every other level made since is the
/// check's own and stands in no term, so a path through such levels is one
/// edge of the scheme, strict when one edge of it is.
///
/// # Cost
///
/// Two searches from each own level over the edges made since `first_edge`,
/// one forward and one backward, each through the levels of the check only:
/// the own levels times those edges, at most.
pub fn scheme(
    graph: &LevelGraph,
    own: Vec<LevelId>,
    first_level: u32,
    first_edge: usize,
    kept: &BTreeSet<LevelId>,
    inner: Vec<GlobalId>,
) -> Scheme {
    let mine: BTreeSet<LevelId> = own.iter().copied().collect();
    // The lowest level is one at every use, even where the check made it.
    let bottom = graph.lowest();
    let between = |level: LevelId| {
        level.index() >= first_level
            && !mine.contains(&level)
            && !kept.contains(&level)
            && Some(level) != bottom
    };
    let window = graph.edges().get(first_edge..).unwrap_or(&[]);
    let mut forward: BTreeMap<LevelId, Vec<(LevelId, bool)>> = BTreeMap::new();
    let mut backward: BTreeMap<LevelId, Vec<(LevelId, bool)>> = BTreeMap::new();
    for edge in window {
        forward
            .entry(edge.from)
            .or_default()
            .push((edge.to, edge.strict));
        backward
            .entry(edge.to)
            .or_default()
            .push((edge.from, edge.strict));
    }
    let mut found: BTreeMap<(LevelId, LevelId), bool> = BTreeMap::new();
    let mut note = |from: LevelId, to: LevelId, strict: bool| {
        let slot = found.entry((from, to)).or_insert(false);
        *slot |= strict;
    };
    for &start in &own {
        for (end, strict) in reached(&forward, start, &between) {
            note(start, end, strict);
        }
        for (end, strict) in reached(&backward, start, &between) {
            // A path between two own levels is found forward from the
            // first.
            if !mine.contains(&end) {
                note(end, start, strict);
            }
        }
    }
    Scheme {
        own,
        inner,
        edges: found
            .into_iter()
            .map(|((from, to), strict)| (from, to, strict))
            .collect(),
    }
}

/// The levels past `start` along `next` that `between` does not hold, each
/// with whether a path to it through levels `between` holds goes through a
/// strict edge. A level reached both ways is given twice.
fn reached(
    next: &BTreeMap<LevelId, Vec<(LevelId, bool)>>,
    start: LevelId,
    between: &dyn Fn(LevelId) -> bool,
) -> Vec<(LevelId, bool)> {
    let mut seen: BTreeSet<(LevelId, bool)> = BTreeSet::new();
    let mut queue: VecDeque<(LevelId, bool)> = VecDeque::new();
    let mut out = Vec::new();
    queue.push_back((start, false));
    while let Some((at, strict)) = queue.pop_front() {
        for &(to, step) in next.get(&at).map(Vec::as_slice).unwrap_or(&[]) {
            let strict = strict || step;
            if !seen.insert((to, strict)) {
                continue;
            }
            if between(to) {
                queue.push_back((to, strict));
            } else {
                out.push((to, strict));
            }
        }
    }
    out
}

/// The levels one mention of a declaration stands at, where every mention
/// stands at levels of its own (`lang.md` 1.4): a new level for each level
/// of `scheme.own`, with the constraints of the scheme put on the new ones.
/// A level the scheme does not hold is not in the map, and stays.
///
/// # Cost
///
/// One new level for each own level, and one constraint for each edge of
/// the scheme.
pub fn mention(
    graph: &mut LevelGraph,
    scheme: &Scheme,
    origin: crate::ids::Origin,
) -> Result<BTreeMap<LevelId, LevelId>, CoreError> {
    let levels: BTreeMap<LevelId, LevelId> = scheme
        .own
        .iter()
        .map(|&level| (level, graph.fresh()))
        .collect();
    let at = |level: LevelId| *levels.get(&level).unwrap_or(&level);
    for &(from, to, strict) in &scheme.edges {
        match strict {
            true => graph.add_lt(at(from), at(to), origin)?,
            false => graph.add_le(at(from), at(to), origin)?,
        }
    }
    Ok(levels)
}

/// The terms of the statement of the former `id` that name its levels: its
/// parameters and indices, and the fields and the result of each of its
/// constructors. The first are what its mentions read; the second are what
/// its values are read at, so a level they name is held: one at every
/// mention (`lang.md` 1.4).
pub fn former_parts<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    id: crate::ids::TypeConId,
) -> Result<(Vec<TermId>, Vec<TermId>), CoreError> {
    let decl = signature.type_con(id).ok_or(CoreError::BadId)?;
    let binder_types = |telescope| {
        store
            .telescope(telescope)
            .map(|binders| binders.iter().map(|binder| binder.ty).collect::<Vec<_>>())
            .ok_or(CoreError::BadId)
    };
    let mut outer = binder_types(decl.params)?;
    outer.extend(binder_types(decl.indices)?);
    let mut inner = Vec::new();
    for &ctor in &decl.ctors {
        let data = signature.ctor(ctor).ok_or(CoreError::BadId)?;
        inner.extend(binder_types(data.fields)?);
        inner.extend(store.terms(data.result_indices).iter().copied());
    }
    Ok((outer, inner))
}

/// A copy of `term` with each level of `levels` renamed, and each mention of
/// a global of `names` made a mention of the global it maps to. A node with
/// nothing renamed in it is given back as it was.
///
/// # Cost
///
/// One walk of `term` as a graph, each node once through a memo, and one new
/// node for each node that changes.
pub fn rename<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    levels: &BTreeMap<LevelId, LevelId>,
    names: &BTreeMap<GlobalId, GlobalId>,
) -> Result<TermId, CoreError> {
    let mut memo = BTreeMap::new();
    rename_at(cx, term, levels, names, &mut memo, 0)
}

fn rename_at<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    levels: &BTreeMap<LevelId, LevelId>,
    names: &BTreeMap<GlobalId, GlobalId>,
    memo: &mut BTreeMap<TermId, TermId>,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    if let Some(&done) = memo.get(&term) {
        return Ok(done);
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    let renamed = match node {
        Term::Sort(level, class) => levels.get(&level).map(|&to| Term::Sort(to, class)),
        Term::Global(global) => names.get(&global).map(|&to| Term::Global(to)),
        _ => {
            let mut one = |cx: &mut Cx<'r>, child: crate::children::Child| {
                rename_at(cx, child.term, levels, names, memo, rec.saturating_add(1))
            };
            map_children(cx, node, &mut one)?
        }
    };
    let made = match renamed {
        Some(node) => {
            let origin = cx.store().origin(term).ok_or(CoreError::BadId)?;
            cx.store_mut().add(node, origin)
        }
        None => term,
    };
    memo.insert(term, made);
    Ok(made)
}

/// When `left` and `right` are one definition, or copies of one, the levels
/// they stand at that are not the same: for each own level of the
/// definition, the level each of them renames it to. Equal there, the two
/// are one term (`lang.md` 1.4). `None` when they are two definitions.
///
/// # Cost
///
/// A lookup of each in the copies of the signature, and one pass over the
/// own levels of the definition.
pub fn one_definition(
    signature: &Signature,
    left: GlobalId,
    right: GlobalId,
) -> Option<Vec<(LevelId, LevelId)>> {
    if left == right {
        return Some(Vec::new());
    }
    let (one, other) = (signature.instance(left), signature.instance(right));
    if signature.base_of(left) != signature.base_of(right) {
        return None;
    }
    let renamed = |instance: Option<&Instance>, level: LevelId| {
        instance
            .and_then(|instance| instance.levels.iter().find(|&&(from, _)| from == level))
            .map_or(level, |&(_, to)| to)
    };
    let own = one.or(other)?.levels.iter().map(|&(from, _)| from);
    Some(
        own.map(|level| (renamed(one, level), renamed(other, level)))
            .filter(|(mine, theirs)| mine != theirs)
            .collect(),
    )
}

/// True when the edges of `graph` from `first_edge` on close a cycle through
/// a `<` (`lang.md` 1.4), the lowest level among its levels. Every level of
/// such a cycle that misses the lowest level is reached from the end of one
/// of those edges, so only what they reach is read.
///
/// # Cost
///
/// One search forward from the ends of the new edges, over the levels they
/// reach and the edges leaving those; when one of the new edges starts among
/// them, the strongly connected components of what was reached.
pub fn closes_cycle(graph: &LevelGraph, first_edge: usize) -> bool {
    if graph.closes_through_bottom(first_edge) {
        return true;
    }
    let window = graph.edges().get(first_edge..).unwrap_or(&[]);
    let mut place: BTreeMap<LevelId, usize> = BTreeMap::new();
    let mut order: Vec<LevelId> = Vec::new();
    let mut todo: Vec<LevelId> = Vec::new();
    let mut reach = |level: LevelId, todo: &mut Vec<LevelId>| {
        if let std::collections::btree_map::Entry::Vacant(slot) = place.entry(level) {
            slot.insert(order.len());
            order.push(level);
            todo.push(level);
        }
    };
    for edge in window {
        reach(edge.to, &mut todo);
    }
    while let Some(at) = todo.pop() {
        for edge in graph.leaving(at) {
            reach(edge.to, &mut todo);
        }
    }
    if !window.iter().any(|edge| place.contains_key(&edge.from)) {
        return false;
    }
    let inside: Vec<&LevelEdge> = order.iter().flat_map(|&at| graph.leaving(at)).collect();
    let mut targets: Vec<Vec<usize>> = vec![Vec::new(); order.len()];
    for edge in &inside {
        if let (Some(&from), Some(&to)) = (place.get(&edge.from), place.get(&edge.to))
            && let Some(list) = targets.get_mut(from)
        {
            list.push(to);
        }
    }
    let mut component = vec![usize::MAX; order.len()];
    for (number, members) in components(order.len(), &targets).into_iter().enumerate() {
        for member in members {
            if let Some(slot) = component.get_mut(member) {
                *slot = number;
            }
        }
    }
    let of = |level: LevelId| place.get(&level).and_then(|&at| component.get(at).copied());
    let touched: BTreeSet<usize> = window.iter().filter_map(|edge| of(edge.from)).collect();
    inside.iter().any(|edge| {
        edge.strict
            && of(edge.from)
                .is_some_and(|from| of(edge.to) == Some(from) && touched.contains(&from))
    })
}
