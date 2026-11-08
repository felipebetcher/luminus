//! Level polymorphism (`lang.md` 1.4): the levels a global holds as its
//! own, the constraints its check put on them, and the levels a mention of
//! it stands at.
//!
//! A global is checked once, at its own levels. Its scheme is what its check
//! said of them: each constraint between two of them, or between one of
//! them and a level of the rest of the program, read through the levels the
//! check made and left in no term. A mention of a definition carries an
//! instance, one level for each own level, under the scheme; its body and
//! its type are read with each own level at the level of the instance, and
//! nothing is copied. A mention of an `external`, of the name of a `type`,
//! of a former or of a constructor writes no level: each typing of it gives
//! its own levels new ones.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::children::{each_child, map_children};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::Cx;
use crate::ids::{LevelId, TermId};
use crate::level::LevelGraph;
use crate::signature::Signature;
use crate::store::Terms;
use crate::term::Term;

/// What the check of a global said of its own levels, and how a mention of
/// it reads them.
///
/// # Invariants
///
/// `own` is sorted and holds no level twice. Each edge has at least one end
/// in `own`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Scheme {
    /// The levels of the global: the ones a mention renames.
    pub own: Vec<LevelId>,
    /// `(from, to, strict)`: `from < to` when strict, `from <= to` otherwise.
    pub edges: Vec<(LevelId, LevelId, bool)>,
    /// How a mention stands at levels of its own.
    pub mention: Mention,
    /// The own levels a field or a result of a constructor names, of a
    /// `type`: two mentions of it are one type where these are one
    /// (`lang.md` 1.4). Sorted; empty for any other declaration.
    pub kept: Vec<LevelId>,
}

/// How a mention of a global with a scheme stands at levels of its own
/// (`lang.md` 1.4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mention {
    /// The mention writes an instance, one sort for each own level, which
    /// its body and its type are read at: a definition.
    Instance,
    /// The mention writes none, and each typing of it gives each own level
    /// a new level: an `external`, the name of a `type`, a former and its
    /// constructors, and a name of the library the checker knows whose body
    /// names its own levels only in the types of its binders.
    Fresh,
}

/// Which parts of a term a walk for levels skips (`lang.md` 1.4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Skip {
    /// Nothing: the goals and the hypotheses of decided holes are read too.
    Nothing,
    /// The proofs, which no rule reads: a decided hole, an `ap`, and the
    /// proof a cast is along (`lang.md` 1.5).
    Proofs,
}

/// The levels the sorts of `roots` name outside the decided holes they hold,
/// and those the goals and the hypotheses of those holes name, each node read
/// once. With [`Skip::Proofs`], a decided hole, an `ap` and the proof a cast
/// is along are not read at all, and the second set stays empty.
///
/// # Cost
///
/// One walk of the terms as a graph: each node of the store is read once,
/// through a set of the nodes seen.
pub fn levels_of<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    roots: &[TermId],
    skip: Skip,
) -> Result<(BTreeSet<LevelId>, BTreeSet<LevelId>), CoreError> {
    let (mut named, mut held) = (BTreeSet::new(), BTreeSet::new());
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
            Term::Decided(_) | Term::Ap(_) if skip == Skip::Proofs => {}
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
            // From, to, the proof, the value: all but the proof.
            Term::Cast(range) if skip == Skip::Proofs => todo.extend(
                store
                    .terms(range)
                    .iter()
                    .enumerate()
                    .filter(|(at, _)| *at != 2)
                    .map(|(_, &part)| (part, in_hole)),
            ),
            _ => each_child(store, signature, node, &mut |child| {
                todo.push((child.term, in_hole));
            })?,
        }
    }
    Ok((named, held))
}

/// As [`levels_of`], but reading of a mention of a former, or of one of its
/// constructors, only the levels of its instance that a field of the former
/// names: the others are no part of what the mention converts by (two
/// mentions of a former are one type where the levels its fields name are
/// one, `lang.md` 1.4), so a type that names them in that place does not
/// depend on them. It is the irrelevant variance of a universe of a
/// cumulative inductive type in Rocq (Timany and Sozeau, FSCD 2018).
///
/// # Cost
///
/// As [`levels_of`], with a search of the kept levels of the former at each
/// level of an instance.
pub fn relevant_levels_of<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    roots: &[TermId],
    skip: Skip,
) -> Result<(BTreeSet<LevelId>, BTreeSet<LevelId>), CoreError> {
    let (mut named, mut held) = (BTreeSet::new(), BTreeSet::new());
    let mut seen: BTreeSet<(TermId, bool)> = BTreeSet::new();
    let mut todo: Vec<(TermId, bool)> = roots.iter().map(|&root| (root, false)).collect();
    while let Some((id, in_hole)) = todo.pop() {
        if !seen.insert((id, in_hole)) {
            continue;
        }
        let node = store.term(id).ok_or(CoreError::BadId)?;
        let former = match node {
            Term::TypeCon(former, _) => Some(former),
            Term::Ctor(ctor, _) => Some(signature.ctor(ctor).ok_or(CoreError::BadId)?.type_con),
            _ => None,
        };
        match (node, former) {
            (Term::TypeCon(_, levels) | Term::Ctor(_, levels), Some(former)) => {
                let scheme = signature.former_scheme(former);
                for (place, &level) in store.terms(levels).iter().enumerate() {
                    let relevant = scheme.is_none_or(|scheme| {
                        scheme
                            .own
                            .get(place)
                            .is_none_or(|own| scheme.kept.binary_search(own).is_ok())
                    });
                    if relevant {
                        todo.push((level, in_hole));
                    }
                }
            }
            (Term::Sort(level, _), _) if in_hole => {
                held.insert(level);
            }
            (Term::Sort(level, _), _) => {
                named.insert(level);
            }
            (Term::Decided(_) | Term::Ap(_), _) if skip == Skip::Proofs => {}
            (Term::Decided(decided), _) => {
                let data = store.decided(decided).ok_or(CoreError::BadId)?;
                todo.push((data.goal, true));
                todo.extend(
                    store
                        .terms(data.hypotheses)
                        .iter()
                        .map(|&term| (term, true)),
                );
            }
            (Term::Cast(range), _) if skip == Skip::Proofs => todo.extend(
                store
                    .terms(range)
                    .iter()
                    .enumerate()
                    .filter(|(at, _)| *at != 2)
                    .map(|(_, &part)| (part, in_hole)),
            ),
            _ => each_child(store, signature, node, &mut |child| {
                todo.push((child.term, in_hole));
            })?,
        }
    }
    Ok((named, held))
}

/// The scheme of a global whose check made the levels from `first_level`
/// and the edges from `first_edge` of `graph`: `own` are its own levels, and
/// `kept` the levels made since that some other term names, which stay as
/// they are at every mention. Every other level made since is the check's
/// own and stands in no term, so a path through such levels is one edge of
/// the scheme, strict when one edge of it is.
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
    mention: Mention,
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
        mention,
        kept: Vec::new(),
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

/// The levels one mention of a global stands at (`lang.md` 1.4): a new
/// level for each own level of `scheme`, with the constraints of the scheme
/// put on the new ones. A level the map does not hold stays as it is.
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

/// The renaming a mention of a former of scheme `scheme` stands at
/// (`lang.md` 1.4): each own level at the level its instance `written`
/// gives it, or, where it writes none, as the checker writes a former, a new
/// level under the scheme for each own level no field names and the others
/// as they are.
///
/// # Cost
///
/// One pass over the own levels, and with no instance written one new level
/// for each that no field names and one constraint for each edge.
pub fn former_mention(
    graph: &mut LevelGraph,
    scheme: &Scheme,
    written: &[LevelId],
    origin: crate::ids::Origin,
) -> Result<BTreeMap<LevelId, LevelId>, CoreError> {
    if !written.is_empty() {
        return Ok(scheme
            .own
            .iter()
            .copied()
            .zip(written.iter().copied())
            .collect());
    }
    let free = Scheme {
        own: scheme
            .own
            .iter()
            .copied()
            .filter(|level| scheme.kept.binary_search(level).is_err())
            .collect(),
        edges: scheme.edges.clone(),
        mention: scheme.mention,
        kept: Vec::new(),
    };
    mention(graph, &free, origin)
}

/// The terms of the statement of the former `id` that name its levels: its
/// parameters and indices, and the fields and the result of each of its
/// constructors. The first are what its mentions read; the second are what
/// its values are read at, so a level they name is held: one at every
/// mention (`lang.md` 1.4).
///
/// # Cost
///
/// A read of the telescopes of the former and of each constructor: linear in
/// their binders.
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

/// `term` with each level of `levels` renamed: a sort, and a sort of the
/// instance of a mention. A node with nothing renamed in it is given back as
/// it was.
///
/// # Cost
///
/// One walk of `term` as a graph, each node once through a memo, and one new
/// node for each node that changes.
pub fn rename<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    levels: &BTreeMap<LevelId, LevelId>,
) -> Result<TermId, CoreError> {
    let mut memo = BTreeMap::new();
    rename_at(cx, term, levels, &mut memo, 0)
}

fn rename_at<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    levels: &BTreeMap<LevelId, LevelId>,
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
        _ => {
            let mut one = |cx: &mut Cx<'r>, child: crate::children::Child| {
                rename_at(cx, child.term, levels, memo, rec.saturating_add(1))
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

/// The pairs of levels at which two mentions of the global of scheme
/// `scheme` stand apart: for each own level, the level each mention gives
/// it, where the two differ. An empty instance is the global at its own
/// levels. Equal there, the two mentions are one term (`lang.md` 1.4).
///
/// # Cost
///
/// One pass over the own levels.
pub fn apart(
    scheme: Option<&Scheme>,
    left: &[LevelId],
    right: &[LevelId],
) -> Vec<(LevelId, LevelId)> {
    let Some(scheme) = scheme.filter(|scheme| scheme.mention == Mention::Instance) else {
        return Vec::new();
    };
    let at = |levels: &[LevelId], place: usize, own: LevelId| match levels {
        [] => own,
        _ => levels.get(place).copied().unwrap_or(own),
    };
    scheme
        .own
        .iter()
        .enumerate()
        .map(|(place, &own)| (at(left, place, own), at(right, place, own)))
        .filter(|(mine, theirs)| mine != theirs)
        .collect()
}
