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
//! nothing is copied. So does a mention of an `external`, of the name of a
//! `type`, of a former and of a constructor, which stand under the scheme of
//! the statement that made them. A mention in its own statement, made before
//! the scheme was, writes no level: it stands at the levels of the
//! statement.

use std::collections::{BTreeMap, BTreeSet};

use crate::eval::Cx;
use crate::level::LevelGraph;
use crate::rebuild::map_children;
use lus_term::children::each_child;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{LevelId, TermId};
use lus_term::level::{LevelContext, Variance};
use lus_term::signature::Signature;
use lus_term::store::Terms;
use lus_term::term::Term;

/// Which parts of a term a walk for levels skips (`lang.md` 1.4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Skip {
    /// Nothing: the goals and the hypotheses of decided holes are read too.
    Nothing,
    /// The proofs, which no rule reads: a decided hole, an `ap`, and the
    /// proof a cast is along (`lang.md` 1.5).
    Proofs,
}

/// The nodes a walk of [`levels_of`] read, kept from one walk to the next
/// with what it holds cleared, so a walk does not grow its table again.
struct Seen(lus_term::ids::IdSet<(TermId, bool)>);

thread_local! {
    static SEEN: std::cell::Cell<Option<lus_term::ids::IdSet<(TermId, bool)>>> = const { std::cell::Cell::new(None) };
}

impl Seen {
    /// The table of the thread, empty, or a new one where a walk holds it.
    fn take() -> Seen {
        let mut set = SEEN.with(std::cell::Cell::take).unwrap_or_default();
        set.clear();
        Seen(set)
    }

    fn insert(&mut self, key: (TermId, bool)) -> bool {
        self.0.insert(key)
    }
}

impl Drop for Seen {
    fn drop(&mut self) {
        let set = std::mem::take(&mut self.0);
        SEEN.with(|cell| cell.set(Some(set)));
    }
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
    let mut seen = Seen::take();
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

/// As [`levels_of`], but reading of a mention only the levels of its
/// instance that tell two mentions apart: for a former, or one of its
/// constructors, those a field of the former names; for a definition, those
/// its body names. The others are no part of what the mention converts by
/// (`lang.md` 1.4), so a term that names them in that place does not depend
/// on them. It is the irrelevant variance of a universe of a cumulative
/// inductive type in Rocq (Timany and Sozeau, FSCD 2018), which reads a
/// constant through its body (`kernel/inferCumulativity.ml`).
///
/// # Cost
///
/// As [`levels_of`], with a search of the kept levels of the scheme at each
/// level of an instance.
pub fn relevant_levels_of<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    roots: &[TermId],
    skip: Skip,
) -> Result<(BTreeSet<LevelId>, BTreeSet<LevelId>), CoreError> {
    let (mut named, mut held) = (BTreeSet::new(), BTreeSet::new());
    let mut seen = Seen::take();
    let mut todo: Vec<(TermId, bool)> = roots.iter().map(|&root| (root, false)).collect();
    // The heads of calls, which give every argument: a `Binder` level of
    // their instance is read nowhere (`lang.md` 1.4).
    let mut called: BTreeSet<TermId> = BTreeSet::new();
    while let Some((id, in_hole)) = todo.pop() {
        if !seen.insert((id, in_hole)) {
            continue;
        }
        let node = store.term(id).ok_or(CoreError::BadId)?;
        if let Term::App(head, _) = node
            && matches!(store.term(head), Some(Term::Global(..)))
        {
            called.insert(head);
        }
        let full = called.contains(&id);
        let scheme = match node {
            Term::TypeCon(former, _) => Some(signature.former_context(former)),
            Term::Ctor(ctor, _) => {
                let former = signature.ctor(ctor).ok_or(CoreError::BadId)?.type_con;
                Some(signature.former_context(former))
            }
            Term::Global(global, _) => Some(signature.level_context(global)),
            _ => None,
        };
        match (node, scheme) {
            (
                Term::TypeCon(_, levels) | Term::Ctor(_, levels) | Term::Global(_, levels),
                Some(scheme),
            ) => {
                for (place, &level) in store.terms(levels).iter().enumerate() {
                    let relevant = scheme.is_none_or(|scheme| {
                        scheme.levels.get(place).is_none_or(|own| {
                            scheme
                                .variance_of(*own)
                                .is_some_and(|variance| match variance {
                                    Variance::Irrelevant => false,
                                    Variance::Binder => !full,
                                    Variance::Covariant | Variance::Invariant => true,
                                })
                        })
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
/// the scheme, with the most steps of such a path.
///
/// The levels of a class are one level: each own level of a class is equal
/// to the level that stands for it, and so is one other level of the class
/// where an own level stands for it. What stays below a class is below the
/// level that stands for it. An edge between two levels that are not own
/// holds at every mention already: it is left out, but with `program`,
/// where it is kept as a constraint the check put between levels of the
/// program (`lang.md` 1.4).
///
/// # Cost
///
/// One [`LevelGraph::read_through`] of the edges made since `first_edge`;
/// the scheme has at most two edges for each level of a class and one for
/// each class nearest below one.
pub fn scheme(
    graph: &LevelGraph,
    own: Vec<LevelId>,
    first_level: u32,
    first_edge: usize,
    kept: &BTreeSet<LevelId>,
    program: bool,
) -> LevelContext {
    let mine: BTreeSet<LevelId> = own.iter().copied().collect();
    // The lowest level is one at every use, even where the check made it.
    let bottom = graph.lowest();
    let through = |level: LevelId| {
        level.index() >= first_level
            && !mine.contains(&level)
            && !kept.contains(&level)
            && Some(level) != bottom
    };
    let reading = graph.read_through(crate::count(first_edge), &own, &through);
    let mut edges = Vec::new();
    for ((members, head), below) in reading
        .classes
        .iter()
        .zip(&reading.heads)
        .zip(&reading.below)
    {
        let Some(head) = *head else {
            continue;
        };
        for (&from, &steps) in below {
            // That the lowest level is below is no constraint.
            let holds = Some(from) == bottom && steps == 0;
            if !holds && (program || mine.contains(&from) || mine.contains(&head)) {
                edges.push((from, head, steps));
            }
        }
        // Where the head is own, one level of the class that is not own ties
        // it to the others, which are one already; with `program` each is
        // tied.
        let mut other = mine.contains(&head);
        for &level in members {
            if level == head || through(level) {
                continue;
            }
            if program || mine.contains(&level) || std::mem::take(&mut other) {
                edges.push((level, head, 0));
                edges.push((head, level, 0));
            }
        }
    }
    LevelContext {
        variance: vec![Variance::Irrelevant; own.len()],
        levels: own,
        edges,
        ..LevelContext::default()
    }
}

/// The levels one mention of a global stands at (`lang.md` 1.4): a new
/// level for each own level of `scheme`, with the constraints of the scheme
/// put on the new ones. A level the map does not hold stays as it is. The new
/// level of the mark marks this mention of `global`, where it is given.
///
/// # Cost
///
/// One new level for each own level, and one constraint for each edge of
/// the scheme.
pub fn mention(
    graph: &mut LevelGraph,
    scheme: &LevelContext,
    global: Option<lus_term::ids::GlobalId>,
    origin: lus_term::ids::Origin,
) -> Result<BTreeMap<LevelId, LevelId>, CoreError> {
    mention_of(graph, scheme, (global, None), origin)
}

/// [`mention`] of the former `former` where it is given, whose context the
/// mark reads, with `global` the global of its statement.
///
/// # Cost
///
/// As [`mention`].
pub fn mention_of(
    graph: &mut LevelGraph,
    scheme: &LevelContext,
    (global, former): (
        Option<lus_term::ids::GlobalId>,
        Option<lus_term::ids::TypeConId>,
    ),
    origin: lus_term::ids::Origin,
) -> Result<BTreeMap<LevelId, LevelId>, CoreError> {
    let levels: BTreeMap<LevelId, LevelId> = scheme
        .levels
        .iter()
        .map(|&level| (level, graph.fresh()))
        .collect();
    let at = |level: LevelId| *levels.get(&level).unwrap_or(&level);
    for &(from, to, steps) in &scheme.edges {
        graph.add_steps(at(from), at(to), steps, origin)?;
    }
    if let (Some(mark), Some(global)) = (scheme.mark, global) {
        graph.note_mark(
            at(mark),
            (global, former),
            scheme.levels.iter().map(|&level| at(level)).collect(),
        );
    }
    Ok(levels)
}

/// The renaming a mention stands at whose instance writes `written` under
/// `scheme` (`lang.md` 1.4): each own level at the level of its place. An
/// empty instance renames nothing: the mention stands at the levels of its
/// own statement.
///
/// # Cost
///
/// One pass over the own levels.
pub fn written_mention(scheme: &LevelContext, written: &[LevelId]) -> BTreeMap<LevelId, LevelId> {
    scheme
        .levels
        .iter()
        .copied()
        .zip(written.iter().copied())
        .collect()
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
    id: lus_term::ids::TypeConId,
) -> Result<(Vec<TermId>, Vec<TermId>), CoreError> {
    let decl = signature.type_con(id).ok_or(CoreError::BadId)?;
    let binder_types = |telescope| {
        store
            .telescope(telescope)
            .map(|binders| binders.iter().map(|binder| binder.ty).collect::<Vec<_>>())
            .ok_or(CoreError::BadId)
    };
    let mut outer = binder_types(decl.own_params)?;
    outer.extend(binder_types(decl.own_indices)?);
    let mut inner = Vec::new();
    for &ctor in &decl.ctors {
        let data = signature.ctor(ctor).ok_or(CoreError::BadId)?;
        inner.extend(binder_types(data.own_fields)?);
        inner.extend(store.terms(data.own_result_indices).iter().copied());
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
    let mut memo = lus_term::ids::IdMap::default();
    rename_at(
        cx,
        term,
        &Renaming {
            levels,
            inner: None,
        },
        &mut memo,
        0,
    )
}

/// `term` of the declaration of scheme `scheme`, read at a mention that
/// renames its own levels as `levels` does: [`rename`], with each inner
/// level of the scheme the inner level read at the mark of the mention
/// (`lang.md` 1.4).
///
/// # Cost
///
/// As [`rename`].
pub fn rename_mention<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    levels: &BTreeMap<LevelId, LevelId>,
    scheme: &LevelContext,
) -> Result<TermId, CoreError> {
    let inner = scheme
        .mark
        .and_then(|mark| levels.get(&mark).copied())
        .map(|mark| (scheme.inner.as_slice(), mark));
    let mut memo = lus_term::ids::IdMap::default();
    rename_at(cx, term, &Renaming { levels, inner }, &mut memo, 0)
}

/// What a renaming gives a level: the level `levels` maps it to, and for an
/// inner level of the sorted list, the inner level read at the mark.
struct Renaming<'a> {
    levels: &'a BTreeMap<LevelId, LevelId>,
    inner: Option<(&'a [LevelId], LevelId)>,
}

impl Renaming<'_> {
    fn of(&self, cx: &Cx<'_>, level: LevelId) -> Option<LevelId> {
        if let Some(&to) = self.levels.get(&level) {
            return Some(to);
        }
        let (inner, mark) = self.inner?;
        inner
            .binary_search(&level)
            .is_ok()
            .then(|| cx.inner_level(level, mark))
    }
}

fn rename_at<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    levels: &Renaming<'_>,
    memo: &mut lus_term::ids::IdMap<TermId, TermId>,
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
        Term::Sort(level, class) => levels.of(cx, level).map(|to| Term::Sort(to, class)),
        // A decided hole names levels in its goal, its hypotheses and the
        // proof the checker wrote: they are levels of the term too.
        Term::Decided(id) => {
            let made = rename_decided(cx, id, levels, memo, rec)?;
            (made != id).then_some(Term::Decided(made))
        }
        _ => {
            let mut one = |cx: &mut Cx<'r>, child: lus_term::children::Child| {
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

/// The decided hole `id` read in `env`, as a hole of its own: its goal, its
/// hypotheses and its proof at the levels `env` reads (`lang.md` 1.4). `id`
/// itself where `env` renames no level.
///
/// # Cost
///
/// Nothing where no level is renamed; otherwise one walk of the parts.
pub fn decided_at<'r>(
    cx: &mut Cx<'r>,
    id: lus_term::ids::DecidedId,
    env: &crate::value::Env<'r>,
) -> Result<lus_term::ids::DecidedId, CoreError> {
    let Some((levels, inner)) = env.level_renaming() else {
        return Ok(id);
    };
    let mut memo = lus_term::ids::IdMap::default();
    let renaming = Renaming {
        levels: &levels,
        inner,
    };
    rename_decided(cx, id, &renaming, &mut memo, 0)
}

/// The decided hole `id` with its levels renamed: its goal, its hypotheses
/// and the proof the checker wrote. Levels are no variables, so each part is
/// renamed under no binder.
fn rename_decided<'r>(
    cx: &mut Cx<'r>,
    id: lus_term::ids::DecidedId,
    levels: &Renaming<'_>,
    memo: &mut lus_term::ids::IdMap<TermId, TermId>,
    rec: u32,
) -> Result<lus_term::ids::DecidedId, CoreError> {
    // A proof of an equation of the library is read by its id, and its goal
    // off the declaration it proves (`lang.md` 2.15): it stays as it is.
    if cx.signature().builtins().equations().holds(id) {
        return Ok(id);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().decided(id).ok_or(CoreError::BadId)?;
    let goal = rename_at(cx, data.goal, levels, memo, next)?;
    let written = cx.store().terms(data.hypotheses).to_vec();
    let mut hypotheses = Vec::with_capacity(written.len());
    for term in &written {
        hypotheses.push(rename_at(cx, *term, levels, memo, next)?);
    }
    let mut certificate = data.certificate;
    if let Some(at) = data.certificate
        && let Some(lus_term::store::Evidence::Term(proof)) = cx.store().evidence(at).cloned()
    {
        let renamed = rename_at(cx, proof, levels, memo, next)?;
        if renamed != proof {
            let evidence = lus_term::store::Evidence::Term(renamed);
            certificate = Some(cx.store_mut().add_evidence(evidence));
        }
    }
    if goal == data.goal && hypotheses == written && certificate == data.certificate {
        return Ok(id);
    }
    let hypotheses = cx.store_mut().add_terms(&hypotheses);
    Ok(cx.store_mut().add_decided(lus_term::term::DecidedData {
        goal,
        hypotheses,
        certificate,
    }))
}

/// The pairs of levels at which two mentions of the global of scheme
/// `scheme` stand apart, each with the variance of its level: for each level
/// that is not irrelevant, the level each mention gives it, where the two
/// differ. An empty instance is the global at its own levels. How each pair
/// is compared is the caller's: equal, at most, or not at all for a
/// `Binder` level in a full call (`lang.md` 1.4).
///
/// # Cost
///
/// One pass over the own levels, with a search of the context at each.
pub fn apart(
    scheme: Option<&LevelContext>,
    left: &[LevelId],
    right: &[LevelId],
) -> Vec<(LevelId, LevelId, Variance)> {
    let Some(scheme) = scheme else {
        return Vec::new();
    };
    let at = |levels: &[LevelId], place: usize, own: LevelId| match levels {
        [] => own,
        _ => levels.get(place).copied().unwrap_or(own),
    };
    scheme
        .levels
        .iter()
        .enumerate()
        .filter_map(|(place, &own)| {
            let variance = scheme.variance_of(own)?;
            (variance != Variance::Irrelevant)
                .then(|| (at(left, place, own), at(right, place, own), variance))
        })
        .filter(|(mine, theirs, _)| mine != theirs)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_term::ids::Origin;

    #[test]
    fn a_class_of_own_levels_is_equal_to_its_first_level() {
        // `x` is older than the statement; `o1`, `o2` and `x` are equal
        // around a cycle, and `w <= t <= o1` with `t` read through. Each own
        // level is equal to `x`, and `w <= x` holds at every mention already.
        let mut graph = LevelGraph::new();
        let (w, x) = (graph.fresh(), graph.fresh());
        let (o1, o2, t) = (graph.fresh(), graph.fresh(), graph.fresh());
        for (from, to) in [(o1, x), (x, o2), (o2, o1), (w, t), (t, o1)] {
            assert_eq!(graph.add_le(from, to, Origin(1)), Ok(()));
        }
        let scheme = scheme(&graph, vec![o1, o2], o1.index(), 0, &BTreeSet::new(), false);
        let mut edges = scheme.edges.clone();
        edges.sort_unstable();
        let mut expected = vec![(o1, x, 0), (x, o1, 0), (o2, x, 0), (x, o2, 0)];
        expected.sort_unstable();
        assert_eq!(edges, expected);
    }
}
