//! The instances of a cycle of forward declarations are finite (`lang.md`
//! 2.15, LUS6004).
//!
//! A key, a `Type` binder and a binder of a family of types are the
//! instance binders of a definition. At a call of the cycle, an argument of
//! an instance binder is the caller's own instance binder, or mentions none,
//! or grows from each it mentions; a binder that grows from another may not
//! reach it again through the calls of the cycle. The memory-order walk
//! (`crate::order`) enumerates the instances a call reaches, and is complete
//! only on a finite set, so the kernel checks this rule itself.
//!
//! The graph has a node per instance binder of the cycle, an edge from the
//! caller's binder to the callee's at each argument that is that binder, and
//! a growing edge from each binder a growing argument mentions. A growing
//! edge whose two ends are in one strongly connected component is refused.
//!
//! A variable bound inside a body stands for what it is bound to: a `let`
//! for its value, a field or hypothesis of a branch for the scrutinee of its
//! `match`. A binder of a lambda, a local function or a function type is
//! chosen by no definition, so it stands for nothing. The local function
//! the checker makes of a body whose measure it infers, given each binder
//! of the definition at its place, is that definition: its binders are the
//! definition's, and a call of its name is a call of the definition.

use lus_term::error::MAX_DEPTH;
use lus_term::ids::{FixId, GlobalId, Ix, Origin, TermId};
use lus_term::store::Terms;
use lus_term::term::{PiClass, Term};

use crate::ending::{Edge as Link, parts};
use crate::eval::declared_type;
use crate::formation::chosen;
use crate::level::strong_components;
use crate::typing::Context;
use crate::value::ValueKind;
use crate::{Kernel, Refusal, Why};

/// Refuses a call in the body of `id` that gives an instance binder of its
/// cycle `cycle` an argument growing from a binder that the binder given
/// reaches again (`lang.md` 2.15, LUS6004).
///
/// # Cost
///
/// One [`declared_type`] and one [`chosen`] per member, then one walk of the
/// body of each member: at each call of the cycle, a walk of each instance
/// argument and of the terms its variables are bound to, each once. Then one
/// [`strong_components`] over the binders and the edges. `crate::check_rest`
/// checks each member of a cycle, so a cycle of `m` members is walked `m`
/// times.
///
/// # Mirrors
///
/// `lus_core::check::expansion::check_cycle`, no instance binder grows
/// back into itself along the calls of a cycle (`lang.md` 2.15).
///
/// # Called by
///
/// [`crate::ending::check_ending`].
pub fn check_expansion<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cycle: &[GlobalId],
    id: GlobalId,
) -> Result<(), Refusal> {
    let mut nodes = Vec::with_capacity(cycle.len());
    let mut count = 0u32;
    for member in cycle {
        let places: Vec<Option<u32>> = instance_places(kernel, *member)?
            .into_iter()
            .map(|instance| {
                instance.then(|| {
                    count = count.saturating_add(1);
                    count - 1
                })
            })
            .collect();
        nodes.push(places);
    }
    let mut edges = Vec::new();
    for (member, global) in cycle.iter().enumerate() {
        if nodes
            .get(member)
            .is_none_or(|places| places.iter().all(Option::is_none))
        {
            continue;
        }
        let Some(body) = kernel
            .signature
            .global(*global)
            .and_then(|decl| decl.body())
        else {
            continue;
        };
        let mut walk = Walk {
            kernel,
            cycle,
            nodes: &nodes,
            member,
            scope: Vec::new(),
            made: None,
            edges: &mut edges,
            refusal: Refusal {
                origin: Origin::CHECKER,
                global: id,
                why: Why::Limit,
                error: None,
            },
        };
        walk.body(body)?;
    }
    let mut successors = vec![Vec::new(); count as usize];
    for edge in &edges {
        if let Some(list) = successors.get_mut(edge.from as usize) {
            list.push(edge.to);
        }
    }
    let component = strong_components(&successors);
    let found = edges.iter().find(|edge| {
        edge.grows
            && cycle.get(edge.caller) == Some(&id)
            && component.get(edge.from as usize) == component.get(edge.to as usize)
    });
    match found {
        Some(edge) => Err(Refusal {
            origin: kernel.store.origin(edge.arg).unwrap_or(Origin::CHECKER),
            global: id,
            why: Why::Recursion,
            error: None,
        }),
        None => Ok(()),
    }
}

/// For each binder of the declared type of `id`, whether it is an instance
/// binder: chosen at compile time by a function that is compiled
/// (`lang.md` 2.15). A `ghost function`, a tracked function and a function
/// the checker runs choose nothing.
fn instance_places<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
) -> Result<Vec<bool>, Refusal> {
    if kernel.signature.runs_in_checker(id) {
        return Ok(Vec::new());
    }
    let ty = declared_type(kernel, id, Origin::CHECKER)?;
    let ValueKind::Pi(telescope, _, PiClass::Computed) = ty.kind() else {
        return Ok(Vec::new());
    };
    let telescope = telescope.clone();
    let width = kernel.store.telescope_len(telescope.id).saturating_add(
        telescope
            .rest
            .map_or(0, |rest| kernel.store.telescope_len(rest)),
    );
    let mut places = vec![false; width as usize];
    for place in chosen(kernel, &Context::new(), &telescope, true)? {
        if let Some(slot) = places.get_mut(place) {
            *slot = true;
        }
    }
    Ok(places)
}

/// One edge of the graph: at the argument `arg` of a call in the body of
/// the member `caller`, the binder `to` is given `from` itself, or an
/// argument that grows from it.
struct GraphEdge {
    from: u32,
    to: u32,
    grows: bool,
    arg: TermId,
    caller: usize,
}

/// What a variable in scope stands for.
#[derive(Clone, Copy)]
enum Slot {
    /// Nothing chosen at compile time.
    Nothing,
    /// The instance binder of that node.
    Binder(u32),
    /// The name of the local function the checker made of the body of that
    /// member.
    Name(usize),
    /// A `let`: its value, under the slots before it.
    Let(TermId),
    /// A field or hypothesis of a branch: the scrutinee, under that many
    /// slots.
    Piece(TermId, usize),
}

/// The walk of one body of the cycle, which adds the edges of its calls.
struct Walk<'w, 'k, 'a, S: Terms> {
    kernel: &'w Kernel<'k, S>,
    cycle: &'w [GlobalId],
    /// The node of each instance binder, by member and place.
    nodes: &'w [Vec<Option<u32>>],
    member: usize,
    scope: Vec<Slot>,
    /// The local function the checker made of this body, and how many
    /// binders of the definition it is given.
    made: Option<(FixId, usize)>,
    edges: &'a mut Vec<GraphEdge>,
    /// What a walk too deep refuses with.
    refusal: Refusal,
}

impl<S: Terms> Walk<'_, '_, '_, S> {
    fn malformed(&self) -> Refusal {
        Refusal {
            why: Why::Malformed,
            error: None,
            ..self.refusal
        }
    }

    /// The slot of the binder `place` of the definition.
    fn binder(&self, place: usize) -> Slot {
        match self
            .nodes
            .get(self.member)
            .and_then(|places| places.get(place))
        {
            Some(Some(node)) => Slot::Binder(*node),
            _ => Slot::Nothing,
        }
    }

    /// The body of the member: a function whose binders are the
    /// definition's. When it only calls a local function given each instance
    /// binder at its place, or is one, that function is the definition again.
    fn body(&mut self, body: TermId) -> Result<(), Refusal> {
        let store = self.kernel.store;
        // A body that is a local function is that function: its binders are
        // the definition's.
        if let Some(Term::Fix(fix)) = store.term(body) {
            let data = store.fix_data(fix).ok_or_else(|| self.malformed())?;
            self.made = Some((fix, store.telescope_len(data.telescope) as usize));
            return self.walk(body, 0);
        }
        let Some(Term::Lam(telescope, inner)) = store.term(body) else {
            return self.walk(body, 0);
        };
        let width = store.telescope_len(telescope) as usize;
        if let Some(Term::App(head, args)) = store.term(inner)
            && let Some(Term::Fix(fix)) = store.term(head)
        {
            let args = store.terms(args);
            let places = self.nodes.get(self.member).map_or(&[][..], Vec::as_slice);
            let given = places.iter().enumerate().all(|(place, node)| {
                node.is_none()
                    || (place < width
                        && args.get(place).and_then(|arg| store.term(*arg))
                            == Some(Term::Var(Ix((width - 1 - place) as u32))))
            });
            if given {
                self.made = Some((fix, width));
            }
        }
        let node = store.term(body).ok_or_else(|| self.malformed())?;
        let all = parts(store, self.kernel.signature, node).ok_or_else(|| self.malformed())?;
        for part in all {
            self.scope.clear();
            for place in 0..part.under as usize {
                let slot = self.binder(place);
                self.scope.push(slot);
            }
            self.walk(part.term, 1)?;
        }
        Ok(())
    }

    fn walk(&mut self, term: TermId, depth: u32) -> Result<(), Refusal> {
        if depth >= MAX_DEPTH {
            return Err(self.refusal.clone());
        }
        let store = self.kernel.store;
        let node = store.term(term).ok_or_else(|| self.malformed())?;
        if let Term::App(head, args) = node {
            self.call(head, store.terms(args))?;
        }
        let all = parts(store, self.kernel.signature, node).ok_or_else(|| self.malformed())?;
        let base = self.scope.len();
        for part in all {
            // A part closed on its own sees nothing of the scope.
            let saved = (part.edge == Link::Closed).then(|| std::mem::take(&mut self.scope));
            let under = self.scope.len();
            for place in 0..part.under as usize {
                let slot = match node {
                    Term::Let(id) => {
                        Slot::Let(store.let_data(id).ok_or_else(|| self.malformed())?.value)
                    }
                    Term::Match(id) => Slot::Piece(
                        store
                            .match_data(id)
                            .ok_or_else(|| self.malformed())?
                            .scrutinee,
                        base,
                    ),
                    Term::Fix(fix) => match self.made {
                        Some((made, width)) if made == fix => {
                            let own = store
                                .fix_data(fix)
                                .map_or(0, |data| store.telescope_len(data.telescope));
                            if place == own as usize {
                                Slot::Name(self.member)
                            } else if place < width {
                                self.binder(place)
                            } else {
                                Slot::Nothing
                            }
                        }
                        _ => Slot::Nothing,
                    },
                    _ => Slot::Nothing,
                };
                self.scope.push(slot);
            }
            self.walk(part.term, depth.saturating_add(1))?;
            self.scope.truncate(under);
            if let Some(saved) = saved {
                self.scope = saved;
            }
            self.scope.truncate(base);
        }
        Ok(())
    }

    /// The slot of the variable `ix` under `local` binders of a term and the
    /// first `len` slots, with its place.
    fn slot(&self, ix: Ix, local: u32, len: usize) -> Option<(usize, Slot)> {
        let outer = ix.0.checked_sub(local)? as usize;
        let place = len.checked_sub(outer.checked_add(1)?)?;
        Some((place, *self.scope.get(place)?))
    }

    /// The edges of a call, when `head` names a member of the cycle.
    fn call(&mut self, head: TermId, args: &[TermId]) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let callee = match store.term(head) {
            Some(Term::Global(id, _)) => self.cycle.iter().position(|member| *member == id),
            Some(Term::Var(ix)) => match self.slot(ix, 0, self.scope.len()) {
                Some((_, Slot::Name(member))) => Some(member),
                _ => None,
            },
            _ => None,
        };
        let Some(places) = callee.and_then(|callee| self.nodes.get(callee)) else {
            return Ok(());
        };
        for (arg, place) in args.iter().zip(places) {
            let Some(to) = *place else {
                continue;
            };
            let len = self.scope.len();
            if let Some(from) = self.copy(*arg, len, 0)? {
                self.edges.push(GraphEdge {
                    from,
                    to,
                    grows: false,
                    arg: *arg,
                    caller: self.member,
                });
                continue;
            }
            let mut read = vec![false; len];
            let mut from = Vec::new();
            self.mentions(*arg, 0, len, &mut read, &mut from, 0)?;
            from.sort_unstable();
            from.dedup();
            for from in from {
                self.edges.push(GraphEdge {
                    from,
                    to,
                    grows: true,
                    arg: *arg,
                    caller: self.member,
                });
            }
        }
        Ok(())
    }

    /// The instance binder `term` is, through `let`s and through the value
    /// form of a `constant`, under the first `len` slots: `constant n` of a
    /// key `n` is `n` (`lang.md` 2.15).
    fn copy(&self, term: TermId, len: usize, depth: u32) -> Result<Option<u32>, Refusal> {
        if depth >= MAX_DEPTH {
            return Err(self.refusal.clone());
        }
        let ix = match self.kernel.store.term(term) {
            Some(Term::Var(ix)) => ix,
            Some(Term::Const(_, value)) => return self.copy(value, len, depth.saturating_add(1)),
            _ => return Ok(None),
        };
        Ok(match self.slot(ix, 0, len) {
            Some((_, Slot::Binder(node))) => Some(node),
            Some((place, Slot::Let(value))) => self.copy(value, place, depth.saturating_add(1))?,
            _ => None,
        })
    }

    /// The instance binders `term` mentions, under `local` binders of its
    /// own and the first `len` slots. `read` marks the slots whose term was
    /// read already.
    fn mentions(
        &self,
        term: TermId,
        local: u32,
        len: usize,
        read: &mut [bool],
        out: &mut Vec<u32>,
        depth: u32,
    ) -> Result<(), Refusal> {
        if depth >= MAX_DEPTH {
            return Err(self.refusal.clone());
        }
        let store = self.kernel.store;
        let node = store.term(term).ok_or_else(|| self.malformed())?;
        let next = depth.saturating_add(1);
        if let Term::Var(ix) = node {
            let Some((place, slot)) = self.slot(ix, local, len) else {
                return Ok(());
            };
            let (bound, under) = match slot {
                Slot::Binder(node) => {
                    out.push(node);
                    return Ok(());
                }
                Slot::Let(value) => (value, place),
                Slot::Piece(scrutinee, under) => (scrutinee, under),
                Slot::Nothing | Slot::Name(_) => return Ok(()),
            };
            if let Some(seen) = read.get_mut(place)
                && !*seen
            {
                *seen = true;
                self.mentions(bound, 0, under, read, out, next)?;
            }
            return Ok(());
        }
        let all = parts(store, self.kernel.signature, node).ok_or_else(|| self.malformed())?;
        for part in all {
            // A part closed on its own mentions nothing of the scope.
            if part.edge != Link::Closed {
                self.mentions(
                    part.term,
                    local.saturating_add(part.under),
                    len,
                    read,
                    out,
                    next,
                )?;
            }
        }
        Ok(())
    }
}
