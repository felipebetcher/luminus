//! The metavariables. A meta stands for a value of the scope it was made
//! in, and refers to that scope instead of copying it: its type and its
//! solution name the locals of the scope by `Term::Free`, and
//! `Term::Meta(m)` alone is the meta with every local of its scope standing
//! for itself. The locals of every scope are one tree, a node per local,
//! shared by every meta made under it. A binding later put in front of a
//! statement is a node put between the node the statement opened at and the
//! nodes made since, so every meta made inside the statement has it in its
//! scope, and no solution changes. Unification is in `lus_elab`; the store
//! is here because `force` needs to see through a solved meta.

use crate::region::Region;
use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::count;
use crate::error::CoreError;
use crate::eval::Cx;
use crate::ids::{LocalId, Lvl, Mark, MetaId, Name, Origin, TermId};
use crate::term::{Binder, PiClass, Term, Written};
use crate::value::{Env, Value};

/// Whether the value a meta stands for exists at runtime (`lang.md` 1.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MetaMode {
    /// It exists only for the checker, so its solution may use erased things.
    Erased,
    /// It exists at runtime, so its solution may not use an erased variable.
    Runtime,
}

/// One local of a scope: a node of the tree of scopes, over the node of the
/// local before it.
///
/// # Invariants
///
/// `depth` is one more than the depth of `parent`, and zero with no parent.
/// The name, the mark and whether a solution may name the local change only
/// before a meta is made over the node. The parent changes only where a
/// node is put in front of it ([`MetaStore::put_in_front`]), and a rewind
/// puts it back.
pub struct ScopeNode {
    /// The local before it, `None` for the first.
    parent: Option<ScopeId>,
    /// The local it is.
    local: LocalId,
    /// Its place in the scope: how many locals stand before it.
    depth: u32,
    /// The name, for printing only.
    name: Name,
    /// Its mark, which rides along for printing.
    mark: Mark,
    /// True when a solution may name the local. A transparent binding that
    /// is no name evaluates to its value, so no value holds the local.
    kept: bool,
    /// A node above it, for finding the ancestor at a depth in a number of
    /// steps logarithmic in the depth: the skew-binary jumps of Myers.
    jump: Option<ScopeId>,
}

/// What a node of the tree of scopes holds as values, for a node made in the
/// region of the store: a node of a definition left behind has none.
struct NodeValues<'r> {
    /// The type of the local, naming the locals before it by `Free`.
    ty: Value<'r>,
    /// The value of a transparent binding.
    value: Option<Value<'r>>,
}

/// What a solution taken back was: its term, and its value where the meta
/// was made in the region.
type Undone<'r> = Option<(TermId, Option<Value<'r>>)>;

/// A node of the tree of scopes, by its place in the store.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ScopeId(u32);

/// Where a statement opens in the tree of scopes: the node and the meta that
/// will be made next. What is made from here on is what a binding put in
/// front of the statement goes in front of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ScopeMark {
    nodes: u32,
    metas: u32,
}

/// The scope a meta is made in: the node of its innermost local, and
/// whether it stands for a term of the source.
///
/// # Invariants
///
/// `defined` is true for a meta that stands for a term of the source: its
/// solution may name a transparent binding of its scope, which keeps the
/// binding the source wrote instead of its value written out again
/// (`lang.md` 3.4).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct MetaScope {
    pub node: Option<ScopeId>,
    pub defined: bool,
}

/// What is known about one meta, apart from its values: what outlasts the
/// region of its definition.
struct Entry {
    /// Whether it exists at runtime.
    mode: MetaMode,
    /// Where it was made, for the error that reports it unsolved.
    origin: Origin,
    /// The node of the innermost local of its scope. A binding put in front
    /// of the statement the meta was made in, with no local of the statement
    /// pushed before the meta, becomes its node.
    node: Option<ScopeId>,
    /// Whether it stands for a term of the source ([`MetaScope::defined`]).
    defined: bool,
    /// The locals of its scope a solution may name, read once for each
    /// shape of the tree ([`MetaStore::shape`]).
    kept: RefCell<Option<(u64, Rc<[LocalId]>)>>,
    /// Its solution as a term over the locals of its scope, by `Free`, once
    /// something found one.
    solution: Option<TermId>,
}

/// What a meta holds as values, for a meta made in the region of the store:
/// a meta of a definition left behind has none, and its solution is read
/// through its term.
struct Values<'r> {
    /// Its type, written in its scope.
    ty: Value<'r>,
    /// Its type as a closed type, with how many locals of its scope it is
    /// closed over ([`MetaStore::set_closed`]). A binding put in front that
    /// joins the scope makes it one local short, and it is closed again.
    closed: Option<(usize, Value<'r>)>,
    /// The value of its solution, written in its scope.
    solution: Option<Value<'r>>,
}

/// A change to the tree of scopes that a rewind takes back.
enum ScopeChange {
    /// A node put in front of this one: its parent, depth and jump before.
    Node {
        at: ScopeId,
        parent: Option<ScopeId>,
        depth: u32,
        jump: Option<ScopeId>,
    },
    /// A node put in front of the scope of this meta: its node before.
    Meta { meta: MetaId, node: Option<ScopeId> },
}

/// Every meta of a run, in the order they were made.
///
/// # Invariants
///
/// `metas` is in the order the metas were made and `MetaId` indexes it. `undo`
/// holds, oldest first, only changes to metas below `watch`, so a rewind puts
/// back exactly what an older meta lost or was given since the mark.
/// `scope_undo` holds the same for the nodes below `scope_watch` and the
/// metas below `watch` that a node put in front changed.
/// `taken_back`, `changes`, `removals`, `misses` and `shape` only go up,
/// except that `taken_back` goes back to its value at a mark on a rewind.
/// A value read earlier stays true while the counts it saw stay the same.
///
/// `scopes` only grows: a rewind drops the metas made since the mark and
/// leaves the nodes, which no meta left reads. `local_nodes` gives each local
/// the newest node made for it.
///
/// # Called by
///
/// [`crate::eval::Cx`] (the one store of a run), `lus_elab::ctx::Ctx::fresh_meta`.
#[derive(Default)]
pub struct MetaStore<'r> {
    metas: Vec<Entry>,
    /// The values of each meta from `first` on: those made in the region.
    values: Vec<Values<'r>>,
    /// The first meta made in the region.
    first: u32,
    /// How many metas and how many scope nodes [`MetaStore::release`] let
    /// go of.
    released: (u32, u32),
    /// The tree of scopes: one node per local the elaborator brought into
    /// scope.
    scopes: Vec<ScopeNode>,
    /// The values of each scope node from `first_scope` on.
    scope_values: Vec<NodeValues<'r>>,
    /// The first scope node made in the region.
    first_scope: u32,
    /// The node of each local, by its id; `u32::MAX` for a local with none.
    local_nodes: Vec<u32>,
    /// The solution each meta older than the newest mark had before it was
    /// solved or unsolved since, oldest change first. A meta made after a mark
    /// needs none: going back to the mark drops it whole.
    undo: Vec<(MetaId, Undone<'r>)>,
    /// How many metas there were at the newest mark. A change to a meta below
    /// it goes into `undo`; with no mark taken it is zero and nothing does.
    watch: u32,
    /// The changes [`MetaStore::put_in_front`] made to nodes and metas older
    /// than the newest mark, oldest first.
    scope_undo: Vec<ScopeChange>,
    /// How many nodes there were at the newest mark.
    scope_watch: u32,
    /// How many times the tree changed shape: a node put in front, or one
    /// taken back by a rewind. What was read of a scope stays true while it
    /// stays the same.
    shape: u64,
    /// How many solutions were taken back by [`MetaStore::unsolve`]: what
    /// was read of a value before a solution was taken back is told from
    /// what is read after by this count. It goes up, and back to what it was
    /// at a mark the store is taken back to.
    taken_back: u64,
    /// How many times a solution was given, taken back or put back. It only
    /// goes up, so what was read of the solutions stays true while it stays
    /// the same.
    changes: u64,
    /// How many times a solution was taken back or the store was taken back
    /// to a mark. It only goes up. Giving a solution changes no value that
    /// asked for none it found missing, so what was read with no meta found
    /// unsolved stays true while this count stays the same.
    removals: u64,
    /// How many times a meta was asked for and found with no solution. It
    /// only goes up, so a reading that left it the same found none.
    misses: Cell<u64>,
    /// While a reading is open, each meta found with no solution. What was
    /// read stays true while none of them is solved and nothing is taken
    /// back.
    reads: RefCell<Option<Vec<MetaId>>>,
    /// The environments of fresh variables made so far, by their depth:
    /// each holds the variable of every level below it, and shares all but
    /// its last block with the one before it.
    fresh: RefCell<Vec<Env<'r>>>,
}

/// A point in the history of a [`MetaStore`], which the store can be taken
/// back to: how many metas it held, and how many changes to older metas and
/// to the tree of scopes it had written down.
///
/// # Invariants
///
/// `count`, `undo` and `scope_undo` are the lengths of `metas`, `undo` and
/// `scope_undo` of the store it was taken from, so it is valid for that store
/// only.
///
/// # Called by
///
/// `lus_elab::ctx::Ctx::checkpoint`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MetaMark {
    count: u32,
    undo: usize,
    scope_undo: usize,
    /// How many solutions had been taken back: going back puts back the
    /// ones taken back since, so the count goes back with them.
    taken_back: u64,
}

impl<'r> MetaStore<'r> {
    /// A store that holds nothing.
    pub fn new() -> MetaStore<'r> {
        MetaStore::default()
    }

    /// A new meta with no solution, of an empty scope.
    ///
    /// # Cost
    ///
    /// As [`MetaStore::fresh_in`].
    pub fn fresh(&mut self, ty: Value<'r>, mode: MetaMode, origin: Origin) -> MetaId {
        self.fresh_in(ty, mode, origin, MetaScope::default())
    }

    /// A new meta with no solution, made in `scope`, whose type is written
    /// there.
    ///
    /// # Cost
    ///
    /// Pushes one entry: constant time, amortised. The type is moved in, not
    /// cloned, and the scope is a node.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::fresh_meta`.
    pub fn fresh_in(
        &mut self,
        ty: Value<'r>,
        mode: MetaMode,
        origin: Origin,
        scope: MetaScope,
    ) -> MetaId {
        let id = MetaId::new(count(self.metas.len()));
        self.metas.push(Entry {
            mode,
            origin,
            node: scope.node,
            defined: scope.defined,
            kept: RefCell::new(None),
            solution: None,
        });
        self.values.push(Values {
            ty,
            closed: None,
            solution: None,
        });
        id
    }

    /// Keeps the type of a meta as a closed type, written where the meta
    /// was made: a hole is decided with it at the end of the definition,
    /// and the scope it was written in keeps the types of its binders
    /// written once for every hole made there. It is closed over the locals
    /// of the scope a solution may name, as they stand now.
    ///
    /// # Cost
    ///
    /// One [`MetaStore::kept_locals`].
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::note_hole_site`.
    pub fn set_closed(&mut self, meta: MetaId, closed: Value<'r>) {
        let over = self.kept_locals(meta).len();
        if let Some(values) = self.values_mut(meta) {
            values.closed = Some((over, closed));
        }
    }

    /// A node of the tree of scopes: the local `local` over `parent`, with
    /// the value of a transparent binding, or `None` for a variable.
    ///
    /// # Cost
    ///
    /// Pushes one node: constant time, amortised.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::push`, [`MetaStore::put_in_front`].
    pub fn push_scope(
        &mut self,
        parent: Option<ScopeId>,
        local: LocalId,
        name: Name,
        ty: Value<'r>,
        mark: Mark,
        value: Option<Value<'r>>,
    ) -> ScopeId {
        // A transparent binding evaluates to its value, so no value holds
        // the local and no solution names it.
        let kept = value.is_none();
        let id = ScopeId(count(self.scopes.len()));
        let (depth, jump) = self.placed_under(parent);
        self.scopes.push(ScopeNode {
            parent,
            local,
            depth,
            name,
            mark,
            kept,
            jump,
        });
        self.scope_values.push(NodeValues { ty, value });
        let at = local.0 as usize;
        if self.local_nodes.len() <= at {
            self.local_nodes.resize(at.saturating_add(1), u32::MAX);
        }
        if let Some(slot) = self.local_nodes.get_mut(at) {
            *slot = id.0;
        }
        id
    }

    /// The depth and the jump of a node whose parent is `parent`.
    fn placed_under(&self, parent: Option<ScopeId>) -> (u32, Option<ScopeId>) {
        let above = parent.and_then(|parent| self.scopes.get(parent.0 as usize));
        let depth = above.map_or(0, |node| node.depth.saturating_add(1));
        // The jump of a node goes twice as far as its parent's when the
        // parent's jump and that jump's jump cover equal stretches.
        let jump = above.and_then(|node| {
            let first = node.jump.and_then(|id| self.scopes.get(id.0 as usize));
            let second = first
                .and_then(|one| one.jump)
                .and_then(|id| self.scopes.get(id.0 as usize));
            match (first, second) {
                (Some(one), Some(two))
                    if node.depth.saturating_sub(one.depth)
                        == one.depth.saturating_sub(two.depth) =>
                {
                    one.jump
                }
                _ => parent,
            }
        });
        (depth, jump)
    }

    /// Where a statement opens: the node and the meta made next.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::open_front`.
    pub fn scope_mark(&self) -> ScopeMark {
        ScopeMark {
            nodes: count(self.scopes.len()),
            metas: count(self.metas.len()),
        }
    }

    /// Puts a node for `local` after `front` and before every node made
    /// since `since` whose parent is `front`, and makes it the node of every
    /// meta made since `since` whose node is `front`: each meta made inside
    /// the statement has the local in its scope from now on, at its place.
    /// A second binding put in front of the same statement is put after the
    /// first: `front` is then the node of the first. The solutions stay as
    /// they are, since they name the locals by id. Undone by
    /// [`MetaStore::rewind`].
    ///
    /// # Cost
    ///
    /// One node, then one step for each node and each meta made since
    /// `since`: the depth and the jump of each node below the new one are
    /// made again, in the order the nodes were made, which is an order
    /// where a node comes after its parent once the new node is first.
    ///
    /// # Invariants
    ///
    /// Every node made since `since` that has `front` among its ancestors
    /// has a node made since `since` with `front` as its parent among them:
    /// what the statement pushed starts at `front`.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::push_in_front`.
    #[allow(clippy::too_many_arguments)]
    pub fn put_in_front(
        &mut self,
        front: Option<ScopeId>,
        since: ScopeMark,
        local: LocalId,
        name: Name,
        ty: Value<'r>,
        mark: Mark,
        value: Option<Value<'r>>,
    ) -> ScopeId {
        let made = self.push_scope(front, local, name, ty, mark, value);
        self.shape = self.shape.saturating_add(1);
        // The nodes below the new one: those whose parent was `front`, and
        // every node made after one of them.
        let first = since.nodes.min(made.0);
        let mut moved = vec![false; made.0.saturating_sub(first) as usize];
        for at in first..made.0 {
            let Some(node) = self.scopes.get(at as usize) else {
                continue;
            };
            let parent = node.parent;
            let under_moved = parent
                .and_then(|parent| parent.0.checked_sub(first))
                .and_then(|place| moved.get(place as usize).copied())
                .unwrap_or(false);
            let reparent = parent == front;
            if !reparent && !under_moved {
                continue;
            }
            let new_parent = if reparent { Some(made) } else { parent };
            let (depth, jump) = self.placed_under(new_parent);
            let id = ScopeId(at);
            if let Some(node) = self.scopes.get_mut(at as usize) {
                if at < self.scope_watch {
                    self.scope_undo.push(ScopeChange::Node {
                        at: id,
                        parent: node.parent,
                        depth: node.depth,
                        jump: node.jump,
                    });
                }
                node.parent = new_parent;
                node.depth = depth;
                node.jump = jump;
            }
            if let Some(slot) = moved.get_mut((at - first) as usize) {
                *slot = true;
            }
        }
        // A meta made in the statement before any local of it was pushed
        // stands at `front`, and now at the new node.
        for index in since.metas..count(self.metas.len()) {
            let meta = MetaId::new(index);
            let Some(entry) = self.metas.get_mut(index as usize) else {
                continue;
            };
            if entry.node != front {
                continue;
            }
            if index < self.watch {
                self.scope_undo.push(ScopeChange::Meta {
                    meta,
                    node: entry.node,
                });
            }
            entry.node = Some(made);
        }
        made
    }

    /// The node of a scope at `depth`, where the scope ends at `node`, or
    /// `None` when the scope is shallower.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of `node`, through the jumps.
    fn ancestor_at(&self, node: Option<ScopeId>, depth: u32) -> Option<ScopeId> {
        let mut at = node?;
        loop {
            let here = self.scopes.get(at.0 as usize)?;
            if here.depth == depth {
                return Some(at);
            }
            if here.depth < depth {
                return None;
            }
            let jumped = here.jump.filter(|jump| {
                self.scopes
                    .get(jump.0 as usize)
                    .is_some_and(|n| n.depth >= depth)
            });
            at = jumped.or(here.parent)?;
        }
    }

    /// The node of a local in the scope ending at `node`, or `None` when
    /// the local is not in that scope.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of the scope ([`MetaStore::ancestor_at`]).
    fn node_in(&self, node: Option<ScopeId>, local: LocalId) -> Option<&ScopeNode> {
        let own = *self.local_nodes.get(local.0 as usize)?;
        let depth = self.scopes.get(own as usize)?.depth;
        self.ancestor_at(node, depth)
            .and_then(|found| self.scopes.get(found.0 as usize))
            .filter(|found| found.local == local)
    }

    /// True when a meta made over the scope ending at `node` may name the
    /// local, as [`MetaStore::keeps`] says of a meta.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of the scope ([`MetaStore::ancestor_at`]).
    ///
    /// # Called by
    ///
    /// `crate::quote::quotable_over`.
    pub fn scope_keeps(&self, node: Option<ScopeId>, local: LocalId, defined: bool) -> bool {
        self.node_in(node, local)
            .is_some_and(|found| found.kept || defined)
    }

    /// True when a solution of `meta` may name the local: a local of its
    /// scope that is no transparent binding, or a name, or any local of the
    /// scope of a meta that stands for a term of the source.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of its scope ([`MetaStore::ancestor_at`]).
    ///
    /// # Called by
    ///
    /// `lus_elab::unify::rename::Rename::target`.
    pub fn keeps(&self, meta: MetaId, local: LocalId) -> bool {
        let Some(entry) = self.metas.get(meta.index() as usize) else {
            return false;
        };
        self.scope_keeps(entry.node, local, entry.defined)
    }

    /// True when the scope of `meta` is a part of the scope of `of`: every
    /// local of the one is a local of the other.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of the scope of `of` ([`MetaStore::ancestor_at`]).
    ///
    /// # Called by
    ///
    /// `lus_elab::unify::rename::Rename::other_meta`.
    pub fn scope_part_of(&self, meta: MetaId, of: MetaId) -> bool {
        let node = |meta: MetaId| {
            self.metas
                .get(meta.index() as usize)
                .map(|entry| entry.node)
        };
        let (Some(mine), Some(theirs)) = (node(meta), node(of)) else {
            return false;
        };
        let Some(mine) = mine else {
            return true;
        };
        self.scopes
            .get(mine.0 as usize)
            .is_some_and(|here| self.ancestor_at(theirs, here.depth) == Some(mine))
    }

    /// True when the local stands in the scope of `meta`, kept or not.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of its scope ([`MetaStore::ancestor_at`]).
    pub fn in_scope(&self, meta: MetaId, local: LocalId) -> bool {
        self.metas
            .get(meta.index() as usize)
            .is_some_and(|entry| self.node_in(entry.node, local).is_some())
    }

    /// Changes the mark of a node, or makes its local one a solution may
    /// name. Only the newest node is changed, before any meta is made over
    /// it: a name is given right after its binding (`lang.md` 4.2), and a
    /// binding written `0` is marked right after it is pushed.
    ///
    /// # Cost
    ///
    /// Constant.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::mark_erased`, `lus_elab::ctx::Ctx::push_named`.
    pub fn amend_scope(&mut self, id: ScopeId, mark: Option<Mark>, kept: bool) {
        if let Some(node) = self.scopes.get_mut(id.0 as usize) {
            if let Some(mark) = mark {
                node.mark = mark;
            }
            node.kept |= kept;
        }
    }

    /// Gives a meta its solution: the value, written in its scope, and the
    /// same as a term over the locals of its scope. A meta is solved once
    /// only, and a second solution is refused and never a panic.
    ///
    /// # Cost
    ///
    /// One lookup and one store of the solution, constant time. When the meta is
    /// older than the last mark, one entry is also pushed on `undo`.
    ///
    /// # Called by
    ///
    /// `lus_elab::unify::Solver::solve`, [`solve_with_value`].
    pub fn solve(
        &mut self,
        meta: MetaId,
        solution: Value<'r>,
        term: TermId,
    ) -> Result<(), CoreError> {
        let entry = self
            .metas
            .get_mut(meta.index() as usize)
            .ok_or(CoreError::BadId)?;
        if entry.solution.is_some() {
            return Err(CoreError::AlreadySolved);
        }
        entry.solution = Some(term);
        if let Some(values) = self.values_mut(meta) {
            values.solution = Some(solution);
        }
        self.changes = self.changes.saturating_add(1);
        if meta.index() < self.watch {
            self.undo.push((meta, None));
        }
        Ok(())
    }

    /// Takes the solution of a meta back, so that it can be solved again. It
    /// exists for a search that tries solutions in turn and has to undo the
    /// one that did not fit; a meta with no solution stays as it is.
    ///
    /// # Cost
    ///
    /// Constant time: the old solution is moved out of the entry, and pushed on
    /// `undo` when the meta is older than the last mark. No value is cloned.
    ///
    /// # Called by
    ///
    /// `lus_elab::holes::Decide::attempt`.
    pub fn unsolve(&mut self, meta: MetaId) -> Result<(), CoreError> {
        let entry = self
            .metas
            .get_mut(meta.index() as usize)
            .ok_or(CoreError::BadId)?;
        let was = entry.solution.take().map(|term| {
            (
                term,
                self.values_mut(meta)
                    .and_then(|values| values.solution.take()),
            )
        });
        if was.is_some() {
            self.taken_back = self.taken_back.saturating_add(1);
            self.changes = self.changes.saturating_add(1);
            self.removals = self.removals.saturating_add(1);
        }
        if meta.index() < self.watch && was.is_some() {
            self.undo.push((meta, was));
        }
        Ok(())
    }

    /// How many solutions [`MetaStore::unsolve`] took back so far. A value
    /// with no unsolved meta stays so while this count stays the same and
    /// the store is not taken back to a mark.
    pub fn taken_back(&self) -> u64 {
        self.taken_back
    }

    /// How many times a solution changed: given, taken back, or put back by
    /// a rewind. It only goes up.
    pub fn changes(&self) -> u64 {
        self.changes
    }

    /// How many times a solution was taken back, or put back to none or to
    /// another by a rewind. It only goes up.
    pub fn removals(&self) -> u64 {
        self.removals
    }

    /// How many times a meta was asked for and found with no solution. It
    /// only goes up.
    pub fn misses(&self) -> u64 {
        self.misses.get()
    }

    /// How many times the tree of scopes changed shape. It only goes up.
    pub fn shape(&self) -> u64 {
        self.shape
    }

    /// The point the store stands at now, for [`MetaStore::rewind`]. From here
    /// on a solution given to or taken from an older meta, and a node put in
    /// front of an older node, is written down, so that the rewind can put
    /// back what it was.
    ///
    /// # Cost
    ///
    /// Constant time. It copies four counters and raises the watches.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::checkpoint`.
    pub fn mark(&mut self) -> MetaMark {
        let count = self.count();
        self.watch = self.watch.max(count);
        self.scope_watch = self.scope_watch.max(self.scope_count());
        MetaMark {
            count,
            undo: self.undo.len(),
            scope_undo: self.scope_undo.len(),
            taken_back: self.taken_back,
        }
    }

    /// Takes back every meta made since `mark`, every solution an older
    /// meta was given or lost since, and every node put in front of an
    /// older node since, the newest first. A mark newer than the store,
    /// which only a mark of another store can be, changes nothing.
    ///
    /// # Cost
    ///
    /// Pops one entry of `undo` per change since `mark` and one of
    /// `scope_undo` per node or meta a node put in front changed, then drops
    /// the metas made since by truncating, so it is linear in the changes and
    /// in the metas undone, and walks no older meta. It counts as a change
    /// and as a removal on every call, even when nothing is undone, so every
    /// reading taken before it stops being true.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::go_back`.
    pub fn rewind(&mut self, mark: MetaMark) {
        self.changes = self.changes.saturating_add(1);
        self.removals = self.removals.saturating_add(1);
        while self.undo.len() > mark.undo {
            let Some((meta, was)) = self.undo.pop() else {
                break;
            };
            if let Some(entry) = self.metas.get_mut(meta.index() as usize) {
                entry.solution = was.map(|(term, _)| term);
            }
            if let Some(values) = self.values_mut(meta) {
                values.solution = was.and_then(|(_, value)| value);
            }
        }
        if self.scope_undo.len() > mark.scope_undo {
            self.shape = self.shape.saturating_add(1);
        }
        while self.scope_undo.len() > mark.scope_undo {
            match self.scope_undo.pop() {
                Some(ScopeChange::Node {
                    at,
                    parent,
                    depth,
                    jump,
                }) => {
                    if let Some(node) = self.scopes.get_mut(at.0 as usize) {
                        node.parent = parent;
                        node.depth = depth;
                        node.jump = jump;
                    }
                }
                Some(ScopeChange::Meta { meta, node }) => {
                    if let Some(entry) = self.metas.get_mut(meta.index() as usize) {
                        entry.node = node;
                    }
                }
                None => break,
            }
        }
        self.metas.truncate(mark.count as usize);
        self.values
            .truncate((mark.count as usize).saturating_sub(self.first as usize));
        self.taken_back = mark.taken_back;
    }

    /// The value of the solution of a meta, with every local of its scope
    /// standing for itself, or `None` when it has none or there is no such
    /// meta.
    ///
    /// # Cost
    ///
    /// Constant time. It returns a borrow of the solution and clones nothing. A
    /// meta with no solution adds one to `misses` and, while a reading is open,
    /// pushes the meta on the list of the reading.
    ///
    /// # Called by
    ///
    /// [`crate::eval::force_borrowed`], `crate::quote::quote_in`,
    /// `crate::zonk::unsolved_in_term`, `crate::zonk::unsolved_in_value`,
    /// `crate::strict::Run::whnf`.
    pub fn lookup(&self, meta: MetaId) -> Option<&Value<'r>> {
        let Some(entry) = self.metas.get(meta.index() as usize) else {
            self.misses.set(self.misses.get().saturating_add(1));
            return None;
        };
        // A meta of a definition left behind has its solution as a term
        // only: it is solved, and no miss.
        if entry.solution.is_some() {
            return self
                .values(meta)
                .and_then(|values| values.solution.as_ref());
        }
        self.misses.set(self.misses.get().saturating_add(1));
        if let Some(reads) = self.reads.borrow_mut().as_mut() {
            reads.push(meta);
        }
        None
    }

    /// True when the meta has a solution, whether its value is here or only
    /// its term, for a meta of a definition left behind. It does not count
    /// as a look at the solution.
    pub fn has_solution(&self, meta: MetaId) -> bool {
        self.metas
            .get(meta.index() as usize)
            .is_some_and(|entry| entry.solution.is_some())
    }

    /// Opens a reading: from here on each meta asked for and found with no
    /// solution is written down, until [`MetaStore::end_reading`].
    ///
    /// # Called by
    ///
    /// `lus_elab::unify::Read::begin`.
    pub fn begin_reading(&self) {
        *self.reads.borrow_mut() = Some(Vec::new());
    }

    /// True while a reading is open.
    pub fn reading(&self) -> bool {
        self.reads.borrow().is_some()
    }

    /// Closes the reading and gives the metas it found with no solution,
    /// each once, oldest first.
    ///
    /// # Cost
    ///
    /// Sorts the metas found with no solution and drops the repeats: linear in
    /// the lookups that missed, times their logarithm.
    ///
    /// # Called by
    ///
    /// `lus_elab::unify::Read::end`.
    pub fn end_reading(&self) -> Vec<MetaId> {
        let mut found = self.reads.borrow_mut().take().unwrap_or_default();
        found.sort();
        found.dedup();
        found
    }

    /// The type of a meta, written in its scope.
    pub fn ty(&self, meta: MetaId) -> Option<&Value<'r>> {
        Some(&self.values(meta)?.ty)
    }

    /// The solution of a meta as a term over the locals of its scope, by
    /// `Free`, or `None` when it has none. It does not count as a look at
    /// the solution. A binding put in front of the scope later leaves it
    /// valid: it names the locals it names, which are still in scope.
    pub fn solution_term(&self, meta: MetaId) -> Option<TermId> {
        self.metas.get(meta.index() as usize)?.solution
    }

    /// How many locals the scope of a meta has, kept or not. A meta nobody
    /// made has none.
    ///
    /// # Cost
    ///
    /// Constant: the depth of its node.
    pub fn scope_len(&self, meta: MetaId) -> u32 {
        self.metas
            .get(meta.index() as usize)
            .and_then(|entry| entry.node)
            .and_then(|node| self.scopes.get(node.0 as usize))
            .map_or(0, |node| node.depth.saturating_add(1))
    }

    /// True for a meta that stands for a term of the source, whose solution
    /// may name a transparent binding of its scope.
    pub fn names_definitions(&self, meta: MetaId) -> bool {
        self.metas
            .get(meta.index() as usize)
            .is_some_and(|entry| entry.defined)
    }

    /// True once the definition of a meta ended and it let go of its scope.
    pub fn is_released(&self, meta: MetaId) -> bool {
        meta.index() < self.released.0 && (meta.index() as usize) < self.metas.len()
    }

    /// The scope a meta was made in, as it stands now.
    pub fn scope(&self, meta: MetaId) -> Option<MetaScope> {
        let entry = self.metas.get(meta.index() as usize)?;
        Some(MetaScope {
            node: entry.node,
            defined: entry.defined,
        })
    }

    /// The values of a meta made in the region, `None` for one of a
    /// definition left behind.
    fn values(&self, meta: MetaId) -> Option<&Values<'r>> {
        let at = meta.index().checked_sub(self.first)?;
        self.values.get(at as usize)
    }

    /// The same, to change.
    fn values_mut(&mut self, meta: MetaId) -> Option<&mut Values<'r>> {
        let at = meta.index().checked_sub(self.first)?;
        self.values.get_mut(at as usize)
    }

    /// The values of a scope node made in the region.
    fn scope_values(&self, id: ScopeId) -> Option<&NodeValues<'r>> {
        let at = id.0.checked_sub(self.first_scope)?;
        self.scope_values.get(at as usize)
    }

    /// The locals of the scope of a meta that a solution may name, the
    /// outermost first: every local of its scope but a transparent binding
    /// that is no name, which a meta that stands for a term of the source
    /// may name too.
    ///
    /// # Cost
    ///
    /// The first time for each shape of the tree, one walk of the scope from
    /// its innermost local: linear in the locals. Then a pointer copy.
    ///
    /// # Called by
    ///
    /// [`closed_type`], [`opened`], [`MetaStore::set_closed`],
    /// `lus_elab::unify::rename::Rename::other_meta`.
    pub fn kept_locals(&self, meta: MetaId) -> Rc<[LocalId]> {
        let Some(entry) = self.metas.get(meta.index() as usize) else {
            return Rc::from(Vec::new());
        };
        if let Some((shape, kept)) = entry.kept.borrow().as_ref()
            && *shape == self.shape
        {
            return Rc::clone(kept);
        }
        let mut locals: Vec<LocalId> = self
            .binders(entry.node)
            .filter(|node| node.kept || entry.defined)
            .map(|node| node.local)
            .collect();
        locals.reverse();
        let kept: Rc<[LocalId]> = Rc::from(locals);
        entry.kept.replace(Some((self.shape, Rc::clone(&kept))));
        kept
    }

    /// Every local of the scope of a meta, kept or not, the outermost first.
    ///
    /// # Cost
    ///
    /// One walk of the scope: linear in its locals.
    pub fn scope_locals(&self, meta: MetaId) -> Vec<LocalId> {
        let node = self
            .metas
            .get(meta.index() as usize)
            .and_then(|entry| entry.node);
        let mut locals: Vec<LocalId> = self.binders(node).map(|node| node.local).collect();
        locals.reverse();
        locals
    }

    /// An environment of `depth` fresh variables, each at its own level:
    /// what a closed term is read under.
    ///
    /// # Cost
    ///
    /// Constant for a depth made before; otherwise one push for each level
    /// past the deepest made so far.
    ///
    /// # Called by
    ///
    /// `lus_elab::hypotheses::fresh_env`.
    pub fn fresh_env(&self, region: &'r Region, depth: Lvl) -> Env<'r> {
        let mut fresh = self.fresh.borrow_mut();
        if fresh.is_empty() {
            fresh.push(Env::empty());
        }
        while fresh.len() <= depth.0 as usize {
            let level = Lvl(count(fresh.len()).saturating_sub(1));
            let next = fresh.last().map(|env| env.push(region, Value::var(level)));
            fresh.push(next.unwrap_or_default());
        }
        fresh.get(depth.0 as usize).cloned().unwrap_or_default()
    }

    /// The names of the locals of the scope of a meta, the outermost first:
    /// what its type is printed under.
    ///
    /// # Cost
    ///
    /// One walk of the scope: linear in its locals.
    pub fn scope_names(&self, meta: MetaId) -> Vec<Name> {
        let node = self
            .metas
            .get(meta.index() as usize)
            .and_then(|entry| entry.node);
        let mut names: Vec<Name> = self.binders(node).map(|binder| binder.name).collect();
        names.reverse();
        names
    }

    /// The locals from `node` up, each with its id, the innermost first.
    fn binder_ids(&self, node: Option<ScopeId>) -> impl Iterator<Item = (ScopeId, &ScopeNode)> {
        std::iter::successors(
            node.and_then(|id| Some((id, self.scopes.get(id.0 as usize)?))),
            |(_, node)| {
                let parent = node.parent?;
                Some((parent, self.scopes.get(parent.0 as usize)?))
            },
        )
    }

    /// The locals of a scope, the innermost first.
    fn binders(&self, node: Option<ScopeId>) -> impl Iterator<Item = &ScopeNode> {
        std::iter::successors(
            node.and_then(|node| self.scopes.get(node.0 as usize)),
            |node| {
                node.parent
                    .and_then(|parent| self.scopes.get(parent.0 as usize))
            },
        )
    }

    /// The mode of a meta.
    pub fn mode(&self, meta: MetaId) -> Option<MetaMode> {
        Some(self.metas.get(meta.index() as usize)?.mode)
    }

    /// Where a meta was made.
    pub fn origin(&self, meta: MetaId) -> Option<Origin> {
        Some(self.metas.get(meta.index() as usize)?.origin)
    }

    /// True when the store holds this meta and it has a solution.
    ///
    /// # Cost
    ///
    /// One [`MetaStore::lookup`], so a meta with no solution counts as a miss and
    /// joins the open reading.
    ///
    /// # Called by
    ///
    /// `crate::quote::quote_in`, [`crate::zonk::zonk_at`].
    pub fn is_solved(&self, meta: MetaId) -> bool {
        self.lookup(meta).is_some() || self.has_solution(meta)
    }

    /// How many metas the store holds.
    pub fn count(&self) -> u32 {
        count(self.metas.len())
    }

    /// How many nodes the tree of scopes holds.
    pub fn scope_count(&self) -> u32 {
        count(self.scopes.len())
    }

    /// Takes back the solutions of the metas from `from` on, whose
    /// definition is done and whose terms the store wrote again elsewhere
    /// ([`crate::store::TermStore::cut_back`]): a solution that stayed would
    /// read terms that are no more. They are let go of as
    /// [`MetaStore::release`] says too.
    ///
    /// # Cost
    ///
    /// One step for each meta from `from` on, and one release.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::compact_definition`.
    pub fn forget_solutions(&mut self, from: u32) {
        for entry in self.metas.iter_mut().skip(from as usize) {
            entry.solution = None;
        }
        let first = self.first;
        for values in self
            .values
            .iter_mut()
            .skip(from.saturating_sub(first) as usize)
        {
            values.solution = None;
        }
        self.removals = self.removals.saturating_add(1);
        self.changes = self.changes.saturating_add(1);
        self.release();
    }

    /// Lets go of what every meta and every scope node made so far holds
    /// for reading their scopes: the closed types, the types and the values
    /// of the locals. The definitions they were made in are written and
    /// zonked, and read none of it again; a solution stays, for a term of
    /// another definition that still names one of its metas. A reading of
    /// such a meta that would need its scope is `BadId`.
    ///
    /// # Cost
    ///
    /// One step for each meta and each node made since the last release.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::begin_definition`.
    pub fn release(&mut self) {
        let (metas, scopes) = self.released;
        for values in self
            .values
            .iter_mut()
            .skip(metas.saturating_sub(self.first) as usize)
        {
            values.closed = None;
        }
        let blank = Value::Integer(crate::integer::IntegerType::U64, 0);
        let skip = scopes.saturating_sub(self.first_scope) as usize;
        for held in self.scope_values.iter_mut().skip(skip) {
            held.ty = blank;
            held.value = None;
        }
        // A definition that ended is put in front of no more: what its
        // nodes and metas were is not taken back.
        self.scope_undo.clear();
        self.released = (count(self.metas.len()), count(self.scopes.len()));
    }

    /// The store over another region: every meta keeps its id, its mode, its
    /// origin, its scope by node, and its solution as a term. What it held
    /// as values, its type, the value of its solution and the types of the
    /// locals of its scope, is left behind with the region, as
    /// [`MetaStore::release`] lets go of the scope. A meta of a definition
    /// left behind reads its solution through the term
    /// ([`crate::eval::solved`]).
    ///
    /// # Cost
    ///
    /// Constant: the metas and the scope nodes move over, and the values of
    /// those made in the region are dropped with it.
    ///
    /// # Called by
    ///
    /// [`crate::eval::Cx::rebrand`].
    pub fn rebrand<'q>(self) -> MetaStore<'q> {
        let released = (count(self.metas.len()), count(self.scopes.len()));
        MetaStore {
            metas: self.metas,
            values: Vec::new(),
            first: released.0,
            released,
            scopes: self.scopes,
            scope_values: Vec::new(),
            first_scope: released.1,
            local_nodes: self.local_nodes,
            undo: Vec::new(),
            watch: 0,
            scope_undo: Vec::new(),
            scope_watch: 0,
            shape: self.shape,
            taken_back: self.taken_back,
            changes: self.changes,
            removals: self.removals,
            misses: self.misses,
            reads: RefCell::new(None),
            fresh: RefCell::new(Vec::new()),
        }
    }
}

/// One local a closed type is a function of: its id, name, type (a value
/// naming the locals before it by `Free`) and mark.
pub type ClosedBinder<'r> = (LocalId, Name, Value<'r>, Mark);

/// The type of a meta as a closed type: the `Pi` over the locals of its
/// scope a solution may name, to its type. It is what a reader of the goal
/// of a hole reads, and what a closed solution is a function of.
///
/// # Cost
///
/// Constant for a meta whose closed type was kept where it was made and
/// whose scope gained no local since. Otherwise one walk of the scope, and
/// what [`closed_over`] costs.
///
/// # Called by
///
/// `lus_elab::holes::Decide::solve`, `lus_decide::closed::atom_type`.
pub fn closed_type<'r>(cx: &mut Cx<'r>, meta: MetaId) -> Result<Value<'r>, CoreError> {
    let over = cx.metas().kept_locals(meta).len();
    if let Some((was, closed)) = cx.metas().values(meta).and_then(|values| values.closed)
        && was == over
    {
        return Ok(closed);
    }
    if cx.metas().is_released(meta) {
        return Err(CoreError::BadId);
    }
    let ty = cx.metas().ty(meta).cloned().ok_or(CoreError::BadId)?;
    let scope = cx.metas().scope(meta).ok_or(CoreError::BadId)?;
    let (node, defined) = (scope.node, scope.defined);
    let blank = Value::Integer(crate::integer::IntegerType::U64, 0);
    let binders: Vec<ClosedBinder> = cx
        .metas()
        .binder_ids(node)
        .filter(|(_, binder)| binder.kept || defined)
        .map(|(id, binder)| {
            let ty = cx.metas().scope_values(id).map_or(blank, |held| held.ty);
            (binder.local, binder.name, ty, binder.mark)
        })
        .collect();
    let binders: Vec<ClosedBinder> = binders.into_iter().rev().collect();
    closed_over(cx, &binders, &ty)
}

/// The `Pi` over `binders`, the outermost first, to `ty`: each type and
/// `ty` are written where the elaborator stands, naming the locals by
/// `Free`, and the locals of `binders` are abstracted out of them. A type
/// that names a local that is none of `binders` cannot be closed over them,
/// and is `BadId`.
///
/// # Cost
///
/// One quote of each type and of `ty`, one abstraction of the telescope and
/// of the result over the locals, and one evaluation of the `Pi`.
///
/// # Called by
///
/// [`closed_type`], `lus_elab::ctx::Ctx::closed_over`.
pub fn closed_over<'r>(
    cx: &mut Cx<'r>,
    binders: &[ClosedBinder<'r>],
    ty: &Value<'r>,
) -> Result<Value<'r>, CoreError> {
    let locals: Vec<LocalId> = binders.iter().map(|(local, ..)| *local).collect();
    let mut telescope = Vec::with_capacity(binders.len());
    for (_, name, ty, mark) in binders {
        let ty = crate::quote::quote(cx, Lvl(0), ty, crate::quote::QuoteMode::Folded)?;
        telescope.push(Binder::new(*name, ty, Written::from_mark(*mark), false));
    }
    let result = crate::quote::quote(cx, Lvl(0), ty, crate::quote::QuoteMode::Folded)?;
    let result = crate::abstraction::abstract_locals(cx, result, &locals)?;
    let written = match telescope.is_empty() {
        true => result,
        false => {
            let telescope = crate::abstraction::abstract_telescope(cx, &telescope, &locals)?;
            let telescope = cx.store_mut().add_telescope(&telescope);
            let pi = Term::Pi(telescope, result, PiClass::Computed);
            cx.store_mut().add(pi, Origin::CHECKER)
        }
    };
    // What is left free names a local the type is no function of.
    if !cx.store().holds_no_free(written) {
        return Err(CoreError::BadId);
    }
    crate::eval::eval(cx, &Env::empty(), written)
}

/// The value a meta takes from a closed solution, a function of the locals
/// of its scope a solution may name: that function applied to what each of
/// those locals is where the elaborator stands, the local itself or, for a
/// binding a meta that stands for a term of the source names, its value.
///
/// # Cost
///
/// One look at the local context for each local a solution may name, and
/// one application.
///
/// # Called by
///
/// `lus_elab::holes::Decide::solve`.
pub fn opened<'r>(cx: &Cx<'r>, meta: MetaId, closed: Value<'r>) -> Result<Value<'r>, CoreError> {
    let kept = cx.metas().kept_locals(meta);
    if kept.is_empty() {
        return Ok(closed);
    }
    let args: Vec<Value> = kept
        .iter()
        .map(|local| {
            cx.local_value(*local)
                .unwrap_or_else(|| Value::free(*local))
        })
        .collect();
    crate::eval::apply(cx, closed, cx.region().run(args))
}

/// Solves a meta with a value written in its scope: the value, and the term
/// it quotes to where the elaborator stands, which names the locals of the
/// scope by `Free`.
///
/// # Cost
///
/// One quote of the value.
///
/// # Called by
///
/// `lus_elab::holes::Decide::solve`, `lus_elab::ctx::Ctx`.
pub fn solve_with_value<'r>(
    cx: &mut Cx<'r>,
    meta: MetaId,
    value: Value<'r>,
) -> Result<(), CoreError> {
    let term = crate::quote::quote(cx, Lvl(0), &value, crate::quote::QuoteMode::Folded)?;
    cx.metas_mut().solve(meta, value, term)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{LevelId, Lvl};

    fn a_type<'r>() -> Value<'r> {
        Value::Sort(LevelId::new(0), crate::term::SortClass::Any)
    }

    fn level_of(value: Option<&Value>) -> Option<Lvl> {
        match value {
            Some(Value::Rigid(crate::value::Head::Var(level), _)) => Some(*level),
            _ => None,
        }
    }

    #[test]
    fn a_meta_is_solved_once_only() {
        let mut store = MetaStore::new();
        let meta = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        assert_eq!(
            store.solve(meta, Value::var(Lvl(3)), TermId::new(0)),
            Ok(())
        );
        assert_eq!(
            store.solve(meta, Value::var(Lvl(4)), TermId::new(0)),
            Err(CoreError::AlreadySolved)
        );
        // The first solution stays.
        assert_eq!(level_of(store.lookup(meta)), Some(Lvl(3)));
    }

    #[test]
    fn an_unsolved_meta_takes_a_new_solution() {
        let mut store = MetaStore::new();
        let meta = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        assert_eq!(
            store.solve(meta, Value::var(Lvl(3)), TermId::new(0)),
            Ok(())
        );
        assert_eq!(store.unsolve(meta), Ok(()));
        assert!(!store.is_solved(meta));
        assert_eq!(
            store.solve(meta, Value::var(Lvl(4)), TermId::new(0)),
            Ok(())
        );
        assert_eq!(level_of(store.lookup(meta)), Some(Lvl(4)));
        // Taking back what is not there changes nothing.
        let other = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        assert_eq!(store.unsolve(other), Ok(()));
        assert!(!store.is_solved(other));
        assert_eq!(store.unsolve(MetaId::new(9)), Err(CoreError::BadId));
    }

    #[test]
    fn a_rewind_drops_the_metas_made_since_the_mark() {
        let mut store = MetaStore::new();
        let kept = store.fresh(a_type(), MetaMode::Erased, Origin(1));
        let mark = store.mark();
        let dropped = store.fresh(a_type(), MetaMode::Runtime, Origin(2));
        assert_eq!(
            store.solve(dropped, Value::var(Lvl(0)), TermId::new(0)),
            Ok(())
        );
        store.rewind(mark);
        assert_eq!(store.count(), 1);
        assert!(store.ty(dropped).is_none());
        assert!(!store.is_solved(kept));
        // The id is handed out again, with no solution.
        let again = store.fresh(a_type(), MetaMode::Erased, Origin(3));
        assert_eq!(again, dropped);
        assert!(!store.is_solved(again));
        assert_eq!(store.origin(again), Some(Origin(3)));
    }

    #[test]
    fn a_rewind_puts_back_the_solutions_of_older_metas() {
        let mut store = MetaStore::new();
        let open = store.fresh(a_type(), MetaMode::Erased, Origin(1));
        let solved = store.fresh(a_type(), MetaMode::Erased, Origin(2));
        assert_eq!(
            store.solve(solved, Value::var(Lvl(3)), TermId::new(0)),
            Ok(())
        );
        let mark = store.mark();
        assert_eq!(
            store.solve(open, Value::var(Lvl(1)), TermId::new(0)),
            Ok(())
        );
        assert_eq!(store.unsolve(solved), Ok(()));
        assert_eq!(
            store.solve(solved, Value::var(Lvl(4)), TermId::new(0)),
            Ok(())
        );
        store.rewind(mark);
        assert!(!store.is_solved(open));
        assert_eq!(level_of(store.lookup(solved)), Some(Lvl(3)));
    }

    #[test]
    fn marks_rewind_in_turn() {
        let mut store = MetaStore::new();
        let first = store.fresh(a_type(), MetaMode::Erased, Origin(1));
        let outer = store.mark();
        let second = store.fresh(a_type(), MetaMode::Erased, Origin(2));
        let inner = store.mark();
        assert_eq!(
            store.solve(first, Value::var(Lvl(1)), TermId::new(0)),
            Ok(())
        );
        assert_eq!(
            store.solve(second, Value::var(Lvl(2)), TermId::new(0)),
            Ok(())
        );
        store.rewind(inner);
        assert!(!store.is_solved(first));
        assert!(!store.is_solved(second));
        assert_eq!(store.count(), 2);
        assert_eq!(
            store.solve(first, Value::var(Lvl(5)), TermId::new(0)),
            Ok(())
        );
        store.rewind(outer);
        assert!(!store.is_solved(first));
        assert_eq!(store.count(), 1);
    }

    #[test]
    fn a_binding_put_in_front_joins_the_scope_of_what_the_statement_made() {
        let mut store = MetaStore::new();
        let (a, b, c, d) = (LocalId(0), LocalId(1), LocalId(2), LocalId(3));
        let first = store.push_scope(None, a, Name(0), a_type(), Mark::Many, None);
        let outer = store.fresh_in(
            a_type(),
            MetaMode::Erased,
            Origin(1),
            MetaScope {
                node: Some(first),
                defined: false,
            },
        );
        // The statement opens after `a`.
        let since = store.scope_mark();
        let at_front = store.fresh_in(
            a_type(),
            MetaMode::Erased,
            Origin(2),
            MetaScope {
                node: Some(first),
                defined: false,
            },
        );
        let second = store.push_scope(Some(first), b, Name(0), a_type(), Mark::Many, None);
        let third = store.push_scope(Some(second), c, Name(0), a_type(), Mark::Many, None);
        let inner = store.fresh_in(
            a_type(),
            MetaMode::Erased,
            Origin(3),
            MetaScope {
                node: Some(third),
                defined: false,
            },
        );
        assert_eq!(&*store.kept_locals(inner), &[a, b, c]);
        let mark = store.mark();
        let put = store.put_in_front(Some(first), since, d, Name(0), a_type(), Mark::Many, None);
        // Each meta of the statement has `d` in its scope, at its place.
        assert_eq!(&*store.kept_locals(inner), &[a, d, b, c]);
        assert_eq!(&*store.kept_locals(at_front), &[a, d]);
        assert!(store.keeps(inner, d) && store.keeps(inner, c));
        assert_eq!(
            store.scope(at_front).and_then(|scope| scope.node),
            Some(put)
        );
        // A meta made before the statement opened does not.
        assert_eq!(&*store.kept_locals(outer), &[a]);
        assert!(!store.keeps(outer, d));
        assert_eq!(store.scope_len(inner), 4);
        // The rewind takes the node back out.
        store.rewind(mark);
        assert_eq!(&*store.kept_locals(inner), &[a, b, c]);
        assert_eq!(&*store.kept_locals(at_front), &[a]);
        assert!(!store.keeps(inner, d));
    }

    #[test]
    fn a_transparent_binding_is_in_scope_and_not_kept() {
        let mut store = MetaStore::new();
        let (a, b) = (LocalId(0), LocalId(1));
        let first = store.push_scope(None, a, Name(0), a_type(), Mark::Many, None);
        let bound = Some(a_type());
        let second = store.push_scope(Some(first), b, Name(0), a_type(), Mark::Many, bound);
        let scope = |defined| MetaScope {
            node: Some(second),
            defined,
        };
        let plain = store.fresh_in(a_type(), MetaMode::Erased, Origin(1), scope(false));
        let source = store.fresh_in(a_type(), MetaMode::Erased, Origin(2), scope(true));
        assert!(store.in_scope(plain, b) && !store.keeps(plain, b));
        assert_eq!(&*store.kept_locals(plain), &[a]);
        assert_eq!(&*store.kept_locals(source), &[a, b]);
        assert!(!store.keeps(plain, LocalId(7)));
    }

    #[test]
    fn a_reading_gives_the_metas_it_found_with_no_solution() {
        let mut store = MetaStore::new();
        let solved = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        let open = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        let other = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        assert_eq!(
            store.solve(solved, Value::var(Lvl(0)), TermId::new(0)),
            Ok(())
        );
        // Nothing is written down outside a reading.
        assert!(!store.is_solved(other));
        store.begin_reading();
        assert!(store.lookup(open).is_none());
        assert!(store.is_solved(solved));
        assert!(!store.is_solved(open));
        assert_eq!(store.end_reading(), vec![open]);
        // A closed reading gives nothing more.
        assert!(!store.is_solved(other));
        assert_eq!(store.end_reading(), Vec::new());
    }
}
