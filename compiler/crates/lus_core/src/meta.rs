//! The metavariables. A meta stands for a value of the scope it was made
//! in, and refers to that scope instead of copying it: its type and its
//! solution are written in the scope, at its levels, and `Term::Meta(m)`
//! alone is the meta applied to the variables of its scope. The binders of
//! every scope are one persistent tree, a node per binder, shared by every
//! meta made under it. Unification is in `lus_elab`; the store is here
//! because `force` needs to see through a solved meta.

use crate::region::Region;
use std::cell::{Cell, OnceCell, RefCell};
use std::rc::Rc;

use crate::count;
use crate::error::CoreError;
use crate::eval::Cx;
use crate::ids::{Lvl, Mark, MetaId, Name, Origin, TermId};
use crate::term::{Binder, PiClass, Term, Written};
use crate::value::{Env, Lineage, Value};

/// Whether the value a meta stands for exists at runtime (`lang.md` 1.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MetaMode {
    /// It exists only for the checker, so its solution may use erased things.
    Erased,
    /// It exists at runtime, so its solution may not use an erased variable.
    Runtime,
}

/// One binder of a scope: a node of the tree of scopes, over the node of
/// the binder before it.
///
/// # Invariants
///
/// `level` is one more than the level of `parent`, and zero with no
/// parent. A node is never changed once a meta is made over it.
pub struct ScopeNode {
    /// The binder before it, `None` for the first.
    parent: Option<ScopeId>,
    /// The level of its variable.
    level: Lvl,
    /// The name, for printing only.
    name: Name,
    /// Its mark, which rides along for printing.
    mark: Mark,
    /// True when a solution may name its variable. A transparent binding
    /// that is no name is in the environment as its value, so no value
    /// holds its variable.
    kept: bool,
    /// How many binders of the scope ending here, this one included, are
    /// transparent bindings, names among them: the levels whose value is
    /// no variable.
    defined: u32,
    /// A node above it, for finding the ancestor at a level in a number of
    /// steps logarithmic in the depth: the skew-binary jumps of Myers.
    jump: Option<ScopeId>,
}

/// What a node of the tree of scopes holds as values, for a node made in the
/// region of the store: a node of a definition left behind has none.
struct ScopeValues<'r> {
    /// Its type, at its own level.
    ty: Value<'r>,
    /// The value of a transparent binding, which the environment holds at
    /// its level.
    value: Option<Value<'r>>,
    /// The environment of the scope ending here as a solution's variables
    /// read it: each binder a solution may name is its own variable, and
    /// every other one its value. Made the first time it is asked, once the
    /// node no longer changes, and shared by the nodes below it.
    open: OnceCell<Env<'r>>,
}

/// What a solution taken back was: its term, and its value where the meta
/// was made in the region.
type Undone<'r> = Option<(TermId, Option<Value<'r>>)>;

/// A node of the tree of scopes, by its place in the store.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ScopeId(u32);

/// The scope a meta is made in: the node of its innermost binder, how many
/// binders it has, and the values its variables had there.
///
/// # Invariants
///
/// `depth` is one more than the level of `node`, and zero with no node.
/// `env` holds `depth` values: those the elaborator gave the binders of the
/// scope.
///
/// `defined` is true for a meta that stands for a term of the source: its
/// solution may name a transparent binding of its scope, which keeps the
/// binding the source wrote instead of its value written out again
/// (`lang.md` 3.4).
#[derive(Clone, Copy)]
pub struct MetaScope<'r> {
    pub node: Option<ScopeId>,
    pub depth: Lvl,
    pub env: Env<'r>,
    pub defined: bool,
}

impl<'r> Default for MetaScope<'r> {
    /// The empty scope, of no binder.
    fn default() -> MetaScope<'r> {
        MetaScope {
            node: None,
            depth: Lvl(0),
            env: Env::empty(),
            defined: false,
        }
    }
}

/// What is known about one meta, apart from its values: what outlasts the
/// region of its definition.
struct Entry {
    /// Whether it exists at runtime.
    mode: MetaMode,
    /// Where it was made, for the error that reports it unsolved.
    origin: Origin,
    /// The node of the innermost binder of its scope.
    node: Option<ScopeId>,
    /// How many binders its scope has.
    depth: Lvl,
    /// Whether it stands for a term of the source ([`MetaScope::defined`]).
    defined: bool,
    /// The levels of its scope a solution may name, read once when asked.
    kept: OnceCell<Rc<[Lvl]>>,
    /// Its solution as a term at the depth of its scope, once something
    /// found one: what a substitution evaluates.
    solution: Option<TermId>,
}

/// What a meta holds as values, for a meta made in the region of the store:
/// a meta of a definition left behind has none, and its solution is read
/// through its term.
struct Values<'r> {
    /// Its type, written in its scope.
    ty: Value<'r>,
    /// The values its variables had where it was made.
    env: Env<'r>,
    /// Its type as a closed type, when it was written where the meta was
    /// made ([`MetaStore::set_closed`]).
    closed: Option<Value<'r>>,
    /// The value of its solution, written in its scope.
    solution: Option<Value<'r>>,
}

/// Every meta of a run, in the order they were made.
///
/// # Invariants
///
/// `metas` is in the order the metas were made and `MetaId` indexes it. `undo`
/// holds, oldest first, only changes to metas below `watch`, so a rewind puts
/// back exactly what an older meta lost or was given since the mark.
/// `taken_back`, `changes`, `removals` and `misses` only go up, except that
/// `taken_back` goes back to its value at a mark on a rewind. A value read
/// earlier stays true while the counts it saw stay the same.
///
/// `scopes` only grows: a rewind drops the metas made since the mark and
/// leaves the nodes, which no meta left reads.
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
    /// The tree of scopes: one node per binder the elaborator brought into
    /// scope.
    scopes: Vec<ScopeNode>,
    /// The values of each scope node from `first_scope` on.
    scope_values: Vec<ScopeValues<'r>>,
    /// The first scope node made in the region.
    first_scope: u32,
    /// The solution each meta older than the newest mark had before it was
    /// solved or unsolved since, oldest change first. A meta made after a mark
    /// needs none: going back to the mark drops it whole.
    undo: Vec<(MetaId, Undone<'r>)>,
    /// How many metas there were at the newest mark. A change to a meta below
    /// it goes into `undo`; with no mark taken it is zero and nothing does.
    watch: u32,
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
    /// The readings open around the one in `reads`, the innermost last.
    /// What the inner one finds is found by each of them too.
    outer_reads: RefCell<Vec<Option<Vec<MetaId>>>>,
    /// The environments of fresh variables made so far, by their depth:
    /// each holds the variable of every level below it, and shares all but
    /// its last block with the one before it.
    fresh: RefCell<Vec<Env<'r>>>,
}

/// A point in the history of a [`MetaStore`], which the store can be taken
/// back to: how many metas it held, and how many changes to older metas it
/// had written down.
///
/// # Invariants
///
/// `count` and `undo` are the lengths of `metas` and `undo` of the store it was
/// taken from, so it is valid for that store only.
///
/// # Called by
///
/// `lus_elab::ctx::Ctx::checkpoint`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MetaMark {
    count: u32,
    undo: usize,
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
    /// Pushes one entry: constant time, amortised. The type and the scope are
    /// moved in, not cloned: the scope is a node and an environment, shared.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::fresh_meta`.
    pub fn fresh_in(
        &mut self,
        ty: Value<'r>,
        mode: MetaMode,
        origin: Origin,
        scope: MetaScope<'r>,
    ) -> MetaId {
        let id = MetaId::new(count(self.metas.len()));
        self.metas.push(Entry {
            mode,
            origin,
            node: scope.node,
            depth: scope.depth,
            defined: scope.defined,
            kept: OnceCell::new(),
            solution: None,
        });
        self.values.push(Values {
            ty,
            env: scope.env,
            closed: None,
            solution: None,
        });
        id
    }

    /// Keeps the type of a meta as a closed type, written where the meta
    /// was made: a hole is decided with it at the end of the definition,
    /// and the scope it was written in keeps the types of its binders
    /// written once for every hole made there.
    ///
    /// # Cost
    ///
    /// Constant.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::note_hole_site`.
    pub fn set_closed(&mut self, meta: MetaId, closed: Value<'r>) {
        if let Some(values) = self.values_mut(meta) {
            values.closed = Some(closed);
        }
    }

    /// A node of the tree of scopes: a binder at `level` over `parent`, with
    /// the value of a transparent binding, or `None` for a variable.
    ///
    /// # Cost
    ///
    /// Pushes one node: constant time, amortised.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::push`.
    pub fn push_scope(
        &mut self,
        parent: Option<ScopeId>,
        name: Name,
        ty: Value<'r>,
        mark: Mark,
        value: Option<Value<'r>>,
    ) -> ScopeId {
        // A transparent binding is in the environment as its value, so no
        // value holds its variable and no solution names it.
        let kept = value.is_none();
        let above = parent.and_then(|parent| self.scopes.get(parent.0 as usize));
        let level = above.map_or(Lvl(0), |node| Lvl(node.level.0.saturating_add(1)));
        let defined = above
            .map_or(0, |node| node.defined)
            .saturating_add(u32::from(!kept));
        // The jump of a node goes twice as far as its parent's when the
        // parent's jump and that jump's jump cover equal stretches.
        let jump = above.and_then(|node| {
            let first = node.jump.and_then(|id| self.scopes.get(id.0 as usize));
            let second = first
                .and_then(|one| one.jump)
                .and_then(|id| self.scopes.get(id.0 as usize));
            match (first, second) {
                (Some(one), Some(two))
                    if node.level.0 - one.level.0 == one.level.0 - two.level.0 =>
                {
                    one.jump
                }
                _ => parent,
            }
        });
        let id = ScopeId(count(self.scopes.len()));
        self.scopes.push(ScopeNode {
            parent,
            level,
            name,
            mark,
            kept,
            defined,
            jump,
        });
        self.scope_values.push(ScopeValues {
            ty,
            value,
            open: OnceCell::new(),
        });
        id
    }

    /// The node of a scope at `level`, where the scope ends at `node`, or
    /// `None` when the scope is shallower.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of `node`, through the jumps.
    fn ancestor_at(&self, node: Option<ScopeId>, level: Lvl) -> Option<ScopeId> {
        let mut at = node?;
        loop {
            let here = self.scopes.get(at.0 as usize)?;
            if here.level == level {
                return Some(at);
            }
            if here.level.0 < level.0 {
                return None;
            }
            let jumped = here.jump.filter(|jump| {
                self.scopes
                    .get(jump.0 as usize)
                    .is_some_and(|n| n.level.0 >= level.0)
            });
            at = jumped.or(here.parent)?;
        }
    }

    /// True when a meta made over the scope ending at `node` may name the
    /// variable at `level`, as [`MetaStore::keeps_level`] says of a meta.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of the scope ([`MetaStore::ancestor_at`]).
    pub fn scope_keeps(&self, node: Option<ScopeId>, level: Lvl, defined: bool) -> bool {
        self.ancestor_at(node, level)
            .and_then(|node| self.scopes.get(node.0 as usize))
            .is_some_and(|node| node.kept || defined)
    }

    /// True when a solution of `meta` may name the variable at `level`: a
    /// level of its scope that is no transparent binding, or a name, or any
    /// level of the scope of a meta that stands for a term of the source.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of its scope ([`MetaStore::ancestor_at`]).
    ///
    /// # Called by
    ///
    /// `lus_elab::unify::rename::Rename::target`.
    pub fn keeps_level(&self, meta: MetaId, level: Lvl) -> bool {
        let Some(entry) = self.metas.get(meta.index() as usize) else {
            return false;
        };
        level.0 < entry.depth.0
            && self
                .ancestor_at(entry.node, level)
                .and_then(|node| self.scopes.get(node.0 as usize))
                .is_some_and(|node| node.kept || entry.defined)
    }

    /// True when `env` gives the levels of the scope of `meta` the values
    /// they had where it was made: `env` is a scope its scope is part of,
    /// then variables each at its own level (`lang.md` 2.3). False where it
    /// is not known, which is no answer: the caller reads each level then.
    ///
    /// # Cost
    ///
    /// Logarithmic in the depth of the scope of `env` ([`MetaStore::ancestor_at`]).
    ///
    /// # Called by
    ///
    /// [`crate::eval::eval_at`].
    pub fn reads_own_scope(&self, meta: MetaId, env: &Env<'r>) -> bool {
        let Some(entry) = self.metas.get(meta.index() as usize) else {
            return false;
        };
        // A meta that stands for a term of the source is given the value of
        // each binding it may name, as the environment has it, wherever it
        // is read: its solution names the binding.
        if entry.defined {
            return false;
        }
        let Some(Lineage { top, vars }) = env.lineage() else {
            return false;
        };
        let (mine, depth) = (entry.node, entry.depth);
        let known = top
            .and_then(|top| self.scopes.get(top.0 as usize))
            .map_or(0, |node| node.level.0.saturating_add(1));
        if depth.0 <= known {
            // The scope of the meta is a part of the scope of `env`.
            return match (mine, depth.0.checked_sub(1)) {
                (Some(mine), Some(last)) => self.ancestor_at(top, Lvl(last)) == Some(mine),
                _ => true,
            };
        }
        // Past the scope of `env` its values are variables, each the value
        // any bound binder of that level has: the scope of the meta has no
        // transparent binding there, whose value is no variable.
        let defined = |node: Option<ScopeId>| {
            node.and_then(|node| self.scopes.get(node.0 as usize))
                .map_or(0, |node| node.defined)
        };
        depth.0 <= known.saturating_add(vars)
            && match known.checked_sub(1) {
                Some(last) => {
                    self.ancestor_at(mine, Lvl(last)) == top && defined(mine) == defined(top)
                }
                None => defined(mine) == 0,
            }
    }

    /// Changes the mark of a node, or makes its variable one a solution may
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
    /// same as a term at the depth of its scope. A meta is solved once only,
    /// and a second solution is refused and never a panic.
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

    /// The point the store stands at now, for [`MetaStore::rewind`]. From here
    /// on a solution given to or taken from an older meta is written down, so
    /// that the rewind can put back what it was.
    ///
    /// # Cost
    ///
    /// Constant time. It copies three counters and raises `watch`.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::checkpoint`.
    pub fn mark(&mut self) -> MetaMark {
        let count = self.count();
        self.watch = self.watch.max(count);
        MetaMark {
            count,
            undo: self.undo.len(),
            taken_back: self.taken_back,
        }
    }

    /// Takes back every meta made since `mark` and every solution an older
    /// meta was given or lost since, the newest first. A mark newer than the
    /// store, which only a mark of another store can be, changes nothing.
    ///
    /// # Cost
    ///
    /// Pops one entry of `undo` per change since `mark`, then drops the metas made
    /// since by truncating, so it is linear in the changes and in the metas undone,
    /// and walks no older meta. It counts as a change and as a removal on every
    /// call, even when nothing is undone, so every reading taken before it stops
    /// being true.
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
        self.metas.truncate(mark.count as usize);
        self.values
            .truncate((mark.count as usize).saturating_sub(self.first as usize));
        self.taken_back = mark.taken_back;
    }

    /// The solution of a meta, or `None` when it has none or there is no such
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
    /// as a look at the solution, nor as a miss of a reading: a reading kept
    /// with the metas it found unsolved asks it to tell whether it still
    /// holds (`lus_elab::tokens::scope`).
    pub fn has_solution(&self, meta: MetaId) -> bool {
        self.metas
            .get(meta.index() as usize)
            .is_some_and(|entry| entry.solution.is_some())
    }

    /// Opens a reading: from here on each meta asked for and found with no
    /// solution is written down, until [`MetaStore::end_reading`]. A reading
    /// opened inside another hands what it found to the outer one when it
    /// ends, since the outer one read it too.
    ///
    /// # Cost
    ///
    /// Constant: it sets the open reading aside.
    ///
    /// # Called by
    ///
    /// `lus_elab::unify::Read::begin`, `lus_elab::unify::Unifier::holes_in_goal`,
    /// `lus_elab::tokens::scope::under`.
    pub fn begin_reading(&self) {
        let outer = self.reads.replace(Some(Vec::new()));
        self.outer_reads.borrow_mut().push(outer);
    }

    /// True while a reading is open.
    pub fn reading(&self) -> bool {
        self.reads.borrow().is_some()
    }

    /// Closes the reading and gives the metas it found with no solution,
    /// each once, oldest first. The reading it was opened inside is open
    /// again, with these metas added.
    ///
    /// # Cost
    ///
    /// Sorts the metas found with no solution and drops the repeats: linear in
    /// the lookups that missed, times their logarithm, and one copy of them
    /// into the outer reading when there is one.
    ///
    /// # Called by
    ///
    /// `lus_elab::unify::Read::end`.
    pub fn end_reading(&self) -> Vec<MetaId> {
        let outer = self.outer_reads.borrow_mut().pop().flatten();
        let mut found = self.reads.replace(outer).unwrap_or_default();
        if let Some(around) = self.reads.borrow_mut().as_mut() {
            around.extend_from_slice(&found);
        }
        found.sort();
        found.dedup();
        found
    }

    /// The type of a meta, written in its scope.
    pub fn ty(&self, meta: MetaId) -> Option<&Value<'r>> {
        Some(&self.values(meta)?.ty)
    }

    /// The solution of a meta as a term at the depth of its scope, or `None`
    /// when it has none. It does not count as a look at the solution.
    pub fn solution_term(&self, meta: MetaId) -> Option<TermId> {
        self.metas.get(meta.index() as usize)?.solution
    }

    /// How many binders the scope of a meta has. A meta nobody made has
    /// none.
    pub fn depth(&self, meta: MetaId) -> Lvl {
        self.metas
            .get(meta.index() as usize)
            .map_or(Lvl(0), |entry| entry.depth)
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

    /// The scope a meta was made in.
    ///
    /// # Cost
    ///
    /// Constant: the scope is put together from the entry and, for a meta
    /// made in the region, its environment, one pointer.
    pub fn scope(&self, meta: MetaId) -> Option<MetaScope<'r>> {
        let entry = self.metas.get(meta.index() as usize)?;
        Some(MetaScope {
            node: entry.node,
            depth: entry.depth,
            env: self.values(meta).map_or(Env::empty(), |values| values.env),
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
    fn scope_values(&self, id: ScopeId) -> Option<&ScopeValues<'r>> {
        let at = id.0.checked_sub(self.first_scope)?;
        self.scope_values.get(at as usize)
    }

    /// The levels of the scope of a meta that a solution may name, the
    /// outermost first: every binder of its scope but a transparent binding
    /// that is no name, which a meta that stands for a term of the source
    /// may name too.
    ///
    /// # Cost
    ///
    /// The first time, one walk of the scope from its innermost binder:
    /// linear in the binders. Then a pointer copy.
    ///
    /// # Called by
    ///
    /// [`crate::eval::eval_at`] where a meta reads another scope,
    /// [`crate::quote::quote`], [`closed_type`],
    /// `lus_elab::unify::rename::Rename::other_meta`.
    pub fn kept(&self, meta: MetaId) -> Rc<[Lvl]> {
        let Some(entry) = self.metas.get(meta.index() as usize) else {
            return Rc::from(Vec::new());
        };
        Rc::clone(entry.kept.get_or_init(|| {
            let mut levels: Vec<Lvl> = self
                .binders(entry.node)
                .filter(|node| node.kept || entry.defined)
                .map(|node| node.level)
                .collect();
            levels.reverse();
            Rc::from(levels)
        }))
    }

    /// The environment the solution of a meta is read in where every level a
    /// solution may name is its own variable: the variable of each such
    /// level, and the value of every other binding the scope gave it. It is
    /// what [`crate::eval::eval_at`] gives the solution in an environment of
    /// fresh variables, without one value per level for each reading. `None`
    /// for a meta nobody made, or one whose scope was let go of.
    ///
    /// # Cost
    ///
    /// Constant once each node of the scope was asked. A node is asked once:
    /// its environment is the one of its parent with one more value, so the
    /// first reading costs the nodes of the scope not asked before.
    ///
    /// # Called by
    ///
    /// `crate::zonk::solution_of`.
    pub fn open_env(&self, region: &'r Region, meta: MetaId) -> Option<Env<'r>> {
        let entry = self.metas.get(meta.index() as usize)?;
        if self.is_released(meta) {
            return None;
        }
        // A meta that stands for a term of the source may name every binder.
        if entry.defined {
            return Some(self.fresh_env(region, entry.depth));
        }
        let mut asked = Vec::new();
        let mut at = entry.node;
        let mut env = Env::empty();
        while let Some(id) = at {
            let node = self.scopes.get(id.0 as usize)?;
            let held = self.scope_values(id);
            if let Some(open) = held.and_then(|held| held.open.get()) {
                env = *open;
                break;
            }
            asked.push((node, held));
            at = node.parent;
        }
        for (node, held) in asked.into_iter().rev() {
            let value = match (held.and_then(|held| held.value), node.kept) {
                (_, true) => Value::var(node.level),
                (Some(value), false) => value,
                (None, false) => return None,
            };
            env = env.push(region, value);
            if let Some(held) = held {
                let _ = held.open.set(env);
            }
        }
        Some(env)
    }

    /// An environment of `depth` fresh variables, each at its own level.
    ///
    /// # Cost
    ///
    /// Constant for a depth made before; otherwise one push for each level
    /// past the deepest made so far.
    ///
    /// # Called by
    ///
    /// [`MetaStore::open_env`], `crate::zonk::solution_of`.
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

    /// The names of the binders of the scope of a meta, the outermost first:
    /// what its type is printed under.
    ///
    /// # Cost
    ///
    /// One walk of the scope: linear in its binders.
    pub fn scope_names(&self, meta: MetaId) -> Vec<Name> {
        let node = self
            .metas
            .get(meta.index() as usize)
            .and_then(|entry| entry.node);
        let mut names: Vec<Name> = self.binders(node).map(|binder| binder.name).collect();
        names.reverse();
        names
    }

    /// The binders of a scope, the innermost first.
    /// The binders from `node` up, each with its id.
    fn binder_ids(&self, node: Option<ScopeId>) -> impl Iterator<Item = (ScopeId, &ScopeNode)> {
        std::iter::successors(
            node.and_then(|id| Some((id, self.scopes.get(id.0 as usize)?))),
            |(_, node)| {
                let parent = node.parent?;
                Some((parent, self.scopes.get(parent.0 as usize)?))
            },
        )
    }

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
    /// for reading their scopes: the environments, the closed types, the
    /// types of the binders. The definitions they were made in are written
    /// and zonked, and read none of it again; a solution stays, for a term
    /// of another definition that still names one of its metas. A reading
    /// of such a meta that would need its scope is `BadId`.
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
            values.env = Env::empty();
            values.closed = None;
        }
        let blank = Value::Integer(crate::integer::IntegerType::U64, 0);
        let skip = scopes.saturating_sub(self.first_scope) as usize;
        for held in self.scope_values.iter_mut().skip(skip) {
            held.ty = blank;
            held.value = None;
            held.open = OnceCell::new();
        }
        self.released = (count(self.metas.len()), count(self.scopes.len()));
    }

    /// The store over another region: every meta keeps its id, its mode, its
    /// origin, its scope by depth and node, and its solution as a term. What
    /// it held as values, its type, the value of its solution and what it read
    /// of its scope, is left behind with the region, as [`MetaStore::release`]
    /// lets go of the scope. A meta of a definition left behind reads its
    /// solution through the term ([`crate::eval::solved`]).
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
            undo: Vec::new(),
            watch: 0,
            taken_back: self.taken_back,
            changes: self.changes,
            removals: self.removals,
            misses: self.misses,
            reads: RefCell::new(None),
            outer_reads: RefCell::new(Vec::new()),
            fresh: RefCell::new(Vec::new()),
        }
    }
}

/// The type of a meta as a closed type: the `Pi` over the binders of its
/// scope a solution may name, to its type. It is what a reader of the goal
/// of a hole reads, and what a closed solution is a function of.
///
/// # Cost
///
/// Constant for a meta whose closed type was kept where it was made.
/// Otherwise one walk of the scope, and one quote of the type of each
/// binder a solution may name and of the type of the meta, onto the binders
/// of the `Pi`: linear in the scope and in the size of those types.
///
/// # Called by
///
/// `lus_elab::holes::Decide::solve`, `lus_decide::closed::atom_type`.
pub fn closed_type<'r>(cx: &mut Cx<'r>, meta: MetaId) -> Result<Value<'r>, CoreError> {
    if let Some(closed) = cx.metas().values(meta).and_then(|values| values.closed) {
        return Ok(closed);
    }
    if cx.metas().is_released(meta) {
        return Err(CoreError::BadId);
    }
    let ty = cx.metas().ty(meta).cloned().ok_or(CoreError::BadId)?;
    let depth = cx.metas().depth(meta);
    let scope = cx.metas().scope(meta).ok_or(CoreError::BadId)?;
    let (node, defined) = (scope.node, scope.defined);
    let binders: Vec<(Lvl, Name, Value, Mark)> = cx
        .metas()
        .binder_ids(node)
        .filter(|(_, binder)| binder.kept || defined)
        .map(|(id, binder)| {
            let ty = cx.metas().scope_values(id).map_or(
                Value::Integer(crate::integer::IntegerType::U64, 0),
                |held| held.ty,
            );
            (binder.level, binder.name, ty, binder.mark)
        })
        .collect();
    closed_over(cx, depth, binders.into_iter().rev().collect(), &ty)
}

/// The `Pi` over `binders`, the outermost first, each with its level, name,
/// type at its level and mark, to `ty`, which stands under `depth` binders.
/// A level that is no binder of the list has no variable in the `Pi`.
///
/// # Cost
///
/// One quote of each type and of `ty` onto the binders of the `Pi`, under
/// no local definition, and one evaluation of the `Pi`.
///
/// # Called by
///
/// [`closed_type`], `lus_elab::ctx::Ctx::closed_over`.
pub fn closed_over<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    binders: Vec<(Lvl, Name, Value<'r>, Mark)>,
    ty: &Value<'r>,
) -> Result<Value<'r>, CoreError> {
    let mut places: Vec<Option<Lvl>> = vec![None; depth.0 as usize];
    for (place, (level, ..)) in binders.iter().enumerate() {
        if let Some(slot) = places.get_mut(level.0 as usize) {
            *slot = Some(Lvl(count(place)));
        }
    }
    let onto = |level: Lvl| places.get(level.0 as usize).copied().flatten();
    // The new variables are numbered from zero, and so are the locals a
    // branch defined: under its definitions a new variable would read as
    // the local of that number (`lang.md` 2.6).
    let defs = cx.swap_defs_only(crate::eval::SavedDefs::default());
    let written = (|| {
        let mut telescope = Vec::with_capacity(binders.len());
        for (place, (level, name, ty, mark)) in binders.iter().enumerate() {
            let ty = crate::quote::quote_onto(
                cx,
                *level,
                ty,
                crate::quote::QuoteMode::Folded,
                Lvl(count(place)),
                &onto,
            )?;
            telescope.push(Binder::new(*name, ty, Written::from_mark(*mark), false));
        }
        let to = Lvl(count(binders.len()));
        let result =
            crate::quote::quote_onto(cx, depth, ty, crate::quote::QuoteMode::Folded, to, &onto)?;
        if telescope.is_empty() {
            return Ok(result);
        }
        let telescope = cx.store_mut().add_telescope(&telescope);
        let pi = Term::Pi(telescope, result, PiClass::Computed);
        Ok(cx.store_mut().add(pi, Origin::CHECKER))
    })();
    cx.swap_defs_only(defs);
    crate::eval::eval(cx, &Env::empty(), written?)
}

/// The value a meta takes from a closed solution, a function of the
/// binders of its scope a solution may name: that function applied to the
/// values those binders had where the meta was made.
///
/// # Cost
///
/// One look in the environment of the scope for each level a solution may
/// name, and one application.
///
/// # Called by
///
/// `lus_elab::holes::Decide::solve`.
pub fn opened<'r>(cx: &Cx<'r>, meta: MetaId, closed: Value<'r>) -> Result<Value<'r>, CoreError> {
    let kept = cx.metas().kept(meta);
    if kept.is_empty() {
        return Ok(closed);
    }
    let env = &cx.metas().scope(meta).ok_or(CoreError::BadId)?.env;
    let args: Vec<Value> = kept
        .iter()
        .map(|level| env.at_level(*level).cloned().ok_or(CoreError::BadId))
        .collect::<Result<_, _>>()?;
    crate::eval::apply(cx, closed, cx.region().run(args))
}

/// A meta written with the variables of its scope, where it stands under
/// `depth` binders: `MetaIn` with a variable for each level a solution may
/// name. It is what a term that moves the levels of that scope writes the
/// meta as.
///
/// # Cost
///
/// One term for each level a solution may name, and one list.
///
/// # Called by
///
/// [`crate::weaken::rename`], `lus_elab::matching::Inline::term`.
pub fn scope_written<'r>(cx: &mut Cx<'r>, meta: MetaId, depth: Lvl) -> Result<TermId, CoreError> {
    let kept = cx.metas().kept(meta);
    let mut vars = Vec::with_capacity(kept.len());
    for level in kept.iter() {
        let ix = level.to_index(depth).ok_or(CoreError::BadId)?;
        vars.push(cx.store_mut().add(Term::Var(ix), Origin::CHECKER));
    }
    let range = cx.store_mut().add_terms(&vars);
    Ok(cx
        .store_mut()
        .add(Term::MetaIn(meta, range), Origin::CHECKER))
}

/// Solves a meta with a value written in its scope: the value, and the term
/// it quotes to there.
///
/// # Cost
///
/// One quote of the value at the depth of the scope.
///
/// # Called by
///
/// `lus_elab::holes::Decide::solve`, `lus_elab::ctx::Ctx`.
pub fn solve_with_value<'r>(
    cx: &mut Cx<'r>,
    meta: MetaId,
    value: Value<'r>,
) -> Result<(), CoreError> {
    let depth = cx.metas().depth(meta);
    let term = crate::quote::quote(cx, depth, &value, crate::quote::QuoteMode::Folded)?;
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

    #[test]
    fn a_reading_inside_another_gives_what_it_found_to_both() {
        let mut store = MetaStore::new();
        let first = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        let inner = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        let last = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        store.begin_reading();
        assert!(store.lookup(first).is_none());
        store.begin_reading();
        assert!(store.lookup(inner).is_none());
        assert_eq!(store.end_reading(), vec![inner]);
        // The outer reading is open again, and holds what the inner found.
        assert!(store.reading());
        assert!(store.lookup(last).is_none());
        assert_eq!(store.end_reading(), vec![first, inner, last]);
        assert!(!store.reading());
    }

    #[test]
    fn a_look_at_a_solution_outside_the_reading_is_no_miss() {
        let mut store = MetaStore::new();
        let open = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        let misses = store.misses();
        store.begin_reading();
        assert!(!store.has_solution(open));
        assert_eq!(store.end_reading(), Vec::new());
        assert_eq!(store.misses(), misses);
        assert_eq!(
            store.solve(open, Value::var(Lvl(0)), TermId::new(0)),
            Ok(())
        );
        assert!(store.has_solution(open));
    }
}
