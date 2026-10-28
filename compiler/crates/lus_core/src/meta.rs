//! The metavariables. A meta stands for a closed function of the
//! variables that were in scope where it was made, and the elaborator applies
//! it to them. Unification is in `lus_elab`; the store is here because `force`
//! needs to see through a solved meta.

use std::cell::{Cell, RefCell};

use crate::count;
use crate::error::CoreError;
use crate::ids::{MetaId, Origin};
use crate::value::Value;

/// Whether the value a meta stands for exists at runtime (`lang.md` 1.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MetaMode {
    /// It exists only for the checker, so its solution may use erased things.
    Erased,
    /// It exists at runtime, so its solution may not use an erased variable.
    Runtime,
}

/// What is known about one meta.
struct Entry {
    /// Its type: a closed `Pi` over the context it was made in.
    ty: Value,
    /// Whether it exists at runtime.
    mode: MetaMode,
    /// Where it was made, for the error that reports it unsolved.
    origin: Origin,
    /// Its solution, once something found one.
    solution: Option<Value>,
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
/// # Called by
///
/// [`crate::eval::Cx`] (the one store of a run), `lus_elab::ctx::Ctx::meta_over`.
#[derive(Default)]
pub struct MetaStore {
    metas: Vec<Entry>,
    /// The solution each meta older than the newest mark had before it was
    /// solved or unsolved since, oldest change first. A meta made after a mark
    /// needs none: going back to the mark drops it whole.
    undo: Vec<(MetaId, Option<Value>)>,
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

impl MetaStore {
    /// A store that holds nothing.
    pub fn new() -> MetaStore {
        MetaStore::default()
    }

    /// A new meta with no solution.
    ///
    /// # Cost
    ///
    /// Pushes one entry: constant time, amortised. The type is moved in, not cloned.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::meta_over`.
    pub fn fresh(&mut self, ty: Value, mode: MetaMode, origin: Origin) -> MetaId {
        let id = MetaId::new(count(self.metas.len()));
        self.metas.push(Entry {
            ty,
            mode,
            origin,
            solution: None,
        });
        id
    }

    /// Gives a meta its solution. A meta is solved once only, and a second
    /// solution is refused and never a panic.
    ///
    /// # Cost
    ///
    /// One lookup and one store of the solution, constant time. When the meta is
    /// older than the last mark, one entry is also pushed on `undo`.
    ///
    /// # Called by
    ///
    /// `lus_elab::unify::Solver::solve`, `lus_elab::holes::Decide::solve`.
    pub fn solve(&mut self, meta: MetaId, solution: Value) -> Result<(), CoreError> {
        let entry = self
            .metas
            .get_mut(meta.index() as usize)
            .ok_or(CoreError::BadId)?;
        if entry.solution.is_some() {
            return Err(CoreError::AlreadySolved);
        }
        entry.solution = Some(solution);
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
        let was = entry.solution.take();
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
                entry.solution = was;
            }
        }
        self.metas.truncate(mark.count as usize);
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
    pub fn lookup(&self, meta: MetaId) -> Option<&Value> {
        let Some(entry) = self.metas.get(meta.index() as usize) else {
            self.misses.set(self.misses.get().saturating_add(1));
            return None;
        };
        let solution = entry.solution.as_ref();
        if solution.is_none() {
            self.misses.set(self.misses.get().saturating_add(1));
        }
        if solution.is_none()
            && let Some(reads) = self.reads.borrow_mut().as_mut()
        {
            reads.push(meta);
        }
        solution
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

    /// The type of a meta.
    pub fn ty(&self, meta: MetaId) -> Option<&Value> {
        Some(&self.metas.get(meta.index() as usize)?.ty)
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
        self.lookup(meta).is_some()
    }

    /// How many metas the store holds.
    pub fn count(&self) -> u32 {
        count(self.metas.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{LevelId, Lvl};

    fn a_type() -> Value {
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
        assert_eq!(store.solve(meta, Value::var(Lvl(3))), Ok(()));
        assert_eq!(
            store.solve(meta, Value::var(Lvl(4))),
            Err(CoreError::AlreadySolved)
        );
        // The first solution stays.
        assert_eq!(level_of(store.lookup(meta)), Some(Lvl(3)));
    }

    #[test]
    fn an_unsolved_meta_takes_a_new_solution() {
        let mut store = MetaStore::new();
        let meta = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        assert_eq!(store.solve(meta, Value::var(Lvl(3))), Ok(()));
        assert_eq!(store.unsolve(meta), Ok(()));
        assert!(!store.is_solved(meta));
        assert_eq!(store.solve(meta, Value::var(Lvl(4))), Ok(()));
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
        assert_eq!(store.solve(dropped, Value::var(Lvl(0))), Ok(()));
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
        assert_eq!(store.solve(solved, Value::var(Lvl(3))), Ok(()));
        let mark = store.mark();
        assert_eq!(store.solve(open, Value::var(Lvl(1))), Ok(()));
        assert_eq!(store.unsolve(solved), Ok(()));
        assert_eq!(store.solve(solved, Value::var(Lvl(4))), Ok(()));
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
        assert_eq!(store.solve(first, Value::var(Lvl(1))), Ok(()));
        assert_eq!(store.solve(second, Value::var(Lvl(2))), Ok(()));
        store.rewind(inner);
        assert!(!store.is_solved(first));
        assert!(!store.is_solved(second));
        assert_eq!(store.count(), 2);
        assert_eq!(store.solve(first, Value::var(Lvl(5))), Ok(()));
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
        assert_eq!(store.solve(solved, Value::var(Lvl(0))), Ok(()));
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
