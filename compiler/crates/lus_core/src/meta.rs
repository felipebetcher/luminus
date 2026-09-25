//! The metavariables. A meta stands for a closed function of the
//! variables that were in scope where it was made, and the elaborator applies
//! it to them. Unification is in `lus_elab`; the store is here because `force`
//! needs to see through a solved meta.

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
#[derive(Default)]
pub struct MetaStore {
    metas: Vec<Entry>,
}

impl MetaStore {
    /// A store that holds nothing.
    pub fn new() -> MetaStore {
        MetaStore::default()
    }

    /// A new meta with no solution.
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
    pub fn solve(&mut self, meta: MetaId, solution: Value) -> Result<(), CoreError> {
        let entry = self
            .metas
            .get_mut(meta.index() as usize)
            .ok_or(CoreError::BadId)?;
        if entry.solution.is_some() {
            return Err(CoreError::AlreadySolved);
        }
        entry.solution = Some(solution);
        Ok(())
    }

    /// Takes the solution of a meta back, so that it can be solved again. It
    /// exists for a search that tries solutions in turn and has to undo the
    /// one that did not fit; a meta with no solution stays as it is.
    pub fn unsolve(&mut self, meta: MetaId) -> Result<(), CoreError> {
        let entry = self
            .metas
            .get_mut(meta.index() as usize)
            .ok_or(CoreError::BadId)?;
        entry.solution = None;
        Ok(())
    }

    /// The solution of a meta, or `None` when it has none or there is no such
    /// meta.
    pub fn lookup(&self, meta: MetaId) -> Option<&Value> {
        self.metas.get(meta.index() as usize)?.solution.as_ref()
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
    pub fn is_solved(&self, meta: MetaId) -> bool {
        self.lookup(meta).is_some()
    }

    /// How many metas the store holds.
    pub fn count(&self) -> u32 {
        count(self.metas.len())
    }
}

/// A length as a `u32`. A run never makes more metas than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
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
    fn a_fresh_meta_has_a_type_a_mode_and_no_solution() {
        let mut store = MetaStore::new();
        let meta = store.fresh(a_type(), MetaMode::Runtime, Origin(7));
        assert_eq!(store.mode(meta), Some(MetaMode::Runtime));
        assert_eq!(store.origin(meta), Some(Origin(7)));
        assert!(matches!(store.ty(meta), Some(Value::Sort(..))));
        assert!(store.lookup(meta).is_none());
        assert!(!store.is_solved(meta));
        assert_eq!(store.count(), 1);
    }

    #[test]
    fn a_solved_meta_gives_its_solution_back() {
        let mut store = MetaStore::new();
        let meta = store.fresh(a_type(), MetaMode::Erased, Origin::CHECKER);
        assert_eq!(store.solve(meta, Value::var(Lvl(3))), Ok(()));
        assert_eq!(level_of(store.lookup(meta)), Some(Lvl(3)));
        assert!(store.is_solved(meta));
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
    fn a_meta_the_store_does_not_hold_gives_nothing() {
        let mut store = MetaStore::new();
        let unknown = MetaId::new(2);
        assert!(store.lookup(unknown).is_none());
        assert!(store.ty(unknown).is_none());
        assert!(store.mode(unknown).is_none());
        assert!(store.origin(unknown).is_none());
        assert!(!store.is_solved(unknown));
        assert_eq!(store.solve(unknown, a_type()), Err(CoreError::BadId));
    }

    #[test]
    fn two_metas_are_two_entries() {
        let mut store = MetaStore::new();
        let first = store.fresh(a_type(), MetaMode::Erased, Origin(1));
        let second = store.fresh(a_type(), MetaMode::Runtime, Origin(2));
        assert_ne!(first, second);
        assert_eq!(store.solve(first, Value::var(Lvl(0))), Ok(()));
        assert!(store.is_solved(first));
        assert!(!store.is_solved(second));
        assert_eq!(store.count(), 2);
    }
}
