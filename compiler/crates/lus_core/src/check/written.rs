//! The levels of the types the checker writes (`lang.md` 1.4).
//!
//! The constraints of a whole program form one graph, and a type the checker
//! writes is a type of the program as much as one the source wrote: the type
//! of a binding the source left to inference, and the type of the cell of a
//! local with an address (2.10). The elaborator collects the constraints of
//! what it checks; these types it builds, so their constraints are read here,
//! off the terms, the way the kernel reads them when it types each binding.

use std::collections::BTreeMap;

use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::Cx;
use crate::ids::{GlobalId, IdSet, LevelId, Origin, TermId};
use crate::level::LevelGraph;
use crate::term::{Binder, Form, Term};

/// Records the constraints of the type of every binding and of every cell
/// in the bodies of `group`: an argument for a binder declared at a `Type`
/// is a type at that level or below, and a tuple or a function type is at a
/// level at least that of each of its parts (`lang.md` 1.4).
///
/// # Cost
///
/// One walk of each body, each node read once, and for each type read one
/// walk of that type through its applications and its tuple and function
/// types, with a lookup of the telescope of each head. A variable that is a
/// type is not read: its level is the one its binder states.
///
/// # Called by
///
/// `lus_elab::top::written_levels`, at the end of each statement, and
/// `lus_elab::top::universe_cycle`, for a body no statement set.
pub fn check_group<'r>(
    cx: &Cx<'r>,
    levels: &mut LevelGraph,
    group: &[GlobalId],
) -> Result<(), CoreError> {
    for &id in group {
        let Some(body) = cx.signature().global(id).and_then(|decl| decl.body()) else {
            continue;
        };
        let mut walk = Walk {
            cx,
            levels,
            seen: IdSet::default(),
        };
        walk.body(body)?;
    }
    Ok(())
}

struct Walk<'a, 'r> {
    cx: &'a Cx<'r>,
    levels: &'a mut LevelGraph,
    seen: IdSet<TermId>,
}

impl<'r> Walk<'_, 'r> {
    /// Every binding and every cell of a body, each node once. A binding the
    /// checker wrote has no place of its own, and stands at its definition.
    fn body(&mut self, root: TermId) -> Result<(), CoreError> {
        let whole = self.cx.store().origin(root).unwrap_or(Origin::CHECKER);
        let mut todo = vec![root];
        while let Some(at) = todo.pop() {
            if !self.seen.insert(at) {
                continue;
            }
            let store = self.cx.store();
            let node = store.term(at).ok_or(CoreError::BadId)?;
            let origin = match store.origin(at) {
                Some(origin) if !origin.is_checker() => origin,
                _ => whole,
            };
            match node {
                Term::Let(id) => {
                    let ty = store.let_data(id).ok_or(CoreError::BadId)?.ty;
                    self.level(ty, origin, 0)?;
                }
                Term::Form(id) => {
                    if let Some(Form::Cell(ty)) = store.form(id) {
                        self.level(ty, origin, 0)?;
                    }
                }
                _ => {}
            }
            let parts = crate::children::children(store, self.cx.signature(), node)?;
            todo.extend(parts.into_iter().map(|child| child.term));
        }
        Ok(())
    }

    /// The level of the type `ty`, with the constraints its parts owe
    /// recorded, or `None` where it is read from no declaration: a
    /// variable, or what no head declares.
    fn level(
        &mut self,
        ty: TermId,
        origin: Origin,
        rec: u32,
    ) -> Result<Option<LevelId>, CoreError> {
        if rec >= MAX_DEPTH {
            return Ok(None);
        }
        let next = rec.saturating_add(1);
        let store = self.cx.store();
        let node = store.term(ty).ok_or(CoreError::BadId)?;
        Ok(match node {
            // A `Type` that mentions `Type` lives one level up.
            Term::Sort(level, _) => {
                let above = self.levels.fresh();
                self.levels.add_lt(level, above, origin)?;
                Some(above)
            }
            Term::TypeCon(id) => {
                let renamed = self.mention(ty, origin)?;
                Some(renamed_level(&renamed, self.former_level(id)?))
            }
            Term::Global(id, ..) => {
                let renamed = self.mention(ty, origin)?;
                self.result_level(id, 0)?
                    .map(|level| renamed_level(&renamed, level))
            }
            Term::App(head, args) => {
                let args = store.terms(args).to_vec();
                let renamed = self.mention(head, origin)?;
                self.arguments(head, &args, &renamed, origin, next)?;
                match store.term(head) {
                    Some(Term::TypeCon(id)) => {
                        Some(renamed_level(&renamed, self.former_level(id)?))
                    }
                    Some(Term::Global(id, ..)) => self
                        .result_level(id, args.len())?
                        .map(|level| renamed_level(&renamed, level)),
                    _ => None,
                }
            }
            Term::TupleTy(telescope, _) => {
                let binders = store.telescope(telescope).ok_or(CoreError::BadId)?.to_vec();
                Some(self.above(&binders, None, origin, next)?)
            }
            Term::Pi(telescope, result, _) => {
                let binders = store.telescope(telescope).ok_or(CoreError::BadId)?.to_vec();
                Some(self.above(&binders, Some(result), origin, next)?)
            }
            _ => None,
        })
    }

    /// The level of a function type or a tuple type: the greatest of the
    /// levels of each binder's type and of `result` (`lang.md` 1.4). Where a
    /// part has no level known here, a level at least those that are.
    fn above(
        &mut self,
        binders: &[Binder],
        result: Option<TermId>,
        origin: Origin,
        rec: u32,
    ) -> Result<LevelId, CoreError> {
        let parts = binders.iter().map(|binder| binder.ty).chain(result);
        let mut levels = Vec::new();
        let mut all = true;
        for part in parts.collect::<Vec<TermId>>() {
            match self.level(part, origin, rec)? {
                Some(level) => levels.push(level),
                None => all = false,
            }
        }
        if all {
            return self.levels.max(&levels, origin);
        }
        let upper = self.levels.fresh();
        for level in levels {
            self.levels.add_le(level, upper, origin)?;
        }
        Ok(upper)
    }

    /// The constraints of the arguments of `head`: one for a binder declared
    /// at a `Type` is a type at that level or below, and each argument that
    /// is a type owes what its own parts owe.
    fn arguments(
        &mut self,
        head: TermId,
        args: &[TermId],
        renamed: &BTreeMap<LevelId, LevelId>,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let store = self.cx.store();
        let signature = self.cx.signature();
        let binders: Vec<Binder> = match store.term(head) {
            Some(Term::TypeCon(id)) => {
                let decl = signature.type_con(id).ok_or(CoreError::BadId)?;
                let params = store.telescope(decl.params).ok_or(CoreError::BadId)?;
                let indices = store.telescope(decl.indices).ok_or(CoreError::BadId)?;
                params.iter().chain(indices.iter()).copied().collect()
            }
            Some(Term::Global(id, ..)) => {
                let decl = signature.global(id).ok_or(CoreError::BadId)?;
                match store.term(decl.ty) {
                    Some(Term::Pi(telescope, _, _)) => {
                        store.telescope(telescope).ok_or(CoreError::BadId)?.to_vec()
                    }
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        };
        for (binder, &arg) in binders.iter().zip(args) {
            let declared = match store.term(binder.ty) {
                Some(Term::Sort(level, _)) => Some(renamed_level(renamed, level)),
                _ => None,
            };
            let found = self.level(arg, origin, rec)?;
            if let (Some(declared), Some(found)) = (declared, found) {
                self.levels.add_le(found, declared, origin)?;
            }
        }
        Ok(())
    }

    /// The levels the mention `head` stands at, as a renaming of the levels
    /// of its declaration: new ones under its scheme, where it is a former
    /// or a global whose every mention stands at levels of its own
    /// (`lang.md` 1.4), and its declared ones otherwise.
    fn mention(
        &mut self,
        head: TermId,
        origin: Origin,
    ) -> Result<BTreeMap<LevelId, LevelId>, CoreError> {
        let signature = self.cx.signature();
        let scheme = match self.cx.store().term(head) {
            Some(Term::TypeCon(id)) => signature.former_scheme(id),
            Some(Term::Global(id, ..)) => signature.mention_scheme(id),
            _ => None,
        };
        match scheme {
            Some(scheme) => crate::instance::mention(self.levels, scheme, origin),
            None => Ok(BTreeMap::new()),
        }
    }

    /// The level a `type` is declared at.
    fn former_level(&self, id: crate::ids::TypeConId) -> Result<LevelId, CoreError> {
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        Ok(decl.level)
    }

    /// The level of a call of the global `id` with `count` arguments that is
    /// a type: the `Type` its declared type ends in after those binders.
    fn result_level(&self, id: GlobalId, count: usize) -> Result<Option<LevelId>, CoreError> {
        let store = self.cx.store();
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let result = match store.term(decl.ty) {
            Some(Term::Pi(telescope, result, _))
                if store.telescope_len(telescope) as usize == count =>
            {
                result
            }
            Some(Term::Sort(..)) if count == 0 => decl.ty,
            _ => return Ok(None),
        };
        Ok(match store.term(result) {
            Some(Term::Sort(level, _)) => Some(level),
            _ => None,
        })
    }
}

/// `level` as a mention renamed it, or as it is where the mention kept it.
fn renamed_level(renamed: &BTreeMap<LevelId, LevelId>, level: LevelId) -> LevelId {
    *renamed.get(&level).unwrap_or(&level)
}
