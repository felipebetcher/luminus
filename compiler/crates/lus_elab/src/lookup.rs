//! What a name at the top level of a module reaches: the lookups of
//! `compiler/plan/m1.md` section 3.4.
//!
//! A bare name is looked for among the items of the module that are in scope,
//! then among the names its imports bring in bare, then in `prelude` and
//! `machine`. At the head of a path the aliases of the module come between the
//! second step and the third, so `import add;` makes `add.x` the module while
//! a bare `add` is still the name of the prelude.

use lus_syntax::intern::Symbol;

use crate::closest::closest;
use crate::items::ItemRef;
use crate::session::{ModuleId, ModuleState, Session};

/// What the head `a` of a path `a.b` is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Head {
    /// A name of this run, which the field after the dot is taken from.
    Item(ItemRef),
    /// A module, which the name after the dot is a `pub` item of.
    Module(ModuleId),
}

/// Why `alias.name` reaches no item.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum MemberError {
    /// The module has no item of that name, with the near names it has.
    Unknown {
        /// At most three `pub` names within edit distance 2, by distance and
        /// then by bytes.
        closest: Vec<String>,
    },
    /// The module has the item and does not export it.
    NotPub {
        /// The item that is not `pub`.
        item: ItemRef,
    },
    /// The module has no item at all: its file has a syntax error, or it was
    /// not checked. M2 reports nothing for it, since the cause was reported
    /// already, and the definition that asked is listed as not checked.
    NotChecked,
}

impl Session {
    /// The item a bare name reaches at the top-level statement `at` of a
    /// module: an item of the module that is in scope, a name an import
    /// brought in bare, or a `pub` item of `prelude` or of `machine`.
    ///
    /// It needs no case for a module that was not checked: such a module
    /// brings no name in bare, and a module that imports one is itself not
    /// checked, so nothing asks.
    pub fn lookup(&self, module: ModuleId, at: u32, name: Symbol) -> Option<ItemRef> {
        self.top_or_bare(module, at, name)
            .or_else(|| self.silent(module, name))
    }

    /// What the head of a path reaches: the same as [`Session::lookup`], with
    /// the aliases of the module between the bare names and the prelude, and
    /// with no case for a module that was not checked either.
    pub fn lookup_head(&self, module: ModuleId, at: u32, name: Symbol) -> Option<Head> {
        if let Some(item) = self.top_or_bare(module, at, name) {
            return Some(Head::Item(item));
        }
        let found = self.module(module)?;
        for import in &found.imports {
            if import.alias == name
                && let Some(target) = import.target
            {
                return Some(Head::Module(target));
            }
        }
        self.silent(module, name).map(Head::Item)
    }

    /// The `pub` item of that name of another module, or why there is none.
    /// A module that is not `Ok` has no item, so it answers `NotChecked` and
    /// never that the name is unknown.
    pub fn member(&self, target: ModuleId, name: Symbol) -> Result<ItemRef, MemberError> {
        if self.module(target).map(|found| &found.state) != Some(&ModuleState::Ok) {
            return Err(MemberError::NotChecked);
        }
        let items = self.items(target);
        for (index, item) in items.iter().enumerate() {
            if item.name.sym != name {
                continue;
            }
            let found = ItemRef {
                module: target,
                index: u32::try_from(index).unwrap_or(u32::MAX),
            };
            return if item.is_pub {
                Ok(found)
            } else {
                Err(MemberError::NotPub { item: found })
            };
        }
        let exported: Vec<&str> = items
            .iter()
            .filter(|item| item.is_pub)
            .map(|item| self.interner.get(item.name.sym))
            .collect();
        Err(MemberError::Unknown {
            closest: closest(self.interner.get(name), &exported),
        })
    }

    /// The first two steps of a lookup: the items of the module that are in
    /// scope, then the names its imports bring in bare.
    fn top_or_bare(&self, module: ModuleId, at: u32, name: Symbol) -> Option<ItemRef> {
        for (index, item) in self.items(module).iter().enumerate() {
            // Nothing at the top level is in scope before it is written, so a
            // name of the prelude still answers above its definition.
            if item.name.sym == name && at > item.in_scope_after {
                return Some(ItemRef {
                    module,
                    index: u32::try_from(index).unwrap_or(u32::MAX),
                });
            }
        }
        for (bare, item) in self.bare_imports(module) {
            if bare.sym == name {
                return Some(*item);
            }
        }
        None
    }

    /// The last step of a lookup: the `pub` items of `prelude` and then of
    /// `machine`, as far as the module imports them. `prelude` imports
    /// neither and `machine` imports `prelude` only.
    fn silent(&self, module: ModuleId, name: Symbol) -> Option<ItemRef> {
        let found = self.module(module)?;
        for import in &found.imports {
            // The two silent imports are the ones with no statement, and they
            // come first, `prelude` before `machine`.
            if import.stmt.is_some() {
                continue;
            }
            let Some(target) = import.target else {
                continue;
            };
            if let Ok(item) = self.member(target, name) {
                return Some(item);
            }
        }
        None
    }
}
