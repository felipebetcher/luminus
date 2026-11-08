//! What the elaborator tells the core printer about modules: the module a
//! definition of another module is written behind in a message (`lang.md`
//! 2.9).
//!
//! A name of the file itself, and a name of the two modules every file has in
//! scope, `std.prelude` and `std.fixed_integers`, is written bare. Any other one is
//! written behind the last name of its module's path, `array_list.ArrayList`, and behind
//! the whole path, `std.array_list.ArrayList`, when another module the file reaches has
//! the same last name.

use std::collections::BTreeMap;

use lus_core::print::ModulePaths;
use lus_term::ids::{GlobalId, TypeConId};

use crate::ctx::{Ctx, TypeInfo};
use crate::items::ItemRef;
use crate::lookup::Head;
use crate::session::{ModuleId, Session};

/// The module paths of the definitions a message of the module `here`
/// mentions.
#[derive(Clone, Copy)]
pub struct ModulePrefixes<'c> {
    session: &'c Session,
    here: ModuleId,
    items: &'c BTreeMap<GlobalId, ItemRef>,
    types: &'c BTreeMap<TypeConId, TypeInfo>,
}

impl<'c> ModulePrefixes<'c> {
    /// The paths as the module being elaborated reads them.
    pub fn new<'r>(ctx: &'c Ctx<'_, 'r>) -> Self {
        let (items, types) = ctx.module_tables();
        ModulePrefixes::of(ctx.session(), ctx.module(), items, types)
    }

    /// The same from the tables of a context that is borrowed in parts.
    pub fn of(
        session: &'c Session,
        here: ModuleId,
        items: &'c BTreeMap<GlobalId, ItemRef>,
        types: &'c BTreeMap<TypeConId, TypeInfo>,
    ) -> Self {
        ModulePrefixes {
            session,
            here,
            items,
            types,
        }
    }

    /// The path a name of `module` is written behind from `here`, so that it
    /// resolves there as written (`lang.md` 2.9): nothing for this module or
    /// a silent import; empty where this file binds the name itself from
    /// that module; the name this file binds the module to; or else the
    /// module's whole path, which every file reaches through its root.
    fn prefix(&self, module: ModuleId, name: &str) -> Option<String> {
        if module == self.here {
            return None;
        }
        let session = self.session;
        let current = session.module(self.here)?;
        // A silent import is one of the two modules every file has in scope,
        // and their names are read bare in the file (`lang.md` 2.9).
        let silent = current
            .imports
            .iter()
            .any(|import| import.silent && import.target == Some(module));
        if silent {
            return None;
        }
        let text = |sym| session.interner.get(sym);
        let bound = session.bound(self.here);
        let bare = !name.is_empty()
            && bound.iter().any(|one| match one.target {
                Head::Item(item) => {
                    item.module == module
                        && text(one.name.sym) == name
                        && session
                            .items(module)
                            .get(item.index as usize)
                            .is_some_and(|own| text(own.name.sym) == name)
                }
                Head::Module(_) => false,
            });
        if bare {
            return Some(String::new());
        }
        let alias = bound
            .iter()
            .find(|one| one.target == Head::Module(module))
            .map(|one| text(one.name.sym).to_string());
        Some(alias.unwrap_or_else(|| {
            session
                .module(module)
                .map_or_else(String::new, |found| found.name.clone())
        }))
    }
}

impl ModulePaths for ModulePrefixes<'_> {
    fn of_global(&self, id: GlobalId, name: &str) -> Option<String> {
        let item = self.items.get(&id)?;
        self.prefix(item.module, name)
    }

    fn of_type_con(&self, id: TypeConId, name: &str) -> Option<String> {
        let module = self.types.get(&id)?.module;
        self.prefix(module, name)
    }
}
