//! What the elaborator tells the core printer about modules: the module a
//! definition of another module is written behind in a message (`lang.md`
//! 2.9).
//!
//! A name of the file itself, and a name of the two modules every file has in
//! scope, `std.prelude` and `std.machine`, is written bare. Any other one is
//! written behind the last name of its module's path, `vec.Vec`, and behind
//! the whole path, `std.vec.Vec`, when another module the file reaches has
//! the same last name.

use std::collections::BTreeMap;

use lus_core::ids::{GlobalId, TypeConId};
use lus_core::print::ModulePaths;

use crate::ctx::{Ctx, TypeInfo};
use crate::items::ItemRef;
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
    pub fn new(ctx: &'c Ctx<'_>) -> Self {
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

    /// The path `module` is written as from `here`, or nothing when its
    /// names are written bare.
    fn prefix(&self, module: ModuleId) -> Option<String> {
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
            .any(|import| import.stmt.is_none() && import.target == Some(module));
        if silent {
            return None;
        }
        let path = &session.module(module)?.name;
        let last = last_name(path);
        let clash = current
            .imports
            .iter()
            .filter_map(|import| import.target)
            .filter(|other| *other != module)
            .filter_map(|other| session.module(other))
            .any(|other| last_name(&other.name) == last);
        if clash {
            return Some(path.clone());
        }
        Some(last.to_string())
    }
}

impl ModulePaths for ModulePrefixes<'_> {
    fn of_global(&self, id: GlobalId) -> Option<String> {
        let item = self.items.get(&id)?;
        self.prefix(item.module)
    }

    fn of_type_con(&self, id: TypeConId) -> Option<String> {
        let module = self.types.get(&id)?.module;
        self.prefix(module)
    }
}

/// The last name of a module's path: `vec` of `std.vec`.
fn last_name(path: &str) -> &str {
    path.rsplit('.').next().unwrap_or(path)
}

#[cfg(test)]
mod tests {
    use super::last_name;

    #[test]
    fn the_last_name_of_a_path_is_after_its_last_dot() {
        assert_eq!(last_name("std.vec"), "vec");
        assert_eq!(last_name("main"), "main");
        assert_eq!(last_name("app.util.vec"), "vec");
    }
}
