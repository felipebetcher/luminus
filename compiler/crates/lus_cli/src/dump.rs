//! What `lus dump modules` prints: the modules of a run, in order.
//!
//! The form is line-oriented and is a snapshot, so it does not change without
//! a reason. A module starts a block at the left margin and everything it
//! holds is indented by two spaces, in this order:
//!
//! ```text
//! module std.vec                 the name it is imported by
//!   path examples/std/vec.lus    the path the run prints for its file
//!   state ok                     `ok`, `syntax errors`, or
//!                                `not checked (imports NAME)`
//!   import vec std.vec           the alias, then the module as it is written
//!   import prelude prelude silent      one of the two every module has
//!   import gone missing not found      no root has it
//!   bare new from std.vec        a name an import list brought in bare
//!   item pub new def after 2     `pub` when it is exported, the name, the
//!                                form that declares it, and the index of the
//!                                top-level statement it is in scope after
//! ```
//!
//! The imports come in source order, the two silent ones first; the bare names
//! and the items come in source order as well.

use std::fmt::Write as _;

use lus_elab::items::ItemKind;
use lus_elab::{Because, Module, ModuleState, Session};

/// Every module of the run, in the order of `lang.md` section 10.
pub(crate) fn print_modules(session: &Session) -> String {
    let mut out = String::new();
    for module in session.modules() {
        let _ = writeln!(out, "module {}", module.name);
        let _ = writeln!(out, "  path {}", session.sources.path(module.file));
        let _ = writeln!(out, "  state {}", state(session, module));
        for import in &module.imports {
            let alias = session.interner.get(import.alias);
            let _ = write!(out, "  import {alias} {}", import.module);
            if import.stmt.is_none() {
                let _ = write!(out, " silent");
            }
            if import.target.is_none() {
                let _ = write!(out, " not found");
            }
            let _ = writeln!(out);
        }
        for (name, item) in session.bare_imports(module.id) {
            let _ = writeln!(
                out,
                "  bare {} from {}",
                session.interner.get(name.sym),
                session.name_of(item.module)
            );
        }
        for item in session.items(module.id) {
            let _ = writeln!(
                out,
                "  item {}{} {} after {}",
                if item.is_pub { "pub " } else { "" },
                session.interner.get(item.name.sym),
                kind(item.kind),
                item.in_scope_after
            );
        }
    }
    out
}

/// What the checker will do with a module, in one line.
fn state(session: &Session, module: &Module) -> String {
    match &module.state {
        ModuleState::Ok => "ok".to_string(),
        ModuleState::SyntaxErrors => "syntax errors".to_string(),
        ModuleState::NotChecked { because } => {
            format!("not checked (imports {})", reason(session, because))
        }
    }
}

/// The module that is the reason another one is not checked.
pub(crate) fn reason<'a>(session: &'a Session, because: &'a Because) -> &'a str {
    match because {
        Because::Module(id) => session.name_of(*id),
        Because::NotFound(module) => module.as_str(),
    }
}

/// The form that declares an item, as `lang.md` writes it.
fn kind(kind: ItemKind) -> &'static str {
    match kind {
        ItemKind::Def => "def",
        ItemKind::Extern => "extern",
        ItemKind::Axiom => "axiom",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_kind_is_the_word_that_declares_it() {
        assert_eq!(kind(ItemKind::Def), "def");
        assert_eq!(kind(ItemKind::Extern), "extern");
        assert_eq!(kind(ItemKind::Axiom), "axiom");
    }

    #[test]
    fn a_session_with_no_module_prints_nothing() {
        assert_eq!(print_modules(&Session::new()), "");
    }
}
