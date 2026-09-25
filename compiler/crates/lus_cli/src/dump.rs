//! What `lus dump modules` prints: the roots of a run, then its modules, in
//! order.
//!
//! The form is line-oriented and is a snapshot, so it does not change without
//! a reason. The roots come first, one line each, in the order they were
//! given. A module starts a block at the left margin and everything it holds
//! is indented by two spaces, in this order:
//!
//! ```text
//! root std std                   the name of a root, then its directory
//! module std.vec                 the name a path reaches it by
//!   path std/vec.lus             the path the run prints for its file
//!   state ok                     `ok`, `syntax errors`, or
//!                                `not checked (imports NAME)`, as
//!                                `lang.md` section 8 words it
//!   reaches std.prelude silent   one of the two every module has
//!   reaches std.memory           a module a path of the file reaches
//!   reaches std.gone not found   a path that reaches no file
//!   bound memory = std.memory    a name the file binds to a module
//!   bound pub Ptr = memory.Ptr   a name the file binds to a name of a module
//!   item pub new def after 2     `pub` when it is exported, the name, the
//!                                form that declares it, and the index of the
//!                                top-level statement it is in scope after
//! ```
//!
//! The modules a module reaches come in source order, the two silent ones
//! first; the bound names and the items come in source order as well.

use std::fmt::Write as _;

use lus_elab::items::ItemKind;
use lus_elab::lookup::Head;
use lus_elab::{Because, Module, ModuleState, Session};

/// The roots of the run, then every module, in the order of `lang.md`
/// section 8.
pub(crate) fn print_modules(session: &Session) -> String {
    let mut out = String::new();
    for (name, dir) in session.roots() {
        let _ = writeln!(out, "root {name} {dir}");
    }
    for module in session.modules() {
        let _ = writeln!(out, "module {}", module.name);
        let _ = writeln!(out, "  path {}", session.sources.path(module.file));
        let _ = writeln!(out, "  state {}", state(session, module));
        for import in &module.imports {
            let _ = write!(out, "  reaches {}", import.module);
            if import.stmt.is_none() {
                let _ = write!(out, " silent");
            }
            if import.target.is_none() {
                let _ = write!(out, " not found");
            }
            let _ = writeln!(out);
        }
        for bound in session.bound(module.id) {
            let target = match bound.target {
                Head::Module(target) => session.name_of(target).to_string(),
                Head::Item(item) => lus_elab::pub_signature::qualified(session, item),
            };
            let _ = writeln!(
                out,
                "  bound {}{} = {target}",
                if bound.is_pub { "pub " } else { "" },
                session.interner.get(bound.name.sym),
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
