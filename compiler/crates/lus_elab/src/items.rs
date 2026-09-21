//! The items of each module, the names its import lists bring in bare, and the
//! errors of the top level.
//!
//! It is `lang.md` 2.2 and 2.9 read as an algorithm, written out in
//! `compiler/plan/m1.md` sections 3.3 and 3.5. [`collect`] walks the modules in
//! the order of the session, so that the items an import list asks for are
//! built before the list is read.

use std::collections::{BTreeMap, BTreeSet};

use lus_diag::codes::{
    BINDING_TAKES_MODULE_NAME, FORWARD_DECLARATION_HAS_NO_DEFINITION, NAME_DEFINED_TWICE,
    NAME_NOT_PUB, PUB_DISAGREES, UNKNOWN_NAME,
};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{Ast, Ident, Range, Stmt, StmtId};
use lus_syntax::intern::Symbol;

use crate::lookup::MemberError;
use crate::session::{Module, ModuleId, ModuleState, Session};

/// Which of the three top-level forms declares an item.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemKind {
    /// `name = value;`, with or without a forward declaration.
    Def,
    /// `extern name: ty;`, which exists at runtime.
    Extern,
    /// `axiom name: ty;`, which exists for the checker only.
    Axiom,
}

/// One top-level name of a module: where it is written, whether it is
/// exported, and the statement it is in scope after.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Item {
    /// The name, at the place its definition writes it.
    pub name: Ident,
    /// True when the item is exported. With a forward declaration it is what
    /// the declaration says, which is what `lang.md` 2.2 makes the rule.
    pub is_pub: bool,
    /// Which form declares it.
    pub kind: ItemKind,
    /// Its forward declaration, when it has one.
    pub declaration: Option<StmtId>,
    /// The statement that defines it.
    pub definition: StmtId,
    /// The index of the top-level statement it is in scope after: its forward
    /// declaration when it has one, and its definition when it has none.
    pub in_scope_after: u32,
}

/// One item of one module, which is what a lookup gives back.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ItemRef {
    /// The module the item belongs to.
    pub module: ModuleId,
    /// Its place in the items of that module.
    pub index: u32,
}

/// Builds the items and the bare imports of every module of the session and
/// reports the errors of the top level: LUS1001, LUS1004 to LUS1007 and
/// LUS1009, one for each statement at most. It runs once, on the session that
/// [`crate::load`] gave.
pub fn collect(session: &mut Session) {
    let count = session.modules().len();
    for index in 0..count {
        let Ok(index) = u32::try_from(index) else {
            continue;
        };
        let id = ModuleId::new(index);
        // A module comes after every module it imports, so the items an import
        // list asks for are in the session already.
        let found = Collector::run(session, id);
        session.set_items(id, found.items, found.bare);
        for diag in found.diags {
            session.report(diag);
        }
    }
    session.sort_diagnostics();
}

/// Where an error of this phase sits: one top-level statement, and, for a
/// name of the list of an `import`, its place in that list. Each name of a
/// list is a cause of its own, so each one is told.
type Site = (StmtId, Option<u32>);

/// What one module gives: its items, the names its imports bring in bare, and
/// its errors.
struct Collected {
    items: Vec<Item>,
    bare: Vec<(Ident, ItemRef)>,
    diags: Vec<Diagnostic>,
}

impl Collected {
    /// What a module that is not checked gives.
    fn nothing() -> Self {
        Collected {
            items: Vec::new(),
            bare: Vec::new(),
            diags: Vec::new(),
        }
    }
}

/// What a top-level name of the module is bound to while the items are built.
struct Slot {
    /// The name as the first statement that took it writes it. The note of a
    /// later error points there.
    first: Ident,
    /// How far the name has come.
    state: State,
}

/// How far a top-level name has come while the items are built.
enum State {
    /// A forward declaration that is waiting for its definition.
    Declared {
        /// The statement that declares it.
        stmt: StmtId,
        /// Whether the declaration says `pub`.
        is_pub: bool,
        /// The top-level statement it is in scope after.
        at: u32,
    },
    /// A name that needs nothing more: an item, one an import list brought in
    /// bare, or a declaration that an `extern` or an `axiom` took.
    Taken,
}

/// The walk over the top-level statements of one module.
struct Collector<'a> {
    session: &'a Session,
    me: &'a Module,
    /// The aliases of the module, each with the `import` that binds it first.
    /// `prelude` and `machine` have no statement.
    aliases: BTreeMap<Symbol, Option<StmtId>>,
    slots: BTreeMap<Symbol, Slot>,
    /// The binding sites that have an error of this phase already.
    reported: BTreeSet<Site>,
    out: Collected,
}

impl<'a> Collector<'a> {
    /// The items, the bare names and the errors of one module. A module that
    /// is not `Ok` gets none of the three: its file is not read this far.
    fn run(session: &'a Session, id: ModuleId) -> Collected {
        let Some(me) = session.module(id) else {
            return Collected::nothing();
        };
        if me.state != ModuleState::Ok {
            return Collected::nothing();
        }
        let mut aliases = BTreeMap::new();
        for import in &me.imports {
            aliases.entry(import.alias).or_insert(import.stmt);
        }
        let mut collector = Collector {
            session,
            me,
            aliases,
            slots: BTreeMap::new(),
            reported: BTreeSet::new(),
            out: Collected::nothing(),
        };
        let top: Vec<StmtId> = me.ast.stmt_list(me.ast.top).to_vec();
        for (at, stmt) in top.into_iter().enumerate() {
            let Ok(at) = u32::try_from(at) else {
                continue;
            };
            collector.statement(stmt, at);
        }
        collector.declarations_with_no_definition();
        collector.out
    }

    /// One top-level statement. A statement of another kind, such as the
    /// `Error` a broken file leaves, declares nothing.
    fn statement(&mut self, stmt: StmtId, at: u32) {
        match *self.me.ast.stmt(stmt) {
            Stmt::Import { names, .. } => self.import(stmt, names),
            Stmt::Def {
                is_pub,
                name,
                value: None,
                ..
            } => self.forward_declaration(stmt, name, is_pub, at),
            Stmt::Def {
                is_pub,
                name,
                value: Some(_),
                ..
            } => self.definition(stmt, name, is_pub, at),
            Stmt::Extern { is_pub, name, .. } => {
                self.declared_name(stmt, name, is_pub, at, ItemKind::Extern);
            }
            Stmt::Axiom { is_pub, name, .. } => {
                self.declared_name(stmt, name, is_pub, at, ItemKind::Axiom);
            }
            _ => {}
        }
    }

    /// One `import`: the second one of an alias is LUS1007 and brings nothing
    /// in, and the names of a list are looked up in the module they come from.
    fn import(&mut self, stmt: StmtId, names: Option<Range<Ident>>) {
        let Some(import) = self
            .me
            .imports
            .iter()
            .find(|import| import.stmt == Some(stmt))
            .cloned()
        else {
            return;
        };
        let first = self.aliases.get(&import.alias).copied();
        if first != Some(Some(stmt)) {
            // Two `import` statements of one alias name the module twice,
            // whether they write the same path or two that end in one name.
            self.imported_twice(stmt, &import.module, import.alias, first.flatten());
            return;
        }
        let (Some(names), Some(target)) = (names, import.target) else {
            return;
        };
        let list: Vec<Ident> = self.me.ast.idents(names).to_vec();
        for (index, name) in list.into_iter().enumerate() {
            let site = (stmt, Some(u32::try_from(index).unwrap_or(u32::MAX)));
            match self.session.member(target, name.sym) {
                Ok(item) => self.bare_name(site, name, item),
                Err(MemberError::Unknown { closest }) => {
                    self.unknown_name(site, name, &import.module, closest);
                }
                Err(MemberError::NotPub { item }) => {
                    self.not_pub(site, name, &import.module, item);
                }
                // A target that is not checked has no name to give, and why
                // it is not checked was reported already.
                Err(MemberError::NotChecked) => {}
            }
        }
    }

    /// One name of an import list that the module has and exports.
    fn bare_name(&mut self, site: Site, name: Ident, item: ItemRef) {
        if self.defined_twice(site, name) {
            return;
        }
        self.takes_an_alias(site, name);
        self.out.bare.push((name, item));
        self.slots.insert(
            name.sym,
            Slot {
                first: name,
                state: State::Taken,
            },
        );
    }

    /// `name: ty;`, a forward declaration, which puts the name in scope from
    /// the statement after it.
    fn forward_declaration(&mut self, stmt: StmtId, name: Ident, is_pub: bool, at: u32) {
        if self.defined_twice((stmt, None), name) {
            return;
        }
        self.takes_an_alias((stmt, None), name);
        self.slots.insert(
            name.sym,
            Slot {
                first: name,
                state: State::Declared { stmt, is_pub, at },
            },
        );
    }

    /// `name = value;`, which is the definition of a forward declaration above
    /// when there is one.
    fn definition(&mut self, stmt: StmtId, name: Ident, is_pub: bool, at: u32) {
        if let Some((first, declaration, declared, scope)) = self.waiting(name.sym) {
            if declared != is_pub {
                self.pub_disagrees(stmt, name, first, is_pub);
            }
            self.out.items.push(Item {
                name,
                // The declaration is what `lang.md` 2.2 makes the rule, so it
                // is what the item goes on with when the two disagree.
                is_pub: declared,
                kind: ItemKind::Def,
                declaration: Some(declaration),
                definition: stmt,
                in_scope_after: scope,
            });
            self.set_state(name.sym, State::Taken);
            return;
        }
        if self.defined_twice((stmt, None), name) {
            return;
        }
        self.takes_an_alias((stmt, None), name);
        self.add_item(name, is_pub, ItemKind::Def, stmt, at);
    }

    /// `extern name: ty;` or `axiom name: ty;`. Neither can be the definition
    /// of a forward declaration, so one that follows a declaration of its name
    /// takes it a second time.
    fn declared_name(&mut self, stmt: StmtId, name: Ident, is_pub: bool, at: u32, kind: ItemKind) {
        if let Some((first, ..)) = self.waiting(name.sym) {
            self.name_defined_twice((stmt, None), name, first);
            // The declaration was answered, badly, so it is no LUS1006; and
            // the statement that is LUS1007 is no item.
            self.set_state(name.sym, State::Taken);
            return;
        }
        if self.defined_twice((stmt, None), name) {
            return;
        }
        self.takes_an_alias((stmt, None), name);
        self.add_item(name, is_pub, kind, stmt, at);
    }

    /// Adds an item with no forward declaration and binds its name.
    fn add_item(&mut self, name: Ident, is_pub: bool, kind: ItemKind, stmt: StmtId, at: u32) {
        self.out.items.push(Item {
            name,
            is_pub,
            kind,
            declaration: None,
            definition: stmt,
            in_scope_after: at,
        });
        self.slots.insert(
            name.sym,
            Slot {
                first: name,
                state: State::Taken,
            },
        );
    }

    /// The forward declaration of that name that is still waiting for its
    /// definition: where it is written, its statement, its `pub` and the
    /// statement it is in scope after.
    fn waiting(&self, name: Symbol) -> Option<(Ident, StmtId, bool, u32)> {
        match self.slots.get(&name) {
            Some(Slot {
                first,
                state: State::Declared { stmt, is_pub, at },
            }) => Some((*first, *stmt, *is_pub, *at)),
            _ => None,
        }
    }

    /// Moves a name on, keeping the place the first statement wrote it.
    fn set_state(&mut self, name: Symbol, state: State) {
        if let Some(slot) = self.slots.get_mut(&name) {
            slot.state = state;
        }
    }

    /// Reports LUS1007 when the name is taken already. A statement that is
    /// LUS1007 is ignored from then on: it is no item and no import.
    fn defined_twice(&mut self, site: Site, name: Ident) -> bool {
        let Some(first) = self.slots.get(&name.sym).map(|slot| slot.first) else {
            return false;
        };
        self.name_defined_twice(site, name, first);
        true
    }

    /// Reports LUS1001 when the name is one of the aliases of the module. The
    /// binding stays: it is the only one of that name the file has.
    fn takes_an_alias(&mut self, site: Site, name: Ident) {
        let Some(import) = self.aliases.get(&name.sym).copied() else {
            return;
        };
        let text = self.text(name.sym);
        let mut diag = Diagnostic::new(
            BINDING_TAKES_MODULE_NAME,
            self.at(name),
            format!("`{text}` is already the name of a module in this file"),
        )
        .with_data("name", Data::str(text.clone()));
        // `prelude` and `machine` are modules with no `import` to point at.
        if let Some(stmt) = import {
            diag = diag.with_note(
                self.loc(path_span(&self.me.ast, stmt)),
                format!("the `import` that makes `{text}` a module"),
            );
        }
        self.report(site, diag);
    }

    /// Reports LUS1007 at a name that is taken already, with a note at the
    /// statement that took it.
    fn name_defined_twice(&mut self, site: Site, name: Ident, first: Ident) {
        let text = self.text(name.sym);
        let diag = Diagnostic::new(
            NAME_DEFINED_TWICE,
            self.at(name),
            format!("`{text}` is defined twice"),
        )
        .with_data("name", Data::str(text))
        .with_note(self.at(first), "the first is here");
        self.report(site, diag);
    }

    /// Reports LUS1007 at the second `import` of one alias, with a note at the
    /// first. The three ways to take an alias twice read differently: the same
    /// module twice, two modules whose paths end in one name, and an `import`
    /// of `prelude` or `machine`, which every module has without saying so.
    fn imported_twice(
        &mut self,
        stmt: StmtId,
        written: &str,
        alias: Symbol,
        first: Option<StmtId>,
    ) {
        let text = self.text(alias);
        // `me` is held for the whole module, so what is read from it here is
        // not borrowed from the error that is built below.
        let me = self.me;
        let before = first.and_then(|stmt| {
            me.imports
                .iter()
                .find(|import| import.stmt == Some(stmt))
                .map(|import| import.module.as_str())
        });
        let message = match before {
            None => {
                format!("`{text}` is imported already: every module imports it without saying so")
            }
            Some(module) if module == written => format!("`{text}` is imported twice"),
            Some(_) => format!("`{text}` is the name of two imports"),
        };
        let mut diag = Diagnostic::new(
            NAME_DEFINED_TWICE,
            self.loc(path_span(&me.ast, stmt)),
            message,
        )
        .with_data("name", Data::str(text))
        .with_data("module", Data::str(written));
        // The silent `prelude` and `machine` have no `import` to point at.
        if let Some(first) = first {
            diag = diag.with_note(
                self.loc(path_span(&self.me.ast, first)),
                "the first is here",
            );
        }
        self.report((stmt, None), diag);
    }

    /// Reports LUS1004 at a name of an import list that the module has not.
    fn unknown_name(&mut self, site: Site, name: Ident, module: &str, closest: Vec<String>) {
        let text = self.text(name.sym);
        let mut diag = Diagnostic::new(
            UNKNOWN_NAME,
            self.at(name),
            format!("`{text}` is not a name of `{module}`"),
        )
        .with_data("name", Data::str(text))
        .with_data("module", Data::str(module));
        if !closest.is_empty() {
            diag = diag.with_data(
                "closest",
                Data::List(closest.into_iter().map(Data::Str).collect()),
            );
        }
        self.report(site, diag);
    }

    /// Reports LUS1005 at a name of an import list that the module has and
    /// does not export, with a note at the item.
    fn not_pub(&mut self, site: Site, name: Ident, module: &str, item: ItemRef) {
        let text = self.text(name.sym);
        let mut diag = Diagnostic::new(
            NAME_NOT_PUB,
            self.at(name),
            format!("`{text}` is not `pub` in `{module}`"),
        )
        .with_data("name", Data::str(text.clone()))
        .with_data("module", Data::str(module));
        if let Some(loc) = self.item_loc(item) {
            diag = diag.with_note(loc, format!("`{text}` is defined here without `pub`"));
        }
        self.report(site, diag);
    }

    /// Reports LUS1009 at the definition, with a note at its forward
    /// declaration. `is_pub` is what the definition says, so the message says
    /// which of the two has the `pub`.
    fn pub_disagrees(&mut self, stmt: StmtId, name: Ident, declaration: Ident, is_pub: bool) {
        let text = self.text(name.sym);
        let message = if is_pub {
            format!("`{text}` is defined `pub` and declared without it")
        } else {
            format!("`{text}` is declared `pub` and defined without it")
        };
        let diag = Diagnostic::new(PUB_DISAGREES, self.at(name), message)
            .with_data("name", Data::str(text))
            .with_note(self.at(declaration), "the forward declaration is here");
        self.report((stmt, None), diag);
    }

    /// Reports LUS1006 for each forward declaration that stayed and that no
    /// definition answered.
    fn declarations_with_no_definition(&mut self) {
        let waiting: Vec<(StmtId, Ident)> = self
            .slots
            .values()
            .filter_map(|slot| match slot.state {
                State::Declared { stmt, .. } => Some((stmt, slot.first)),
                State::Taken => None,
            })
            .collect();
        for (stmt, name) in waiting {
            let text = self.text(name.sym);
            let diag = Diagnostic::new(
                FORWARD_DECLARATION_HAS_NO_DEFINITION,
                self.at(name),
                format!("`{text}` is declared and never defined"),
            )
            .with_data("name", Data::str(text));
            self.report((stmt, None), diag);
        }
    }

    /// Keeps one error of this phase for each binding site, the first the walk
    /// finds. An error of a whole `import` returns before its list is read, so
    /// a statement that has one tells nothing about its names.
    fn report(&mut self, site: Site, diag: Diagnostic) {
        if self.reported.insert(site) {
            self.out.diags.push(diag);
        }
    }

    /// The text of a name.
    fn text(&self, name: Symbol) -> String {
        self.session.interner.get(name).to_string()
    }

    /// A place in the file of this module.
    fn loc(&self, span: Span) -> Loc {
        Loc::new(self.me.file, span)
    }

    /// Where a name of this module is written.
    fn at(&self, name: Ident) -> Loc {
        self.loc(name.span)
    }

    /// Where the name of an item of another module is written.
    fn item_loc(&self, item: ItemRef) -> Option<Loc> {
        let found = self.session.module(item.module)?;
        let name = self
            .session
            .items(item.module)
            .get(item.index as usize)?
            .name;
        Some(Loc::new(found.file, name.span))
    }
}

/// Where the module path of an `import` is written, which is what LUS1002 and
/// LUS1007 point at.
fn path_span(ast: &Ast, stmt: StmtId) -> Span {
    let Stmt::Import { module, .. } = ast.stmt(stmt) else {
        return ast.stmt_span(stmt);
    };
    let parts = ast.idents(*module);
    match (parts.first(), parts.last()) {
        (Some(first), Some(last)) => first.span.join(last.span),
        _ => ast.stmt_span(stmt),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_item_reference_is_eight_bytes() {
        assert_eq!(size_of::<ItemRef>(), 8);
    }
}
