//! What a name at the top level of a module reaches (`lang.md` 2.9).
//!
//! A name is looked for among the names of the file that are in scope, its
//! items and the names it binds from modules, then among the `public` names of
//! `std.prelude` and `std.fixed_integers`. So a definition of the file, or a name
//! bound from a module, hides a name of the prelude. The name of a root is
//! outside every file too, and it is only ever the head of a path, which
//! [`module_of_path`] reads.

use lus_diag::span::Span;
use lus_syntax::ast::{Ast, ExprId};
use lus_syntax::intern::Symbol;

use crate::closest::closest;
use crate::items::ItemRef;
use crate::root_paths::names_of_path;
use crate::session::{ModuleId, ModuleState, Session};

/// What a name stands for at the top level: an item, or a module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Head {
    /// An item of this run, which is a value.
    Item(ItemRef),
    /// A module, whose `public` names are its fields.
    Module(ModuleId),
}

/// Why `module.name` reaches nothing.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum MemberError {
    /// The module has no name of that kind. The near names it has are
    /// found where the error is written, so that a lookup that only asks
    /// whether a name is there leaves nothing behind.
    Unknown,
    /// The module has the name and does not export it.
    NotPub {
        /// The module that has it.
        module: ModuleId,
        /// Where that module writes the name.
        span: Span,
    },
    /// The module has no name at all: its file has a syntax error, or it was
    /// not checked. The elaborator reports nothing for it, since the cause
    /// was reported already, and the definition that asked is listed as not
    /// checked.
    NotChecked,
}

/// What a name of the file is at a place, as far as a path is concerned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Scoped {
    /// A name of the file, or a local, bound to a module.
    Module(ModuleId),
    /// A name of the file, or a local, bound to a value. It hides a root.
    Value,
    /// No name of the file or of the scope: a root or a name of the prelude.
    Outside,
}

impl Session {
    /// What a name reaches at the top-level statement `at` of a module: a
    /// name of the file that is in scope, or else a `public` name of
    /// `std.prelude` or of `std.fixed_integers`.
    ///
    /// It needs no case for a module that was not checked: such a module has
    /// no name, and a module that reaches one is itself not checked, so
    /// nothing asks.
    pub fn lookup(&self, module: ModuleId, at: u32, name: Symbol) -> Option<Head> {
        let found = self
            .in_file(module, at, name)
            .or_else(|| self.silent(module, name));
        self.note_name(false, module, name, found);
        found
    }

    /// Notes that `name` was looked up from or in `module` and reached
    /// `found`, when the run notes what each item reads.
    fn note_name(&self, member: bool, module: ModuleId, name: Symbol, found: Option<Head>) {
        lus_core::read_set::note(|| lus_core::read_set::Read::Name {
            member,
            module: module.index(),
            name: self.interner.shared(name),
            answer: found.map(|head| match head {
                Head::Item(item) => (item.module.index(), item.index),
                Head::Module(target) => (target.index(), u32::MAX),
            }),
        });
    }

    /// The name of the file that is in scope at the top-level statement `at`:
    /// an item, or a name the file binds from a module. Nothing at the top
    /// level is in scope before it is written (`lang.md` 2.2).
    pub fn in_file(&self, module: ModuleId, at: u32, name: Symbol) -> Option<Head> {
        for (index, item) in self.items(module).iter().enumerate() {
            if item.name.sym == name && at > item.in_scope_after {
                return Some(Head::Item(ItemRef {
                    module,
                    index: u32::try_from(index).unwrap_or(u32::MAX),
                }));
            }
        }
        self.bound(module)
            .iter()
            .find(|bound| bound.name.sym == name && at > bound.in_scope_after)
            .map(|bound| bound.target)
    }

    /// The `public` name of that name of a module, which is a field of the
    /// module (`lang.md` 2.9), or why there is none. A module that is not
    /// `Ok` has no name, so it answers `NotChecked` and never that the name
    /// is unknown.
    pub fn member(&self, target: ModuleId, name: Symbol) -> Result<Head, MemberError> {
        let found = self.member_of(target, name);
        self.note_name(true, target, name, found.as_ref().ok().copied());
        found
    }

    /// What [`Session::member`] answers, with nothing noted.
    fn member_of(&self, target: ModuleId, name: Symbol) -> Result<Head, MemberError> {
        if self.module(target).map(|found| &found.state) != Some(&ModuleState::Ok) {
            return Err(MemberError::NotChecked);
        }
        let items = self.items(target);
        for (index, item) in items.iter().enumerate() {
            if item.name.sym != name {
                continue;
            }
            if !item.is_pub {
                return Err(MemberError::NotPub {
                    module: target,
                    span: item.name.span,
                });
            }
            return Ok(Head::Item(ItemRef {
                module: target,
                index: u32::try_from(index).unwrap_or(u32::MAX),
            }));
        }
        let bound = self.bound(target);
        if let Some(found) = bound.iter().find(|found| found.name.sym == name) {
            if !found.is_pub {
                return Err(MemberError::NotPub {
                    module: target,
                    span: found.name.span,
                });
            }
            return Ok(found.target);
        }
        Err(MemberError::Unknown)
    }

    /// The `public` names of a module near `name`: what an error for a name
    /// the module does not have offers.
    pub fn near_names(&self, module: ModuleId, name: Symbol) -> Vec<String> {
        let exported: Vec<&str> = self
            .pub_names(module)
            .into_iter()
            .map(|sym| self.interner.get(sym))
            .collect();
        closest(self.interner.get(name), &exported)
    }

    /// The `public` names of a module, in source order, items first.
    pub fn pub_names(&self, module: ModuleId) -> Vec<Symbol> {
        let items = self
            .items(module)
            .iter()
            .filter(|item| item.is_pub)
            .map(|item| item.name.sym);
        let bound = self
            .bound(module)
            .iter()
            .filter(|found| found.is_pub)
            .map(|found| found.name.sym);
        items.chain(bound).collect()
    }

    /// The last step of a lookup: the `public` names of `std.prelude` and then
    /// of `std.fixed_integers`, as far as the module has them. The prelude has
    /// neither and the fixed integers module has the prelude only.
    fn silent(&self, module: ModuleId, name: Symbol) -> Option<Head> {
        let found = self.module(module)?;
        for import in &found.imports {
            // The two silent ones come first, the prelude before the machine
            // module.
            if !import.silent {
                continue;
            }
            let Some(target) = import.target else {
                continue;
            };
            if let Ok(head) = self.member(target, name) {
                return Some(head);
            }
        }
        None
    }

    /// The two modules whose `public` names a module has bare, as far as it has
    /// them: `std.prelude`, then `std.fixed_integers`.
    pub fn silent_modules(&self, module: ModuleId) -> Vec<ModuleId> {
        self.module(module)
            .map(|found| {
                found
                    .imports
                    .iter()
                    .filter(|import| import.silent)
                    .filter_map(|import| import.target)
                    .collect()
            })
            .unwrap_or_default()
    }
}

/// The module an expression of a module names, when it names one: a name
/// bound to a module, a path from a root that nothing hides, such as
/// `std.array_list`, or a field of a module that is a module, such as
/// `app.lib.array_list` after `public array_list = std.array_list;` in `lib.lus` (`lang.md` 2.9).
/// Anything else is a value, and `None`.
///
/// `scoped` says what a name of the file is where the expression stands: the
/// top-level names in scope and, in a body, the locals.
pub(crate) fn module_of_path(
    session: &Session,
    module: ModuleId,
    ast: &Ast,
    expr: ExprId,
    scoped: &mut dyn FnMut(Symbol) -> Scoped,
) -> Option<ModuleId> {
    let (parts, chain) = names_of_path(ast, expr)?;
    let head = *parts.first()?;
    // The module part of the path, and how many of its names it takes.
    let (mut found, taken) = match scoped(head) {
        Scoped::Module(target) => (target, 1),
        Scoped::Value => return None,
        Scoped::Outside => match root_part(session, module, ast, &parts, &chain) {
            Some(reached) => reached,
            None => match session.silent(module, head)? {
                Head::Module(target) => (target, 1),
                Head::Item(_) => return None,
            },
        },
    };
    for field in parts.iter().skip(taken) {
        match session.member(found, *field) {
            Ok(Head::Module(target)) => found = target,
            _ => return None,
        }
    }
    Some(found)
}

/// The module a path from a root reaches, and how many names that takes, as
/// the graph found it: the longest prefix of the path that is one of the
/// paths the module reaches. A path of a tree the checker built for an async
/// function is no node the graph read, so it is read by its text: the
/// longest prefix that is a module the file reaches, directly or through the
/// modules it reaches (`lang.md` 2.5, 2.9).
fn root_part(
    session: &Session,
    module: ModuleId,
    ast: &Ast,
    parts: &[Symbol],
    chain: &[ExprId],
) -> Option<(ModuleId, usize)> {
    let found = session.module(module)?;
    if !std::ptr::eq(ast, &found.ast) {
        let mut text = String::new();
        let mut reached = None;
        for (at, part) in parts.iter().enumerate() {
            if at > 0 {
                text.push('.');
            }
            text.push_str(session.interner.get(*part));
            // A module the file reaches, or one it reaches through those, which
            // comes before it in the order of the run and is elaborated.
            let known = found
                .imports
                .iter()
                .find(|import| !import.silent && import.module == text)
                .and_then(|import| import.target)
                .or_else(|| {
                    session
                        .module_by_name(&text)
                        .filter(|target| target.index() < module.index())
                });
            if let Some(target) = known {
                reached = Some((target, at.saturating_add(1)));
            }
        }
        return reached;
    }
    for (at, expr) in chain.iter().enumerate().rev() {
        let import = found
            .imports
            .iter()
            .find(|import| import.exprs.contains(expr));
        if let Some(import) = import {
            return Some((import.target?, at.saturating_add(1)));
        }
    }
    None
}
