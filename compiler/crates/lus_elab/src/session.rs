//! The session: every module of a run, in the order of `lang.md` section 8,
//! with its tree, its imports and its state.

use std::collections::BTreeMap;
use std::num::NonZeroU32;

use lus_diag::diagnostic::{Diagnostic, sort};
use lus_diag::source::SourceMap;
use lus_diag::span::{FileId, Span};
use lus_syntax::ast::{Ast, ExprId, Ident, StmtId};
use lus_syntax::intern::Interner;

use crate::items::Item;
use crate::lookup::Head;

/// One module of a run. The index into the modules of the session is the
/// number minus one, so an `Option<ModuleId>` is still four bytes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ModuleId(NonZeroU32);

impl ModuleId {
    /// The id of the module that sits at `index` in the session.
    pub fn new(index: u32) -> Self {
        // A run never holds `u32::MAX` modules, so the saturation below is not
        // reachable; it only keeps this total.
        let number = index.saturating_add(1);
        ModuleId(NonZeroU32::new(number).unwrap_or(NonZeroU32::MAX))
    }

    /// The index of the module in the session.
    pub fn index(self) -> u32 {
        self.0.get() - 1
    }
}

/// What the checker will do with a module.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ModuleState {
    /// The module is read and checked.
    Ok,
    /// The file has a syntax error, so the module has no item and is not
    /// checked.
    SyntaxErrors,
    /// The module is not checked because of a module it reaches.
    NotChecked {
        /// The first module it reaches, in source order, that is the reason.
        because: Because,
    },
}

/// Why a module is not checked: the module it reaches that is the reason,
/// which is a module of the run or a path that reaches no file.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Because {
    /// A module of the run: it has a syntax error, it is not checked itself,
    /// or it is on a cycle.
    Module(ModuleId),
    /// A path that reaches no file, as it was written up to the name that
    /// was not found.
    NotFound(String),
}

/// One module a module reaches by a path whose head is the name of a root,
/// or one of the two that every module has in scope without saying so.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Import {
    /// The first top-level statement a path to the module is written in, or
    /// `None` for one that no path names.
    pub stmt: Option<StmtId>,
    /// True for `std.prelude` and `std.machine`, whose names are in scope in
    /// every file. `std.memory`, which a file reaches by an index or another
    /// step of `lang.md` 2.10, has none of its names in scope.
    pub silent: bool,
    /// Where that first path is written, or `None` for a silent one.
    pub span: Option<Span>,
    /// The module as the path writes it, such as `std.vec`. For a path that
    /// reaches no file it is the path up to the name that was not found.
    pub module: String,
    /// Every path of the file that names this module, as the expression of
    /// its module part: `std.vec` in `std.vec.push`.
    pub exprs: Vec<ExprId>,
    /// The module it names, or `None` when the path reaches no file.
    pub target: Option<ModuleId>,
}

/// A name a module binds that is no item: a module bound by a definition,
/// `vec = std.vec;`, or a name a pattern on a module takes,
/// `(Ref, read = rd) = std.memory;` (`lang.md` 2.9).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bound {
    /// The name the file binds, where it is written.
    pub name: Ident,
    /// True when the file exports it.
    pub is_pub: bool,
    /// What the name stands for: an item of another module, or a module.
    pub target: Head,
    /// The top-level statement that binds it.
    pub definition: StmtId,
    /// The index of that statement: the name is in scope after it.
    pub in_scope_after: u32,
}

/// One module of a run: one file, its tree, and what it imports.
pub struct Module {
    /// Its own id, which is its place in the session.
    pub id: ModuleId,
    /// The name a path reaches it by, such as `std.vec`: the name of the
    /// deepest root that holds its file, then its path below that root.
    pub name: String,
    /// Its file in the source map, whose path is the one the run prints.
    pub file: FileId,
    /// Its tree, whatever the file held.
    pub ast: Ast,
    /// What the checker will do with it.
    pub state: ModuleState,
    /// The modules it reaches, in source order, the two silent ones first.
    pub imports: Vec<Import>,
}

/// A path of the command line that could not be read, with the reason. The
/// command prints one line for each and ends with status 2.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct InputError {
    /// The path as it was given.
    pub path: String,
    /// Why it could not be read.
    pub reason: String,
}

/// Everything one run of the checker holds: its files, its names, its modules
/// in order, and the diagnostics so far.
#[derive(Default)]
pub struct Session {
    /// The files of the run, in the order they were read.
    pub sources: SourceMap,
    /// The names of the run.
    pub interner: Interner,
    pub(crate) modules: Vec<Module>,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) by_file: BTreeMap<FileId, ModuleId>,
    pub(crate) by_name: BTreeMap<String, ModuleId>,
    pub(crate) input_errors: Vec<InputError>,
    /// The roots of the run, each as its name and its directory as it was
    /// given, in the order they were given.
    pub(crate) roots: Vec<(String, String)>,
    /// The items of each module, by the index of the module.
    items: Vec<Vec<Item>>,
    /// The names each module binds that are no item, by the index of the
    /// module.
    bound: Vec<Vec<Bound>>,
}

impl Session {
    /// A session with no file and no module.
    pub fn new() -> Self {
        Session::default()
    }

    /// Every module of the run, in the order of `lang.md` section 8: a module
    /// comes after every module it imports.
    pub fn modules(&self) -> &[Module] {
        &self.modules
    }

    /// The module `id` stands for. An id of another session gives `None`.
    pub fn module(&self, id: ModuleId) -> Option<&Module> {
        self.modules.get(id.index() as usize)
    }

    /// The module that was read from `file`.
    pub fn module_of_file(&self, file: FileId) -> Option<ModuleId> {
        self.by_file.get(&file).copied()
    }

    /// The first module of that name, in the order of the modules.
    ///
    /// Two files under no root may have one name, `a/x.lus` and `b/x.lus`;
    /// no path reaches either, so that is no error. A path is never resolved
    /// by this: it goes through the roots and the identity of the file it
    /// lands on.
    pub fn module_by_name(&self, name: &str) -> Option<ModuleId> {
        self.by_name.get(name).copied()
    }

    /// The name of a module, or the empty text for an id of another session.
    pub fn name_of(&self, id: ModuleId) -> &str {
        self.module(id).map_or("", |module| module.name.as_str())
    }

    /// The last name of a module, which is what a message puts before the
    /// name of one of its definitions: `vec.Vec` for `Vec` of `std.vec`
    /// (`lang.md` 2.9).
    pub fn short_name(&self, id: ModuleId) -> &str {
        let name = self.name_of(id);
        name.rsplit('.').next().unwrap_or(name)
    }

    /// The path the run prints for a module.
    pub fn path_of(&self, id: ModuleId) -> &str {
        self.module(id)
            .map_or("", |module| self.sources.path(module.file))
    }

    /// The top-level names of a module, in source order. A module that is not
    /// `Ok` has none, and neither has any module before
    /// [`crate::items::collect`] has run.
    pub fn items(&self, module: ModuleId) -> &[Item] {
        self.items
            .get(module.index() as usize)
            .map_or(&[], Vec::as_slice)
    }

    /// The names a module binds that are no item, in source order: the
    /// modules its definitions bind and the names its patterns take.
    pub fn bound(&self, module: ModuleId) -> &[Bound] {
        self.bound
            .get(module.index() as usize)
            .map_or(&[], Vec::as_slice)
    }

    /// The roots of the run, each as its name and its directory, in the order
    /// they were given.
    pub fn roots(&self) -> &[(String, String)] {
        &self.roots
    }

    /// Gives a module its items and the names it binds that are no item. A
    /// module that was given them already keeps the new ones.
    pub(crate) fn set_items(&mut self, module: ModuleId, items: Vec<Item>, bound: Vec<Bound>) {
        let at = module.index() as usize;
        let count = at.saturating_add(1);
        if self.items.len() < count {
            self.items.resize_with(count, Vec::new);
        }
        if self.bound.len() < count {
            self.bound.resize_with(count, Vec::new);
        }
        if let Some(slot) = self.items.get_mut(at) {
            *slot = items;
        }
        if let Some(slot) = self.bound.get_mut(at) {
            *slot = bound;
        }
    }

    /// The errors of the run so far, in the order of the modules and then of
    /// the positions.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// The files of the run in the order of the modules, which is the order a
    /// run reports its errors in.
    pub fn file_order(&self) -> Vec<FileId> {
        self.modules.iter().map(|module| module.file).collect()
    }

    /// The paths of the command line that could not be read.
    pub fn input_errors(&self) -> &[InputError] {
        &self.input_errors
    }

    /// Puts the errors back in the order a run reports them. A pass that adds
    /// errors calls it when it is done.
    pub fn sort_diagnostics(&mut self) {
        let order = self.file_order();
        sort(&mut self.diagnostics, &order);
    }

    /// Whether `name` is the name of a root of the run.
    pub fn is_root(&self, name: &str) -> bool {
        self.roots.iter().any(|(root, _)| root == name)
    }

    /// Drops the items and the bound names of every module and puts back the
    /// diagnostics that were there before they were built, so that a trial
    /// run of the items leaves the session as the loader made it.
    pub(crate) fn forget_items(&mut self, diagnostics: Vec<Diagnostic>) {
        self.items.clear();
        self.bound.clear();
        self.diagnostics = diagnostics;
    }

    /// Adds one error to the run.
    pub(crate) fn report(&mut self, diag: Diagnostic) {
        self.diagnostics.push(diag);
    }

    /// Puts the modules in `order` and gives each its new id. Every id that is
    /// kept anywhere is moved with them, so the session stays sound.
    pub(crate) fn reorder(&mut self, order: &[ModuleId]) {
        let count = self.modules.len();
        let mut moved_to: Vec<Option<ModuleId>> = vec![None; count];
        for (at, old) in order.iter().enumerate() {
            let Ok(index) = u32::try_from(at) else {
                continue;
            };
            if let Some(slot) = moved_to.get_mut(old.index() as usize) {
                *slot = Some(ModuleId::new(index));
            }
        }

        let mut taken: Vec<Option<Module>> = self.modules.drain(..).map(Some).collect();
        let mut modules = Vec::with_capacity(count);
        for old in order {
            if let Some(module) = taken.get_mut(old.index() as usize).and_then(Option::take) {
                modules.push(module);
            }
        }

        for (at, module) in modules.iter_mut().enumerate() {
            if let Ok(index) = u32::try_from(at) {
                module.id = ModuleId::new(index);
            }
            for import in &mut module.imports {
                import.target = import.target.and_then(|old| moved(&moved_to, old));
            }
            if let ModuleState::NotChecked {
                because: Because::Module(old),
            } = &mut module.state
                && let Some(new) = moved(&moved_to, *old)
            {
                *old = new;
            }
        }

        self.by_file.clear();
        self.by_name.clear();
        for module in &modules {
            self.by_file.insert(module.file, module.id);
            self.by_name.entry(module.name.clone()).or_insert(module.id);
        }
        self.modules = modules;
    }
}

/// Where a module went when the session was put in order.
fn moved(moved_to: &[Option<ModuleId>], old: ModuleId) -> Option<ModuleId> {
    moved_to.get(old.index() as usize).copied().flatten()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_id_keeps_its_index() {
        assert_eq!(ModuleId::new(0).index(), 0);
        assert_eq!(ModuleId::new(41).index(), 41);
    }

    #[test]
    fn an_option_of_an_id_is_four_bytes() {
        assert_eq!(size_of::<Option<ModuleId>>(), 4);
    }

    #[test]
    fn a_new_session_holds_nothing() {
        let session = Session::new();
        assert!(session.modules().is_empty());
        assert!(session.diagnostics().is_empty());
        assert!(session.input_errors().is_empty());
        assert!(session.module(ModuleId::new(0)).is_none());
        assert_eq!(session.name_of(ModuleId::new(3)), "");
        assert_eq!(session.path_of(ModuleId::new(3)), "");
    }
}
