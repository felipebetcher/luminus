//! `load`: it finds the modules of a run, reads them, orders them, and reports
//! the two errors of the graph, LUS1002 and LUS1003.
//!
//! It is `lang.md` 2.2 and 2.9 read as an algorithm, written out in
//! `compiler/plan/m1.md` sections 3.1 and 3.2. The walk is depth first: a file
//! is read when it is first needed, the imports of a file in source order, the
//! two silent ones first. A module that is reached again while it is still on
//! the stack closes a cycle.

use std::collections::{BTreeMap, BTreeSet};

use lus_diag::codes::{IMPORT_CYCLE, MODULE_NOT_FOUND};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{FileId, Loc, Span};
use lus_syntax::ast::{Ast, Stmt, StmtId};
use lus_syntax::intern::{Interner, Symbol};
use lus_syntax::parser::parse;

use crate::files::{Files, ReadError};
use crate::session::{Because, Import, InputError, Module, ModuleId, ModuleState, Session};

/// The module that every other module imports without saying so, and that
/// imports nothing itself.
const PRELUDE: &str = "prelude";
/// The module that every other module imports without saying so, and that
/// imports `prelude` only.
const MACHINE: &str = "machine";

/// Reads the modules of a run and gives the session: every module in the order
/// of `lang.md` section 10, with its tree, its imports and its state, and the
/// errors of the graph.
///
/// `roots` are the `--root` directories, in the order they were given, and
/// `inputs` the paths of the command line: a file, or a directory that stands
/// for every `*.lus` file under it.
pub fn load(files: &dyn Files, roots: &[String], inputs: &[String]) -> Session {
    let mut loader = Loader::new(files);
    let found = loader.take_inputs(roots, inputs);
    for path in &found {
        if let Some(id) = loader.input_module(path) {
            loader.visit(id);
        }
    }
    loader.finish()
}

/// One import before it is resolved: what it names and where it is written.
#[derive(Clone)]
struct Spec {
    /// The module it names, as it is written.
    name: String,
    /// The statement, or `None` for the silent `prelude` and `machine`.
    stmt: Option<StmtId>,
    /// The name the module goes by here.
    alias: Symbol,
    /// True for the two imports that every module has without saying so.
    silent: bool,
}

/// How far the walk is with a module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Color {
    /// Not reached yet.
    White,
    /// On the stack: reaching it again closes a cycle.
    Gray,
    /// Done, with everything it imports.
    Black,
}

/// One module of the stack of the walk, with the import it is at.
#[derive(Clone, Copy)]
struct Frame {
    module: ModuleId,
    next: usize,
}

/// Where `prelude` or `machine` is, once it has been looked for.
#[derive(Clone, Copy)]
enum Silent {
    /// Not looked for yet.
    NotYet,
    /// Looked for, and this is what came out.
    Found(Option<ModuleId>),
}

/// Everything the walk carries: the session it fills and what it knows about
/// the modules it has reached.
struct Loader<'a> {
    files: &'a dyn Files,
    /// The roots, normalized, in the order they are tried.
    roots: Vec<String>,
    session: Session,
    /// The imports of each module, by the index of the module.
    specs: Vec<Vec<Spec>>,
    /// How far the walk is with each module.
    colors: Vec<Color>,
    /// Whether the file of each module had a syntax error.
    syntax_errors: Vec<bool>,
    /// Whether each module was seen on a cycle.
    on_cycle: Vec<bool>,
    /// The module of each identity, so that two paths that lead to one file
    /// give one module.
    by_identity: BTreeMap<String, ModuleId>,
    prelude: Silent,
    machine: Silent,
}

impl<'a> Loader<'a> {
    fn new(files: &'a dyn Files) -> Self {
        Loader {
            files,
            roots: Vec::new(),
            session: Session::new(),
            specs: Vec::new(),
            colors: Vec::new(),
            syntax_errors: Vec::new(),
            on_cycle: Vec::new(),
            by_identity: BTreeMap::new(),
            prelude: Silent::NotYet,
            machine: Silent::NotYet,
        }
    }

    /// Works out the roots and the files of the command line: the `--root`
    /// directories first, then the directory of each file argument and each
    /// directory argument itself, doubles dropped. The files come out in the
    /// order of `m0.md` section 6.2, sorted by their printed path.
    fn take_inputs(&mut self, roots: &[String], inputs: &[String]) -> Vec<String> {
        for root in roots {
            add_root(&mut self.roots, normalize(root));
        }
        let mut found = Vec::new();
        for arg in inputs {
            let base = normalize(arg);
            match self.files.list(&base) {
                Some(below) => {
                    add_root(&mut self.roots, base.clone());
                    for name in below {
                        found.push(join(&base, &name));
                    }
                }
                None => {
                    add_root(&mut self.roots, parent(&base));
                    found.push(base);
                }
            }
        }
        found.sort_by(|left, right| left.as_bytes().cmp(right.as_bytes()));
        found.dedup();
        found
    }

    /// The module of a file of the command line: the one it was reached by
    /// already, or a new one named by its path below the first root that has
    /// it. A file that cannot be read gives one entry of `input_errors`.
    fn input_module(&mut self, path: &str) -> Option<ModuleId> {
        if let Some(id) = self.known(path) {
            return Some(id);
        }
        let text = match self.files.read(path) {
            Ok(text) => text,
            Err(error) => {
                self.session.input_errors.push(InputError {
                    path: path.to_string(),
                    reason: error.reason(),
                });
                return None;
            }
        };
        let name = module_name(&self.roots, path);
        Some(self.add_module(name, path, text))
    }

    /// The module that was read from `path` already, if there is one. Two
    /// paths with the same identity are one module.
    fn known(&self, path: &str) -> Option<ModuleId> {
        let identity = self.files.identity(path)?;
        self.by_identity.get(&identity).copied()
    }

    /// Reads a file into the session: it parses it, keeps its diagnostics, and
    /// works out what it imports. Nothing is resolved yet.
    fn add_module(&mut self, name: String, path: &str, text: String) -> ModuleId {
        let file = self.session.sources.add(path.to_string(), text);
        let (ast, diags) = parse(
            file,
            self.session.sources.text(file),
            &mut self.session.interner,
        );
        let broken = !diags.is_empty();
        self.session.diagnostics.extend(diags);

        let index = u32::try_from(self.session.modules.len()).unwrap_or(u32::MAX);
        let id = ModuleId::new(index);
        let alias = self.session.interner.intern(last_name(&name));
        let specs = specs_of(&name, &ast, &mut self.session.interner);
        let imports = specs
            .iter()
            .map(|spec| Import {
                stmt: spec.stmt,
                alias: spec.alias,
                module: spec.name.clone(),
                target: None,
            })
            .collect();

        self.session.modules.push(Module {
            id,
            name: name.clone(),
            alias,
            file,
            ast,
            state: if broken {
                ModuleState::SyntaxErrors
            } else {
                ModuleState::Ok
            },
            imports,
        });
        self.specs.push(specs);
        self.colors.push(Color::White);
        self.syntax_errors.push(broken);
        self.on_cycle.push(false);
        if let Some(identity) = self.files.identity(path) {
            self.by_identity.entry(identity).or_insert(id);
        }
        self.session.by_file.insert(file, id);
        self.session.by_name.entry(name).or_insert(id);
        id
    }

    /// Walks a module and everything it imports, depth first, and reports the
    /// cycle of each import that closes one. The stack is held here and not in
    /// the call stack, so that a chain of imports of any length is read.
    fn visit(&mut self, start: ModuleId) {
        if self.color(start) != Color::White {
            return;
        }
        self.set_color(start, Color::Gray);
        let mut stack = vec![Frame {
            module: start,
            next: 0,
        }];
        while let Some(frame) = stack.last().copied() {
            let count = self
                .specs
                .get(frame.module.index() as usize)
                .map_or(0, Vec::len);
            if frame.next >= count {
                self.set_color(frame.module, Color::Black);
                stack.pop();
                continue;
            }
            if let Some(last) = stack.last_mut() {
                last.next += 1;
            }
            let target = self.resolve(frame.module, frame.next);
            self.set_target(frame.module, frame.next, target);
            let Some(target) = target else {
                continue;
            };
            match self.color(target) {
                Color::Gray => self.report_cycle(&stack, target),
                Color::White => {
                    self.set_color(target, Color::Gray);
                    stack.push(Frame {
                        module: target,
                        next: 0,
                    });
                }
                Color::Black => {}
            }
        }
    }

    /// Finds the module one import names, reading its file if this is the
    /// first time it is needed, and reports LUS1002 when no root has it.
    fn resolve(&mut self, module: ModuleId, at: usize) -> Option<ModuleId> {
        let spec = self
            .specs
            .get(module.index() as usize)
            .and_then(|specs| specs.get(at))
            .cloned()?;
        if spec.silent {
            return self.silent_target(&spec.name);
        }
        match self.find(&spec.name) {
            Ok(id) => Some(id),
            Err(tried) => {
                let loc = self.path_loc(module, spec.stmt);
                self.report_not_found(loc, &spec.name, tried);
                None
            }
        }
    }

    /// Where `prelude` or `machine` is. Every module imports both without
    /// saying so, so a missing one is reported once for the whole run, at the
    /// start of the first file that was read.
    fn silent_target(&mut self, name: &str) -> Option<ModuleId> {
        let cached = if name == PRELUDE {
            self.prelude
        } else {
            self.machine
        };
        if let Silent::Found(found) = cached {
            return found;
        }
        let found = match self.find(name) {
            Ok(id) => Some(id),
            Err(tried) => {
                let loc = Loc::new(FileId::new(0), Span::empty(0));
                self.report_not_found(loc, name, tried);
                None
            }
        };
        if name == PRELUDE {
            self.prelude = Silent::Found(found);
        } else {
            self.machine = Silent::Found(found);
        }
        found
    }

    /// The module of that name: the file `ROOT/a/b/c.lus` in the first root
    /// that has it. It gives back the paths it tried when it found none, and
    /// a file that is there and cannot be read ends the search with its
    /// reason as one more entry.
    fn find(&mut self, name: &str) -> Result<ModuleId, Vec<String>> {
        let relative = format!("{}.lus", name.replace('.', "/"));
        let mut tried = Vec::new();
        for index in 0..self.roots.len() {
            let root = self.roots.get(index).cloned().unwrap_or_default();
            let path = join(&root, &relative);
            if let Some(id) = self.known(&path) {
                return Ok(id);
            }
            match self.files.read(&path) {
                Ok(text) => return Ok(self.add_module(name.to_string(), &path, text)),
                Err(ReadError::NotFound) => tried.push(path),
                Err(error) => {
                    // The root has the file; it just cannot be read. A later
                    // root must not answer for a name this one holds.
                    tried.push(path);
                    tried.push(error.reason());
                    return Err(tried);
                }
            }
        }
        Err(tried)
    }

    /// Reports LUS1002 with the module and every path that was tried, in root
    /// order.
    fn report_not_found(&mut self, loc: Loc, name: &str, tried: Vec<String>) {
        let relative = format!("{}.lus", name.replace('.', "/"));
        let diag = Diagnostic::new(MODULE_NOT_FOUND, loc, format!("no root has `{relative}`"))
            .with_data("module", Data::str(name))
            .with_data(
                "tried",
                Data::List(tried.into_iter().map(Data::Str).collect()),
            );
        self.session.report(diag);
    }

    /// Reports LUS1003 at the import that closes the cycle, with the names
    /// along it, and marks every module of the cycle.
    fn report_cycle(&mut self, stack: &[Frame], target: ModuleId) {
        let Some(frame) = stack.last().copied() else {
            return;
        };
        let start = stack
            .iter()
            .position(|held| held.module == target)
            .unwrap_or(0);
        let mut cycle = Vec::new();
        for held in stack.iter().skip(start) {
            if let Some(slot) = self.on_cycle.get_mut(held.module.index() as usize) {
                *slot = true;
            }
            cycle.push(self.session.name_of(held.module).to_string());
        }
        cycle.push(self.session.name_of(target).to_string());

        let here = self.session.name_of(frame.module).to_string();
        let there = self.session.name_of(target).to_string();
        let message = if frame.module == target {
            format!("`{here}` imports itself")
        } else {
            format!("`{here}` imports `{there}`, which reaches it again")
        };
        let stmt = self
            .specs
            .get(frame.module.index() as usize)
            .and_then(|specs| specs.get(frame.next.saturating_sub(1)))
            .and_then(|spec| spec.stmt);
        let loc = self.stmt_loc(frame.module, stmt);
        let diag = Diagnostic::new(IMPORT_CYCLE, loc, message).with_data(
            "cycle",
            Data::List(cycle.into_iter().map(Data::Str).collect()),
        );
        self.session.report(diag);
    }

    /// Where the module path of an import is written. A silent import has no
    /// statement, so it points at the start of the file.
    fn path_loc(&self, module: ModuleId, stmt: Option<StmtId>) -> Loc {
        let Some(found) = self.session.module(module) else {
            return Loc::new(FileId::new(0), Span::empty(0));
        };
        let span = stmt
            .and_then(|stmt| match found.ast.stmt(stmt) {
                Stmt::Import { module, .. } => {
                    let parts = found.ast.idents(*module);
                    let first = parts.first()?.span;
                    Some(parts.last().map_or(first, |last| first.join(last.span)))
                }
                _ => None,
            })
            .unwrap_or(Span::empty(0));
        Loc::new(found.file, span)
    }

    /// Where the whole `import` statement is written.
    fn stmt_loc(&self, module: ModuleId, stmt: Option<StmtId>) -> Loc {
        let Some(found) = self.session.module(module) else {
            return Loc::new(FileId::new(0), Span::empty(0));
        };
        let span = stmt.map_or(Span::empty(0), |stmt| found.ast.stmt_span(stmt));
        Loc::new(found.file, span)
    }

    fn color(&self, module: ModuleId) -> Color {
        self.colors
            .get(module.index() as usize)
            .copied()
            .unwrap_or(Color::Black)
    }

    fn set_color(&mut self, module: ModuleId, color: Color) {
        if let Some(slot) = self.colors.get_mut(module.index() as usize) {
            *slot = color;
        }
    }

    fn set_target(&mut self, module: ModuleId, at: usize, target: Option<ModuleId>) {
        if let Some(import) = self
            .session
            .modules
            .get_mut(module.index() as usize)
            .and_then(|found| found.imports.get_mut(at))
        {
            import.target = target;
        }
    }

    /// Works out which modules are not checked, puts the modules in order and
    /// the errors with them.
    fn finish(mut self) -> Session {
        self.set_states();
        let order = self.order();
        self.session.reorder(&order);
        self.session.sort_diagnostics();
        self.session
    }

    /// A module is not checked when its file has a syntax error, when it is on
    /// a cycle, or when it imports a module that is not found or is itself not
    /// checked. The last rule spreads, so it is a fixed point.
    fn set_states(&mut self) {
        let count = self.session.modules.len();
        let mut bad = vec![false; count];
        for (at, module) in self.session.modules.iter().enumerate() {
            let seeded = self.syntax_errors.get(at).copied().unwrap_or(false)
                || self.on_cycle.get(at).copied().unwrap_or(false)
                || module.imports.iter().any(|import| import.target.is_none());
            if let Some(slot) = bad.get_mut(at) {
                *slot = seeded;
            }
        }
        // Every module on a cycle imports one that the walk marked, so the
        // spreading reaches all of them.
        let mut again = true;
        while again {
            again = false;
            for (at, module) in self.session.modules.iter().enumerate() {
                if bad.get(at).copied().unwrap_or(false) {
                    continue;
                }
                let reached = module.imports.iter().any(|import| {
                    import.target.is_some_and(|target| {
                        bad.get(target.index() as usize).copied() == Some(true)
                    })
                });
                if reached {
                    if let Some(slot) = bad.get_mut(at) {
                        *slot = true;
                    }
                    again = true;
                }
            }
        }

        let mut states = Vec::with_capacity(count);
        for (at, module) in self.session.modules.iter().enumerate() {
            if self.syntax_errors.get(at).copied().unwrap_or(false) {
                states.push(ModuleState::SyntaxErrors);
                continue;
            }
            if !bad.get(at).copied().unwrap_or(false) {
                states.push(ModuleState::Ok);
                continue;
            }
            let because = module
                .imports
                .iter()
                .find_map(|import| match import.target {
                    None => Some(Because::NotFound(import.module.clone())),
                    Some(target) if bad.get(target.index() as usize).copied() == Some(true) => {
                        Some(Because::Module(target))
                    }
                    Some(_) => None,
                });
            // A module is bad for one of its imports or for its own file, so
            // there is always one to name.
            states.push(match because {
                Some(because) => ModuleState::NotChecked { because },
                None => ModuleState::Ok,
            });
        }
        for (module, state) in self.session.modules.iter_mut().zip(states) {
            module.state = state;
        }
    }

    /// The order of `lang.md` section 10: a module comes after every module it
    /// imports, and among the ones that are ready the smallest printed path
    /// comes first. The ones that are left over reach a cycle, and come last
    /// by path.
    fn order(&self) -> Vec<ModuleId> {
        let count = self.session.modules.len();
        let mut users: Vec<Vec<usize>> = vec![Vec::new(); count];
        let mut pending: Vec<usize> = vec![0; count];
        for (at, module) in self.session.modules.iter().enumerate() {
            let mut seen = BTreeSet::new();
            for import in &module.imports {
                let Some(target) = import.target else {
                    continue;
                };
                let target = target.index() as usize;
                if !seen.insert(target) {
                    continue;
                }
                if let Some(list) = users.get_mut(target) {
                    list.push(at);
                }
                if let Some(count) = pending.get_mut(at) {
                    *count += 1;
                }
            }
        }

        // The printed path of each module, which is what ties are read by.
        let paths: Vec<&str> = self
            .session
            .modules
            .iter()
            .map(|module| self.session.sources.path(module.file))
            .collect();
        let path_of = |at: usize| paths.get(at).copied().unwrap_or("");
        let mut ready: BTreeSet<(&str, usize)> = BTreeSet::new();
        for at in 0..count {
            if pending.get(at).copied() == Some(0) {
                ready.insert((path_of(at), at));
            }
        }
        let mut done = vec![false; count];
        let mut order = Vec::with_capacity(count);
        while let Some((_, at)) = ready.pop_first() {
            if let Some(slot) = done.get_mut(at) {
                *slot = true;
            }
            order.push(at);
            let reached = users.get(at).cloned().unwrap_or_default();
            for user in reached {
                let Some(count) = pending.get_mut(user) else {
                    continue;
                };
                *count = count.saturating_sub(1);
                if *count == 0 {
                    ready.insert((path_of(user), user));
                }
            }
        }
        let mut left: Vec<usize> = (0..count)
            .filter(|at| done.get(*at).copied() != Some(true))
            .collect();
        left.sort_by(|left, right| (path_of(*left), *left).cmp(&(path_of(*right), *right)));
        order.extend(left);
        order
            .into_iter()
            .map(|at| ModuleId::new(u32::try_from(at).unwrap_or(u32::MAX)))
            .collect()
    }
}

/// What a module imports: the two silent ones, and then every `import` of the
/// file in source order. `prelude` imports nothing and `machine` imports
/// `prelude` only.
fn specs_of(name: &str, ast: &Ast, interner: &mut Interner) -> Vec<Spec> {
    let mut specs = Vec::new();
    if name != PRELUDE {
        specs.push(silent(PRELUDE, interner));
        if name != MACHINE {
            specs.push(silent(MACHINE, interner));
        }
    }
    for id in ast.stmt_list(ast.top) {
        // An `import` after a definition is an error of the parser, LUS0006,
        // and is still an import of the module.
        let Stmt::Import { module, .. } = ast.stmt(*id) else {
            continue;
        };
        let parts = ast.idents(*module);
        let Some(last) = parts.last() else {
            continue;
        };
        let mut written = String::new();
        for part in parts {
            if !written.is_empty() {
                written.push('.');
            }
            written.push_str(interner.get(part.sym));
        }
        specs.push(Spec {
            name: written,
            stmt: Some(*id),
            alias: last.sym,
            silent: false,
        });
    }
    specs
}

/// One of the two imports that a module has without saying so.
fn silent(name: &str, interner: &mut Interner) -> Spec {
    Spec {
        name: name.to_string(),
        stmt: None,
        alias: interner.intern(name),
        silent: true,
    }
}

/// Adds a root, if it is not one already. The first spelling of a root is the
/// one that is kept, and it is the one a path below it is printed with.
fn add_root(roots: &mut Vec<String>, root: String) {
    if !roots.contains(&root) {
        roots.push(root);
    }
}

/// The path as the run prints it: no trailing `/`, no leading `./`, and the
/// empty text for the directory that holds everything. It is what
/// `m0.md` section 6.2 says a path argument prints as.
fn normalize(path: &str) -> String {
    let mut base = path;
    // A trailing separator names the same directory. The root is only a
    // separator, so it keeps it.
    while base.len() > 1 && base.ends_with('/') {
        base = base.get(..base.len() - 1).unwrap_or(base);
    }
    while let Some(rest) = base.strip_prefix("./") {
        base = rest;
    }
    if base == "." {
        base = "";
    }
    base.to_string()
}

/// The directory that holds a file, as a root: the empty text when the path
/// has no directory in it.
fn parent(path: &str) -> String {
    match path.rfind('/') {
        Some(0) => "/".to_string(),
        Some(at) => path.get(..at).unwrap_or("").to_string(),
        None => String::new(),
    }
}

/// A path below a root, written the way the run prints it.
fn join(root: &str, below: &str) -> String {
    if root.is_empty() {
        below.to_string()
    } else if root.ends_with('/') {
        format!("{root}{below}")
    } else {
        format!("{root}/{below}")
    }
}

/// The module a file of the command line is: its path below the first root
/// that has it, without `.lus`, with `.` for `/`.
fn module_name(roots: &[String], path: &str) -> String {
    for root in roots {
        let below = if root.is_empty() {
            Some(path)
        } else if root == "/" {
            path.strip_prefix('/')
        } else {
            path.strip_prefix(root.as_str())
                .and_then(|rest| rest.strip_prefix('/'))
        };
        if let Some(below) = below {
            return as_module(below);
        }
    }
    // No root has it, which the caller does not let happen: the directory of
    // a file argument is a root of its own.
    as_module(path.rsplit('/').next().unwrap_or(path))
}

/// A path below a root as a module name.
fn as_module(below: &str) -> String {
    below
        .strip_suffix(".lus")
        .unwrap_or(below)
        .replace('/', ".")
}

/// The last name of a module path, which is what an import binds.
fn last_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn roots(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| (*name).to_string()).collect()
    }

    #[test]
    fn normalize_drops_what_names_the_same_place() {
        assert_eq!(normalize("examples/"), "examples");
        assert_eq!(normalize("examples///"), "examples");
        assert_eq!(normalize("./examples"), "examples");
        assert_eq!(normalize("././examples"), "examples");
        assert_eq!(normalize("."), "");
        assert_eq!(normalize("./"), "");
        assert_eq!(normalize("/"), "/");
        assert_eq!(normalize("../examples"), "../examples");
    }

    #[test]
    fn the_parent_of_a_file_is_its_directory() {
        assert_eq!(parent("examples/hello.lus"), "examples");
        assert_eq!(parent("a/b/c.lus"), "a/b");
        assert_eq!(parent("hello.lus"), "");
        assert_eq!(parent("/hello.lus"), "/");
    }

    #[test]
    fn a_path_below_a_root_keeps_one_separator() {
        assert_eq!(join("examples", "vec.lus"), "examples/vec.lus");
        assert_eq!(join("", "vec.lus"), "vec.lus");
        assert_eq!(join("/", "vec.lus"), "/vec.lus");
        assert_eq!(join("a/b", "c/d.lus"), "a/b/c/d.lus");
    }

    #[test]
    fn a_module_is_its_path_below_the_first_root_that_has_it() {
        let roots = roots(&["examples", "comparison"]);
        assert_eq!(module_name(&roots, "examples/vec.lus"), "vec");
        assert_eq!(module_name(&roots, "examples/std/vec.lus"), "std.vec");
        assert_eq!(
            module_name(&roots, "comparison/binary_search.lus"),
            "binary_search"
        );
    }

    #[test]
    fn a_root_that_only_begins_the_path_does_not_have_it() {
        // `ex` is not the root of `example/a.lus`, so the next root answers.
        let roots = roots(&["ex", "example"]);
        assert_eq!(module_name(&roots, "example/a.lus"), "a");
    }

    #[test]
    fn the_directory_that_holds_everything_is_a_root() {
        assert_eq!(module_name(&roots(&[""]), "a/b.lus"), "a.b");
        assert_eq!(module_name(&roots(&["/"]), "/a/b.lus"), "a.b");
    }

    #[test]
    fn a_file_that_no_root_has_is_its_own_name() {
        assert_eq!(module_name(&roots(&["other"]), "a/b.lus"), "b");
    }

    #[test]
    fn the_alias_is_the_last_name_of_the_path() {
        assert_eq!(last_name("std.vec"), "vec");
        assert_eq!(last_name("vec"), "vec");
        assert_eq!(last_name(""), "");
    }

    #[test]
    fn a_root_is_kept_once_and_in_the_order_it_came() {
        let mut found = Vec::new();
        add_root(&mut found, "one".to_string());
        add_root(&mut found, "two".to_string());
        add_root(&mut found, "one".to_string());
        assert_eq!(found, roots(&["one", "two"]));
    }
}
