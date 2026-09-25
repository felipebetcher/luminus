//! `load`: it finds the modules of a run, reads them, orders them, and reports
//! the two errors of the graph, LUS1002 and LUS1003.
//!
//! It is `lang.md` 2.2 and 2.9 read as an algorithm. A root has a name, and a
//! module is reached by a path whose head is the name of a root: `std.vec`
//! is the file `vec.lus` of the root `std`. The walk is depth first: a file is
//! read when it is first needed, the modules a file reaches in source order,
//! the two silent ones first. A module that is reached again while it is still
//! on the stack closes a cycle.

use std::collections::{BTreeMap, BTreeSet};

use lus_diag::codes::{IMPORT_CYCLE, MODULE_NOT_FOUND};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{FileId, Loc, Span};
use lus_syntax::ast::{Ast, Expr, ExprId, NodeId, StmtId};
use lus_syntax::intern::{Interner, Symbol};
use lus_syntax::parser::parse;

use crate::files::{Files, ReadError};
use crate::session::{Because, Import, InputError, Module, ModuleId, ModuleState, Session};

/// The module that every other module imports without saying so, and that
/// imports nothing itself.
const PRELUDE: &str = "std.prelude";
/// The module that every other module imports without saying so, and that
/// imports `std.prelude` only.
const MACHINE: &str = "std.machine";

/// Reads the modules of a run and gives the session: every module in the order
/// of `lang.md` section 8, with its tree, its imports and its state, and the
/// errors of the graph.
///
/// `roots` are the `--root` names and directories, in the order they were
/// given, and `inputs` the paths of the command line: a file, or a directory
/// that stands for every `*.lus` file under it.
pub fn load(files: &dyn Files, roots: &[(String, String)], inputs: &[String]) -> Session {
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
    /// The module it names, as it is written, and the one reported when no
    /// root has it.
    name: String,
    /// The modules the path may name, the longest first: `std.vec.push` may
    /// be the module `std.vec.push` or the name `push` of `std.vec`.
    candidates: Vec<String>,
    /// The top-level statement the path is written in, or `None` for the
    /// silent `prelude` and `machine`.
    stmt: Option<StmtId>,
    /// Where the path is written.
    span: Option<Span>,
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

/// One directory a module is looked for in, in both forms a path comes in.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Root {
    /// The name the root goes by, which is the head of every path into it.
    name: String,
    /// The root as it was given, which a file found below it is printed with.
    given: String,
    /// The root made plain, which a path is compared with.
    plain: String,
    /// What the file system calls the directory, when it can say: a file is
    /// under the root when its own identity is below this one, however either
    /// was spelled.
    identity: Option<String>,
}

/// Everything the walk carries: the session it fills and what it knows about
/// the modules it has reached.
struct Loader<'a> {
    files: &'a dyn Files,
    /// The roots, in the order they are tried.
    roots: Vec<Root>,
    session: Session,
    /// The imports of each module, by the index of the module.
    specs: Vec<Vec<Spec>>,
    /// How far the walk is with each module.
    colors: Vec<Color>,
    /// Whether the file of each module had a syntax error.
    syntax_errors: Vec<bool>,
    /// Whether each module was seen on a cycle.
    on_cycle: Vec<bool>,
    /// For each import of each module, whether it leads to no file and so is
    /// no edge of the graph.
    dropped: Vec<Vec<bool>>,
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
            dropped: Vec::new(),
            by_identity: BTreeMap::new(),
            prelude: Silent::NotYet,
            machine: Silent::NotYet,
        }
    }

    /// Works out the roots and the files of the command line: the `--root`
    /// directories, each with its name, doubles dropped. A file or a directory
    /// of the command line is no root. The files come out sorted by their
    /// printed path.
    fn take_inputs(&mut self, roots: &[(String, String)], inputs: &[String]) -> Vec<String> {
        for (name, root) in roots {
            let given = printed(root);
            let identity = self.files.identity(&given);
            add_root(&mut self.roots, name.clone(), given, identity);
        }
        let mut found = Vec::new();
        for arg in inputs {
            let base = printed(arg);
            match self.files.list(&base) {
                Some(below) => {
                    for name in below {
                        found.push(join(&base, &name));
                    }
                }
                None => found.push(base),
            }
        }
        found.sort_by(|left, right| left.as_bytes().cmp(right.as_bytes()));
        found.dedup();
        found
    }

    /// The module of a file of the command line: the one it was reached by
    /// already, or a new one named by its path below the root that holds it
    /// most closely. A file that cannot be read gives one entry of
    /// `input_errors`.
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
        let identity = self.files.identity(path);
        let name = module_name(&self.roots, path, identity.as_deref());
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
        let root_names: Vec<String> = self.roots.iter().map(|root| root.name.clone()).collect();
        let specs = specs_of(&name, &ast, &root_names, &mut self.session.interner);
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
        self.dropped.push(vec![false; specs.len()]);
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
        for candidate in &spec.candidates {
            if let Some(id) = self.probe(candidate) {
                self.set_module_name(module, at, candidate);
                return Some(id);
            }
        }
        match self.find(&spec.name) {
            Ok(id) => Some(id),
            // A path whose head is a root name and that leads to no file may
            // be a field path on a definition or a local of that name, which
            // hides the root (`lang.md` 2.9). The graph adds no edge for it,
            // and the elaborator reads it as it reads any other path.
            Err(tried) if tried.len() <= 1 => {
                self.drop_import(module, at);
                None
            }
            Err(tried) => {
                let loc = self.path_loc(module, spec.span);
                self.report_not_found(loc, &spec.name, tried);
                None
            }
        }
    }

    /// Marks an import as no edge of the graph. It is taken out of the module
    /// when the walk is over, so that the imports and the paths the walk reads
    /// keep one index while it runs.
    fn drop_import(&mut self, module: ModuleId, at: usize) {
        if let Some(slot) = self
            .dropped
            .get_mut(module.index() as usize)
            .and_then(|dropped| dropped.get_mut(at))
        {
            *slot = true;
        }
    }

    /// Takes out of every module the imports that are no edge of the graph.
    fn remove_dropped(&mut self) {
        for (module, dropped) in self.session.modules.iter_mut().zip(&self.dropped) {
            let mut flags = dropped.iter();
            module
                .imports
                .retain(|_| !flags.next().copied().unwrap_or(false));
        }
    }

    /// The module of that name when its file is there and can be read, and
    /// `None` otherwise, with nothing reported: a path tries its longer
    /// readings first, and only the one [`Loader::find`] makes is an error.
    fn probe(&mut self, name: &str) -> Option<ModuleId> {
        let path = self.path_of(name)?;
        if let Some(id) = self.known(&path) {
            return Some(id);
        }
        let text = self.files.read(&path).ok()?;
        Some(self.add_module(name.to_string(), &path, text))
    }

    /// The file a module name stands for: `ROOT/a/b.lus` for `root.a.b`,
    /// where `ROOT` is the directory of the root of that name.
    fn path_of(&self, name: &str) -> Option<String> {
        let (head, rest) = name.split_once('.')?;
        let root = self.roots.iter().find(|root| root.name == head)?;
        Some(join(
            &root.given,
            &format!("{}.lus", rest.replace('.', "/")),
        ))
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

    /// The module of that name: the file `ROOT/b/c.lus` of the root named
    /// `a` for `a.b.c`. It gives back the path it tried when there is no such
    /// file, and a file that is there and cannot be read gives its reason as
    /// one more entry. A name whose head is no root has no path to try.
    fn find(&mut self, name: &str) -> Result<ModuleId, Vec<String>> {
        let Some(path) = self.path_of(name) else {
            return Err(Vec::new());
        };
        if let Some(id) = self.known(&path) {
            return Ok(id);
        }
        match self.files.read(&path) {
            Ok(text) => Ok(self.add_module(name.to_string(), &path, text)),
            Err(ReadError::NotFound) => Err(vec![path]),
            Err(error) => Err(vec![path, error.reason()]),
        }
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

    /// Where the path that reaches a module is written. A silent import has
    /// no path, so it points at the start of the file.
    fn path_loc(&self, module: ModuleId, span: Option<Span>) -> Loc {
        let Some(found) = self.session.module(module) else {
            return Loc::new(FileId::new(0), Span::empty(0));
        };
        Loc::new(found.file, span.unwrap_or(Span::empty(0)))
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

    /// Records which of the readings of a path named the module, so that the
    /// checker finds the module by the path that is written.
    fn set_module_name(&mut self, module: ModuleId, at: usize, name: &str) {
        if let Some(import) = self
            .session
            .modules
            .get_mut(module.index() as usize)
            .and_then(|found| found.imports.get_mut(at))
        {
            import.module = name.to_string();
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
        self.remove_dropped();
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

    /// The order of `lang.md` section 8: a module comes after every module it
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

/// What a module may import: the two silent ones, and then every path of the
/// file whose head is a root name, in source order and once each. The walk
/// keeps a path only when it reaches a file, since a name of the file may
/// hide the root. `std.prelude` imports nothing and `std.machine` imports
/// `std.prelude` only.
fn specs_of(name: &str, ast: &Ast, roots: &[String], interner: &mut Interner) -> Vec<Spec> {
    let mut specs = Vec::new();
    if name != PRELUDE {
        specs.push(silent(PRELUDE, interner));
        if name != MACHINE {
            specs.push(silent(MACHINE, interner));
        }
    }
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for stmt in ast.stmt_list(ast.top) {
        for (parts, span) in paths_of(ast, *stmt, roots, interner) {
            let written = parts.join(".");
            if !seen.insert(written.clone()) {
                continue;
            }
            // The last name of a path of three names or more may be a name of
            // the module before it, and is the one left out when no root has
            // the whole path.
            let reported = if parts.len() > 2 {
                parts.get(..parts.len() - 1).unwrap_or(&parts).join(".")
            } else {
                written.clone()
            };
            let candidates = (2..=parts.len())
                .rev()
                .filter_map(|len| parts.get(..len).map(|some| some.join(".")))
                .collect();
            specs.push(Spec {
                alias: interner.intern(&written),
                name: reported,
                candidates,
                stmt: Some(*stmt),
                span: Some(span),
                silent: false,
            });
        }
    }
    specs
}

/// Every path of one top-level statement whose head is the name of a root,
/// as its names and where it is written, in source order. A path is taken
/// whole: `std.vec.push` gives one entry and not a second for `std.vec`.
fn paths_of(
    ast: &Ast,
    stmt: StmtId,
    roots: &[String],
    interner: &Interner,
) -> Vec<(Vec<String>, Span)> {
    let mut found = Vec::new();
    let mut stack = vec![NodeId::Stmt(stmt)];
    while let Some(node) = stack.pop() {
        if let NodeId::Expr(expr) = node
            && let Some(parts) = path_names(ast, expr, interner)
        {
            if parts.first().is_some_and(|head| roots.contains(head)) && parts.len() > 1 {
                found.push((parts, ast.expr_span(expr)));
            }
            continue;
        }
        let children: Vec<NodeId> = ast.children(node).collect();
        stack.extend(children.into_iter().rev());
    }
    found
}

/// The names of a path of names only, `a.b.c`, or `None` for any other
/// expression.
fn path_names(ast: &Ast, expr: ExprId, interner: &Interner) -> Option<Vec<String>> {
    let mut parts = Vec::new();
    let mut at = expr;
    loop {
        match *ast.expr(at) {
            Expr::Path { base, field } => {
                parts.push(interner.get(field.sym).to_string());
                at = base;
            }
            Expr::Name(head) if !parts.is_empty() => {
                parts.push(interner.get(head.sym).to_string());
                parts.reverse();
                return Some(parts);
            }
            _ => return None,
        }
    }
}

/// One of the two imports that a module has without saying so.
fn silent(name: &str, interner: &mut Interner) -> Spec {
    Spec {
        name: name.to_string(),
        candidates: Vec::new(),
        stmt: None,
        span: None,
        alias: interner.intern(name),
        silent: true,
    }
}

/// Adds a root, if a root of the same plain form is not there already. The
/// first spelling is the one that is kept, and it is the one a path below it
/// is printed with.
fn add_root(roots: &mut Vec<Root>, name: String, given: String, identity: Option<String>) {
    let root = Root {
        name,
        plain: plain(&given),
        given,
        identity,
    };
    if !roots.iter().any(|found| found.plain == root.plain) {
        roots.push(root);
    }
}

/// A path holds two forms, and each has its function. [`printed`] makes the
/// one a run shows, which is the path as it was given. [`plain`] makes the one
/// a path is named and compared by.
///
/// The path as the run prints it: the argument as it was given, with a
/// leading `./` and a trailing `/` dropped. Everything else stays, `..` and
/// `//` included.
fn printed(path: &str) -> String {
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

/// The path made plain, by the text alone: `//` is `/`, a `.` part is dropped,
/// and `dir/..` is dropped. The directory that holds everything is the empty
/// text. A leading `..` stays, because no text can say what it leads to.
///
/// It is the form a path is named and compared by, and never the form a run
/// prints; that is [`printed`]. `lus_testkit::memory_files` has the same rule,
/// so that a file in memory answers as one on a disk. The text alone is
/// enough here because the file system is asked afterwards, and because a
/// link that a `..` walks back through is rare and gives a name, not a wrong
/// file: what a path leads to is `identity`'s answer, not this one.
fn plain(path: &str) -> String {
    let rooted = path.starts_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            // `//` and `/./` name the place they are in.
            "" | "." => {}
            ".." => match parts.last() {
                Some(last) if *last != ".." => {
                    parts.pop();
                }
                // The directory that holds everything holds itself.
                None if rooted => {}
                _ => parts.push(".."),
            },
            name => parts.push(name),
        }
    }
    let joined = parts.join("/");
    if rooted { format!("/{joined}") } else { joined }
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

/// The module a file of the command line is: the name of the root that holds
/// it most closely, then its path below that root, without `.lus`, with `.`
/// for `/`.
///
/// The closest root and not the first, so that a file under two roots is one
/// module whatever order the roots came in. A file that no root holds is
/// named by its own name, and no path of another file reaches it.
///
/// A root holds a file when its plain path begins the file's, or when its
/// identity begins the file's `identity`: `--root std=/abs/std` holds the
/// argument `std/vec.lus` when the run is in `/abs`.
fn module_name(roots: &[Root], path: &str, identity: Option<&str>) -> String {
    let path = plain(path);
    let mut closest: Option<(&str, &str)> = None;
    for root in roots {
        let by_text = below_root(&root.plain, &path);
        let by_identity = root
            .identity
            .as_deref()
            .zip(identity)
            .and_then(|(root, file)| below_root(root, file));
        for below in [by_text, by_identity].into_iter().flatten() {
            // The longest root leaves the shortest path below it.
            if closest.is_none_or(|(_, found)| below.len() < found.len()) {
                closest = Some((root.name.as_str(), below));
            }
        }
    }
    match closest {
        Some((root, below)) => format!("{root}.{}", as_module(below)),
        None => as_module(path.rsplit('/').next().unwrap_or(&path)),
    }
}

/// The part of a plain path below a plain root, or `None` when the root does
/// not hold it.
fn below_root<'a>(root: &str, path: &'a str) -> Option<&'a str> {
    if root.is_empty() {
        // The directory that holds everything holds every path but one that
        // starts at the root of the file system.
        return if path.starts_with('/') {
            None
        } else {
            Some(path)
        };
    }
    if root == "/" {
        return path.strip_prefix('/');
    }
    path.strip_prefix(root)?.strip_prefix('/')
}

/// A plain path below a root as a module name.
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

    fn roots(names: &[(&str, &str)]) -> Vec<Root> {
        let mut found = Vec::new();
        for (name, dir) in names {
            add_root(&mut found, (*name).to_string(), (*dir).to_string(), None);
        }
        found
    }

    fn given(roots: &[Root]) -> Vec<&str> {
        roots.iter().map(|root| root.given.as_str()).collect()
    }

    #[test]
    fn printed_keeps_the_path_as_it_was_given() {
        assert_eq!(printed("std/"), "std");
        assert_eq!(printed("std///"), "std");
        assert_eq!(printed("./std"), "std");
        assert_eq!(printed("././std"), "std");
        assert_eq!(printed("."), "");
        assert_eq!(printed("./"), "");
        assert_eq!(printed("/"), "/");
        assert_eq!(printed("../std"), "../std");
        // The two forms part here: the printed one shows the path as it was
        // reached, whatever is in the middle of it.
        assert_eq!(printed("a//b.lus"), "a//b.lus");
        assert_eq!(printed("a/../b.lus"), "a/../b.lus");
    }

    #[test]
    fn plain_drops_what_names_the_same_place() {
        assert_eq!(plain("std/"), "std");
        assert_eq!(plain("./std"), "std");
        assert_eq!(plain("a//b.lus"), "a/b.lus");
        assert_eq!(plain("a/./b.lus"), "a/b.lus");
        assert_eq!(plain("a/../b.lus"), "b.lus");
        assert_eq!(plain("a/b/../../c.lus"), "c.lus");
        assert_eq!(plain("/a/../b.lus"), "/b.lus");
        assert_eq!(plain("."), "");
        assert_eq!(plain("/"), "/");
        // A `..` that leads out of the path has nothing to drop and stays.
        assert_eq!(plain("../std"), "../std");
        assert_eq!(plain("a/../../std"), "../std");
    }

    #[test]
    fn a_path_below_a_root_keeps_one_separator() {
        assert_eq!(join("std", "vec.lus"), "std/vec.lus");
        assert_eq!(join("", "vec.lus"), "vec.lus");
        assert_eq!(join("/", "vec.lus"), "/vec.lus");
        assert_eq!(join("a/b", "c/d.lus"), "a/b/c/d.lus");
    }

    #[test]
    fn a_module_is_its_root_and_its_path_below_the_root() {
        let roots = roots(&[("std", "std"), ("examples", "examples")]);
        assert_eq!(module_name(&roots, "std/vec.lus", None), "std.vec");
        assert_eq!(module_name(&roots, "std/std/vec.lus", None), "std.std.vec");
        assert_eq!(
            module_name(&roots, "examples/binary_search.lus", None),
            "examples.binary_search"
        );
    }

    #[test]
    fn a_module_is_named_by_the_root_that_holds_it_most_closely() {
        let here_first = roots(&[("here", "."), ("std", "std")]);
        assert_eq!(
            module_name(&here_first, "std/prelude.lus", None),
            "std.prelude"
        );
        // The order the roots came in does not change the answer.
        let library_first = roots(&[("std", "std"), ("here", ".")]);
        assert_eq!(
            module_name(&library_first, "std/prelude.lus", None),
            "std.prelude"
        );
        // A file the closest root does not hold keeps the longer name.
        assert_eq!(
            module_name(&here_first, "other/a.lus", None),
            "here.other.a"
        );
    }

    #[test]
    fn a_module_is_named_by_the_plain_path() {
        let src = roots(&[("src", "src/")]);
        assert_eq!(module_name(&src, "src//main.lus", None), "src.main");
        assert_eq!(module_name(&src, "src/./main.lus", None), "src.main");
        assert_eq!(module_name(&src, "src/deep/../main.lus", None), "src.main");
        assert_eq!(
            module_name(&roots(&[("all", "")]), "dir/../x.lus", None),
            "all.x"
        );
    }

    #[test]
    fn a_root_that_only_begins_the_path_does_not_have_it() {
        // `ex` is not the root of `example/a.lus`, so the next root answers.
        let roots = roots(&[("ex", "ex"), ("example", "example")]);
        assert_eq!(module_name(&roots, "example/a.lus", None), "example.a");
    }

    #[test]
    fn the_directory_that_holds_everything_is_a_root() {
        assert_eq!(
            module_name(&roots(&[("all", "")]), "a/b.lus", None),
            "all.a.b"
        );
        assert_eq!(
            module_name(&roots(&[("top", "/")]), "/a/b.lus", None),
            "top.a.b"
        );
        // It holds no path that starts at the root of the file system.
        assert_eq!(
            module_name(&roots(&[("all", ""), ("a", "/a")]), "/a/b.lus", None),
            "a.b"
        );
    }

    #[test]
    fn a_root_holds_a_file_whose_identity_is_below_its_own() {
        // `--root std=/abs/std std/vec.lus` run in `/abs`: the texts share
        // nothing, the identities do.
        let mut found = Vec::new();
        add_root(
            &mut found,
            "std".to_string(),
            "/abs/std".to_string(),
            Some("/abs/std".to_string()),
        );
        assert_eq!(
            module_name(&found, "std/vec.lus", Some("/abs/std/vec.lus")),
            "std.vec"
        );
        assert_eq!(
            module_name(&found, "std/deep/vec.lus", Some("/abs/std/deep/vec.lus")),
            "std.deep.vec"
        );
        // A file whose identity is elsewhere is under no root.
        assert_eq!(
            module_name(&found, "std/vec.lus", Some("/other/std/vec.lus")),
            "vec"
        );
    }

    #[test]
    fn a_file_that_no_root_has_is_its_own_name() {
        assert_eq!(
            module_name(&roots(&[("other", "other")]), "a/b.lus", None),
            "b"
        );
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
        add_root(&mut found, "a".to_string(), "one".to_string(), None);
        add_root(&mut found, "b".to_string(), "two".to_string(), None);
        add_root(&mut found, "c".to_string(), "one".to_string(), None);
        assert_eq!(given(&found), vec!["one", "two"]);
    }

    #[test]
    fn two_spellings_of_one_root_are_one_root() {
        let mut found = Vec::new();
        add_root(&mut found, "a".to_string(), "src".to_string(), None);
        add_root(&mut found, "b".to_string(), "src/".to_string(), None);
        add_root(&mut found, "c".to_string(), "./src".to_string(), None);
        add_root(&mut found, "d".to_string(), "src/deep/..".to_string(), None);
        // The first spelling is the one a file below it is printed with.
        assert_eq!(given(&found), vec!["src"]);
    }
}
