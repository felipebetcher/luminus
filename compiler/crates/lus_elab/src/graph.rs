//! `load`: it finds the modules of a run, reads them, orders them, and reports
//! the two errors of the graph, LUS1002 and LUS1003.
//!
//! It is `lang.md` 2.9 read as an algorithm. A root is a directory with a
//! name, and a path whose head is the name of a root, and that nothing of the
//! file hides where it stands, reaches a file: `std.vec` is the file
//! `vec.lus` of the root `std`, and `std.collections.vec` the file
//! `collections/vec.lus`. Each such path is an edge of the graph. The walk is
//! depth first: a file is read when it is first reached, and the modules a
//! file reaches are taken in source order, the prelude and the machine module
//! first. A module that is reached again while it is still on the stack
//! closes a cycle.

use std::collections::{BTreeMap, BTreeSet};

use lus_diag::codes::{IMPORT_CYCLE, MODULE_NOT_FOUND, ROOTS_CLASH};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{FileId, Loc, Span};
use lus_syntax::ast::{Ast, ExprId, StmtId};
use lus_syntax::intern::{Interner, Symbol};
use lus_syntax::parser::parse;

use crate::files::{Files, ReadError};
use crate::root_paths::{PatternName, root_paths};
use crate::session::{Because, Import, InputError, Module, ModuleId, ModuleState, Session};

/// The root whose `prelude` and `machine` every module has in scope.
const LIBRARY: &str = "std";
/// The module whose `pub` names are in scope bare in every other module, and
/// that reaches nothing itself (`lang.md` 2.9).
const PRELUDE: &str = "std.prelude";
/// The module whose `pub` names are in scope bare in every module but the
/// prelude, and that reaches the prelude only.
const MACHINE: &str = "std.machine";

/// The module the steps of `lang.md` 2.10 are calls of: a file that writes
/// one reaches it, though no path names it.
const MEMORY: &str = "std.memory";

/// Reads the modules of a run and gives the session: every module in the order
/// of `lang.md` section 8, with its tree, the modules it reaches and its
/// state, and the errors of the graph.
///
/// `roots` are the `--root` names and directories, in the order they were
/// given, and `inputs` the paths of the command line: a file, or a directory
/// that stands for every `*.lus` file under it. Two roots of one name, or of
/// one directory, are an error of the command line ([`root_clash`]); here the
/// first of the two is kept.
pub fn load(files: &dyn Files, roots: &[(String, String)], inputs: &[String]) -> Session {
    // A name a pattern on a module binds at the top level hides a root, and
    // whether the pattern binds it is known only once the module it takes
    // names from is read. The graph is read with every such name bound; a
    // name the pattern turns out not to bind, since the pattern or its entry
    // is an error, hides nothing, and the graph is read again without it.
    // Each turn adds a name, so it ends.
    let mut unbound: BTreeSet<Unbound> = BTreeSet::new();
    loop {
        let mut loader = Loader::new(files, &unbound);
        let found = loader.take_inputs(roots, inputs);
        for path in &found {
            if let Some(id) = loader.input_module(path) {
                loader.visit(id);
            }
        }
        let hiding = std::mem::take(&mut loader.hiding);
        let mut session = loader.finish();
        let more: Vec<Unbound> = unbound_names(&mut session, &hiding)
            .into_iter()
            .filter(|name| !unbound.contains(name))
            .collect();
        if more.is_empty() {
            return session;
        }
        unbound.extend(more);
    }
}

/// A name of a pattern on a module at the top level that the pattern does
/// not bind: the module, the index of the top-level statement, and the name.
type Unbound = (String, u32, String);

/// The names among `hiding` that their pattern does not bind. It builds the
/// items of the session to learn it, and then puts the session back as it
/// was. With nothing hidden by a pattern it does nothing.
fn unbound_names(session: &mut Session, hiding: &[(String, u32, Symbol)]) -> Vec<Unbound> {
    if hiding.is_empty() {
        return Vec::new();
    }
    let before = session.diagnostics.clone();
    crate::items::collect(session);
    let mut found = Vec::new();
    for (name, at, sym) in hiding {
        let Some(module) = session.module_by_name(name) else {
            continue;
        };
        // A module that is not checked binds nothing and is read no further.
        if session.module(module).map(|found| &found.state) != Some(&ModuleState::Ok) {
            continue;
        }
        let binds = session
            .bound(module)
            .iter()
            .any(|bound| bound.name.sym == *sym && bound.in_scope_after == *at);
        if !binds {
            found.push((name.clone(), *at, session.interner.get(*sym).to_string()));
        }
    }
    session.forget_items(before);
    found
}

/// Two `--root` arguments that cannot both stand: they have one name, or they
/// name one directory (`lang.md` 2.9). Each is the index of the argument in
/// the list that was given, the earlier first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RootClash {
    /// The earlier of the two.
    pub first: usize,
    /// The later of the two.
    pub second: usize,
}

/// The first two roots that clash, in the order the later one was given, or
/// `None` when every root has a name and a directory of its own. Two
/// directories are one when their plain paths are one, or when the file
/// system gives them one identity.
pub fn root_clash(files: &dyn Files, roots: &[(String, String)]) -> Option<RootClash> {
    let seen: Vec<(String, String, Option<String>)> = roots
        .iter()
        .map(|(name, dir)| {
            let given = printed(dir);
            let identity = files.identity(&given);
            (name.clone(), plain(&given), identity)
        })
        .collect();
    for (second, (name, dir, identity)) in seen.iter().enumerate() {
        for (first, (other_name, other_dir, other_identity)) in seen.iter().enumerate() {
            if first >= second {
                break;
            }
            let same_identity = identity.is_some() && identity == other_identity;
            if name == other_name || dir == other_dir || same_identity {
                return Some(RootClash { first, second });
            }
        }
    }
    None
}

/// The paths of one module that are written alike, before they are
/// resolved: every place the file writes one path from a root.
#[derive(Clone)]
struct Spec {
    /// The names of the path, the root first.
    parts: Vec<String>,
    /// For each place the path is written, the expression of each of its
    /// prefixes (`RootPath::chain`).
    places: Vec<Vec<ExprId>>,
    /// The top-level statement of the first place, or `None` for a module
    /// that no path names.
    stmt: Option<StmtId>,
    /// True for the two modules that every module has without saying so.
    silent: bool,
}

/// How far the walk is with a module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Color {
    /// Not reached yet.
    White,
    /// On the stack: reaching it again closes a cycle.
    Gray,
    /// Done, with everything it reaches.
    Black,
}

/// One module of the stack of the walk, with the path it is at.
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

/// What a path from a root reaches.
enum Reached {
    /// The module of the file its first `len` names lead to.
    Module(ModuleId, usize),
    /// Its first `at` names lead to a folder, `dir`, that has neither a
    /// folder nor a file of the next name.
    Missing { at: usize, dir: String },
    /// Every name leads to a folder, and the last one is `dir`.
    Folder { dir: String },
    /// Its first `len` names name a file `file` and a folder `dir` that holds
    /// modules, and a name is one or the other.
    Both {
        len: usize,
        file: String,
        dir: String,
    },
    /// Its first `len` names lead to a file that is there and cannot be read.
    Unreadable {
        len: usize,
        path: String,
        reason: String,
    },
}

/// What one file of a path gives.
enum Opened {
    /// The module of the file.
    Module(ModuleId),
    /// No file is there.
    NotFound,
    /// The file is there and cannot be read, for this reason.
    Unreadable(String),
}

/// Everything the walk carries: the session it fills and what it knows about
/// the modules it has reached.
struct Loader<'a> {
    files: &'a dyn Files,
    /// The roots, in the order they were given.
    roots: Vec<Root>,
    session: Session,
    /// The paths of each module, by the index of the module. The imports of
    /// the module have the same index while the walk runs.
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
    /// The names of patterns on modules that are known to bind nothing, by
    /// module, which hide no root.
    unbound: &'a BTreeSet<Unbound>,
    /// The names of patterns on modules that hid a root in some module, with
    /// that module's name.
    hiding: Vec<(String, u32, Symbol)>,
}

impl<'a> Loader<'a> {
    fn new(files: &'a dyn Files, unbound: &'a BTreeSet<Unbound>) -> Self {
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
            unbound,
            hiding: Vec::new(),
        }
    }

    /// Works out the roots and the files of the command line: the `--root`
    /// directories, each with its name, a clash dropped. A file or a
    /// directory of the command line is no root. The files come out sorted by
    /// their printed path.
    fn take_inputs(&mut self, roots: &[(String, String)], inputs: &[String]) -> Vec<String> {
        for (name, root) in roots {
            let given = printed(root);
            let identity = self.files.identity(&given);
            if add_root(&mut self.roots, name.clone(), given.clone(), identity) {
                self.session.roots.push((name.clone(), given));
            }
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
    /// already, or a new one named by the deepest root that holds it. A file
    /// that cannot be read gives one entry of `input_errors`.
    fn input_module(&mut self, path: &str) -> Option<ModuleId> {
        match self.open(path) {
            Opened::Module(id) => Some(id),
            Opened::NotFound => {
                self.input_error(path, &ReadError::NotFound.reason());
                None
            }
            Opened::Unreadable(reason) => {
                self.input_error(path, &reason);
                None
            }
        }
    }

    /// Keeps a path of the command line that could not be read, with why.
    fn input_error(&mut self, path: &str, reason: &str) {
        self.session.input_errors.push(InputError {
            path: path.to_string(),
            reason: reason.to_string(),
        });
    }

    /// The module of the file at `path`: the one read from it already, or a
    /// new one, named by the deepest root that holds the file.
    fn open(&mut self, path: &str) -> Opened {
        if let Some(id) = self.known(path) {
            return Opened::Module(id);
        }
        match self.files.read(path) {
            Ok(text) => {
                let identity = self.files.identity(path);
                let name = module_name(&self.roots, path, identity.as_deref());
                Opened::Module(self.add_module(name, path, text))
            }
            Err(ReadError::NotFound) => Opened::NotFound,
            Err(error) => Opened::Unreadable(error.reason()),
        }
    }

    /// The module that was read from `path` already, if there is one. Two
    /// paths with the same identity are one module.
    fn known(&self, path: &str) -> Option<ModuleId> {
        let identity = self.files.identity(path)?;
        self.by_identity.get(&identity).copied()
    }

    /// Reads a file into the session: it parses it, keeps its diagnostics, and
    /// finds the paths it writes from a root. Nothing is resolved yet.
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
        let roots: Vec<String> = self.roots.iter().map(|root| root.name.clone()).collect();
        let interner = &mut self.session.interner;
        let unbound: Vec<PatternName> = self
            .unbound
            .iter()
            .filter(|(module, _, _)| *module == name)
            .map(|(_, at, text)| (*at, interner.intern(text)))
            .collect();
        let (specs, hiding) = specs_of(&name, &ast, &roots, interner, &unbound);
        self.hiding
            .extend(hiding.into_iter().map(|(at, sym)| (name.clone(), at, sym)));
        let imports = specs
            .iter()
            .map(|spec| Import {
                stmt: spec.stmt,
                silent: spec.silent,
                span: None,
                module: spec.parts.join("."),
                exprs: Vec::new(),
                target: None,
            })
            .collect();

        self.session.modules.push(Module {
            id,
            name: name.clone(),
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

    /// Walks a module and everything it reaches, depth first, and reports the
    /// cycle of each path that closes one. The stack is held here and not in
    /// the call stack, so that a chain of modules of any length is read.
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
            let Some(target) = self.resolve(frame.module, frame.next) else {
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

    /// Finds the module one path of a module reaches, reading its file if
    /// this is the first time it is needed, and reports LUS1002 when the path
    /// reaches no file. The import of that index says what was found.
    fn resolve(&mut self, module: ModuleId, at: usize) -> Option<ModuleId> {
        let spec = self
            .specs
            .get(module.index() as usize)
            .and_then(|specs| specs.get(at))
            .cloned()?;
        if spec.silent {
            let target = self.silent_target(&spec.parts);
            let written = spec.parts.join(".");
            self.set_import(module, at, written, Vec::new(), None, target);
            return target;
        }
        let written = |len: usize| spec.parts.get(..len).unwrap_or(&spec.parts).join(".");
        let reached = self.reach(&spec.parts);
        // The edge a step of `lang.md` 2.10 makes names no path, so a run
        // whose library has no `std.memory` has nothing to report there: the
        // step itself says what it misses.
        if spec.stmt.is_none() && !matches!(reached, Reached::Module(..)) {
            self.set_import(
                module,
                at,
                written(spec.parts.len()),
                Vec::new(),
                None,
                None,
            );
            return None;
        }
        match reached {
            Reached::Module(target, len) => {
                let exprs = spec
                    .places
                    .iter()
                    .filter_map(|chain| chain.get(len.saturating_sub(1)).copied())
                    .collect();
                let span = self.first_span(module, &spec, len);
                self.set_import(module, at, written(len), exprs, span, Some(target));
                Some(target)
            }
            Reached::Missing { at: missing, dir } => {
                let len = missing.saturating_add(1);
                let span = self.first_span(module, &spec, len);
                let path = written(len);
                self.set_import(module, at, path.clone(), Vec::new(), span, None);
                let loc = self.path_loc(module, span);
                let above = written(missing);
                let name = spec.parts.get(missing).cloned().unwrap_or_default();
                self.report_missing(loc, &path, &above, &name, &dir);
                None
            }
            Reached::Folder { dir } => {
                let span = self.first_span(module, &spec, spec.parts.len());
                let path = spec.parts.join(".");
                self.set_import(module, at, path.clone(), Vec::new(), span, None);
                let loc = self.path_loc(module, span);
                self.report_folder(loc, &path, &dir);
                None
            }
            Reached::Both { len, file, dir } => {
                let span = self.first_span(module, &spec, len);
                let path = written(len);
                self.set_import(module, at, path.clone(), Vec::new(), span, None);
                let loc = self.path_loc(module, span);
                self.report_both(loc, &path, &file, &dir);
                None
            }
            Reached::Unreadable { len, path, reason } => {
                let span = self.first_span(module, &spec, len);
                let module_path = written(len);
                self.set_import(module, at, module_path.clone(), Vec::new(), span, None);
                let loc = self.path_loc(module, span);
                self.report_unreadable(loc, &module_path, &path, &reason);
                None
            }
        }
    }

    /// Where the first `len` names of the first place of a path are written.
    fn first_span(&self, module: ModuleId, spec: &Spec, len: usize) -> Option<Span> {
        let expr = spec.places.first()?.get(len.checked_sub(1)?)?;
        let found = self.session.module(module)?;
        Some(found.ast.expr_span(*expr))
    }

    /// What a path from a root reaches. Each name but the last of the module
    /// part is a folder and the last is a file `name.lus`; the longest part
    /// that is a file is the module, and the names after it are fields of it
    /// (`lang.md` 2.9). With no file, the error says where the folders stop.
    fn reach(&mut self, parts: &[String]) -> Reached {
        let root = parts
            .first()
            .and_then(|head| self.roots.iter().find(|root| &root.name == head))
            .cloned();
        let Some(root) = root else {
            return Reached::Missing {
                at: 1,
                dir: String::new(),
            };
        };
        for len in (2..=parts.len()).rev() {
            let below = parts.get(1..len).unwrap_or_default().join("/");
            let path = join(&root.given, &format!("{below}.lus"));
            // A directory named like a file is no file, so the path is tried
            // with fewer names.
            if self.files.list(&path).is_some() {
                continue;
            }
            // A name that is a file and a folder is an error before the file
            // is read, so that no module is made for it.
            if self.files.identity(&path).is_some()
                && let Some(both) = self.file_and_folder(&root.given, parts, len)
            {
                return both;
            }
            match self.open(&path) {
                Opened::Module(id) => return Reached::Module(id, len),
                Opened::NotFound => {}
                Opened::Unreadable(reason) => {
                    return Reached::Unreadable { len, path, reason };
                }
            }
        }
        let mut dir = root.given.clone();
        for (at, name) in parts.iter().enumerate().skip(1) {
            let below = join(&dir, name);
            if self.files.list(&below).is_none() {
                return Reached::Missing { at, dir };
            }
            dir = below;
        }
        Reached::Folder { dir }
    }

    /// The first name of a path that is both a file and a folder, when the
    /// first `len` names of the path reach a file (`lang.md` 2.9): a folder
    /// the path goes through that is also a file beside it, or the file
    /// itself when a folder of its name holds modules.
    fn file_and_folder(&self, root: &str, parts: &[String], len: usize) -> Option<Reached> {
        for end in 2..=len {
            let below = parts.get(1..end).unwrap_or_default().join("/");
            let file = join(root, &format!("{below}.lus"));
            let dir = join(root, &below);
            let both = if end < len {
                // The path goes through the folder, which is there.
                self.is_file(&file)
            } else {
                // The path ends in the file, which is there.
                self.files.list(&dir).is_some_and(|found| !found.is_empty())
            };
            if both {
                return Some(Reached::Both {
                    len: end,
                    file,
                    dir,
                });
            }
        }
        None
    }

    /// Whether a file, and not a directory, is at `path`.
    fn is_file(&self, path: &str) -> bool {
        self.files.list(path).is_none() && self.files.identity(path).is_some()
    }

    /// Records what one path of a module reached.
    fn set_import(
        &mut self,
        module: ModuleId,
        at: usize,
        written: String,
        exprs: Vec<ExprId>,
        span: Option<Span>,
        target: Option<ModuleId>,
    ) {
        if let Some(import) = self
            .session
            .modules
            .get_mut(module.index() as usize)
            .and_then(|found| found.imports.get_mut(at))
        {
            import.module = written;
            import.exprs = exprs;
            import.span = span;
            import.target = target;
        }
    }

    /// Where `prelude` or `machine` is. Every module has both without saying
    /// so, so a missing one is reported once for the whole run, at the start
    /// of the first file that was read.
    fn silent_target(&mut self, parts: &[String]) -> Option<ModuleId> {
        let whole = parts.join(".");
        let is_prelude = whole == PRELUDE;
        let cached = if is_prelude {
            self.prelude
        } else {
            self.machine
        };
        if let Silent::Found(found) = cached {
            return found;
        }
        let loc = Loc::new(FileId::new(0), Span::empty(0));
        let found = match self.reach(parts) {
            Reached::Module(id, _) => Some(id),
            Reached::Missing { at, dir } => {
                let above = parts.get(..at).unwrap_or(parts).join(".");
                let name = parts.get(at).cloned().unwrap_or_default();
                self.report_missing(loc, &whole, &above, &name, &dir);
                None
            }
            Reached::Folder { dir } => {
                self.report_folder(loc, &whole, &dir);
                None
            }
            Reached::Both { len, file, dir } => {
                let path = parts.get(..len).unwrap_or(parts).join(".");
                self.report_both(loc, &path, &file, &dir);
                None
            }
            Reached::Unreadable { path, reason, .. } => {
                self.report_unreadable(loc, &whole, &path, &reason);
                None
            }
        };
        if is_prelude {
            self.prelude = Silent::Found(found);
        } else {
            self.machine = Silent::Found(found);
        }
        found
    }

    /// Reports LUS1002 for a name that no file and no folder of the directory
    /// has: "`std` has no `vec`".
    fn report_missing(&mut self, loc: Loc, path: &str, above: &str, name: &str, dir: &str) {
        let diag = Diagnostic::new(MODULE_NOT_FOUND, loc, format!("`{above}` has no `{name}`"))
            .with_data("path", Data::str(path))
            .with_data("name", Data::str(name))
            .with_data("directory", Data::str(shown_dir(dir)));
        self.session.report(diag);
    }

    /// Reports LUS1002 for a path whose last name is a folder: a path from a
    /// root ends in a file.
    fn report_folder(&mut self, loc: Loc, path: &str, dir: &str) {
        let diag = Diagnostic::new(
            MODULE_NOT_FOUND,
            loc,
            format!("`{path}` is a folder, and a path from a root ends in a file"),
        )
        .with_data("path", Data::str(path))
        .with_data("directory", Data::str(shown_dir(dir)));
        self.session.report(diag);
    }

    /// Reports LUS1013 for a name that is a file and a folder: a path could
    /// mean either, so a name under a root is one or the other (`lang.md`
    /// 2.9).
    fn report_both(&mut self, loc: Loc, path: &str, file: &str, dir: &str) {
        let diag = Diagnostic::new(
            ROOTS_CLASH,
            loc,
            format!(
                "a name is a file or a folder, not both: `{path}` is `{file}` and the folder `{dir}`"
            ),
        )
        .with_data("path", Data::str(path))
        .with_data("file", Data::str(file))
        .with_data("directory", Data::str(dir));
        self.session.report(diag);
    }

    /// Reports LUS1002 for a file that is there and cannot be read.
    fn report_unreadable(&mut self, loc: Loc, path: &str, file: &str, reason: &str) {
        let diag = Diagnostic::new(
            MODULE_NOT_FOUND,
            loc,
            format!("`{path}` is `{file}`, which cannot be read: {reason}"),
        )
        .with_data("path", Data::str(path))
        .with_data("file", Data::str(file))
        .with_data("reason", Data::str(reason));
        self.session.report(diag);
    }

    /// Reports LUS1003 at the path that closes the cycle, with the names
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
            format!("`{here}` reaches itself")
        } else {
            format!("`{here}` reaches `{there}`, which reaches it again")
        };
        let span = self
            .session
            .module(frame.module)
            .and_then(|found| found.imports.get(frame.next.saturating_sub(1)))
            .and_then(|import| import.span);
        let loc = self.path_loc(frame.module, span);
        let diag = Diagnostic::new(IMPORT_CYCLE, loc, message).with_data(
            "cycle",
            Data::List(cycle.into_iter().map(Data::Str).collect()),
        );
        self.session.report(diag);
    }

    /// Where a path of a module is written. A silent one has no path, so it
    /// points at the start of the file.
    fn path_loc(&self, module: ModuleId, span: Option<Span>) -> Loc {
        let Some(found) = self.session.module(module) else {
            return Loc::new(FileId::new(0), Span::empty(0));
        };
        Loc::new(found.file, span.unwrap_or(Span::empty(0)))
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

    /// Works out which modules are not checked, puts the modules in order and
    /// the errors with them, and makes one import of the paths that reach one
    /// module.
    fn finish(mut self) -> Session {
        self.set_states();
        let order = self.order();
        self.session.reorder(&order);
        merge_imports(&mut self.session);
        self.session.sort_diagnostics();
        self.session
    }

    /// A module is not checked when its file has a syntax error, when it is on
    /// a cycle, or when it has a path that reaches no file or a module that is
    /// itself not checked. The last rule spreads, so it is a fixed point.
    fn set_states(&mut self) {
        let count = self.session.modules.len();
        let mut bad = vec![false; count];
        for (at, module) in self.session.modules.iter().enumerate() {
            let seeded = self.syntax_errors.get(at).copied().unwrap_or(false)
                || self.on_cycle.get(at).copied().unwrap_or(false)
                // The edge a step of `lang.md` 2.10 makes is no path the
                // file wrote, and a run with no `std.memory` leaves it empty.
                || module.imports.iter().any(|import| {
                    import.target.is_none() && (import.stmt.is_some() || import.silent)
                });
            if let Some(slot) = bad.get_mut(at) {
                *slot = seeded;
            }
        }
        // Every module on a cycle reaches one that the walk marked, so the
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
            // A module is bad for a module it reaches or for its own file, so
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
    /// reaches, and among the ones that are ready the smallest printed path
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

/// Makes one import of the paths of a module that reach one module:
/// `std.vec` and `std.vec.push` are two paths and one module. The first keeps
/// its place and takes the expressions of the others.
fn merge_imports(session: &mut Session) {
    for module in &mut session.modules {
        let mut merged: Vec<Import> = Vec::with_capacity(module.imports.len());
        for import in module.imports.drain(..) {
            let same = merged.iter_mut().find(|found| {
                found.module == import.module
                    && found.target == import.target
                    && found.stmt.is_some() == import.stmt.is_some()
                    && found.silent == import.silent
            });
            match same {
                Some(found) => found.exprs.extend(import.exprs),
                None => merged.push(import),
            }
        }
        module.imports = merged;
    }
}

/// The paths of a module: the two silent ones, when the run has the root
/// `std`, and then every path of the file from a root that nothing hides,
/// one for each written path, in source order. `std.prelude` reaches nothing
/// and `std.machine` reaches `std.prelude` only. A file that writes a step of
/// `lang.md` 2.10, an index among them, reaches `std.memory` last, with none
/// of its names in scope: the step is a call of it.
fn specs_of(
    name: &str,
    ast: &Ast,
    roots: &[String],
    interner: &mut Interner,
    unbound: &[PatternName],
) -> (Vec<Spec>, Vec<PatternName>) {
    let mut specs = Vec::new();
    if roots.iter().any(|root| root == LIBRARY) && name != PRELUDE {
        specs.push(silent(PRELUDE));
        if name != MACHINE {
            specs.push(silent(MACHINE));
        }
    }
    let symbols: Vec<Symbol> = roots.iter().map(|root| interner.intern(root)).collect();
    let mut index_of: BTreeMap<Vec<Symbol>, usize> = BTreeMap::new();
    let walked = root_paths(ast, &symbols, unbound);
    for path in walked.paths {
        if let Some(at) = index_of.get(&path.parts).copied() {
            if let Some(spec) = specs.get_mut(at) {
                spec.places.push(path.chain);
            }
            continue;
        }
        index_of.insert(path.parts.clone(), specs.len());
        specs.push(Spec {
            parts: path
                .parts
                .iter()
                .map(|part| interner.get(*part).to_string())
                .collect(),
            places: vec![path.chain],
            stmt: Some(path.stmt),
            silent: false,
        });
    }
    // A file whose own path names `std.memory` has the edge already.
    let memory: Vec<Symbol> = MEMORY
        .split('.')
        .map(|part| interner.intern(part))
        .collect();
    if walked.steps
        && roots.iter().any(|root| root == LIBRARY)
        && ![PRELUDE, MACHINE, MEMORY].contains(&name)
        && !index_of.contains_key(&memory)
    {
        specs.push(Spec {
            parts: MEMORY.split('.').map(str::to_string).collect(),
            places: Vec::new(),
            stmt: None,
            silent: false,
        });
    }
    (specs, walked.hiding)
}

/// One of the two modules that a module has without saying so.
fn silent(name: &str) -> Spec {
    Spec {
        parts: name.split('.').map(str::to_string).collect(),
        places: Vec::new(),
        stmt: None,
        silent: true,
    }
}

/// A directory as an error shows it: the directory that holds everything is
/// `.`.
fn shown_dir(dir: &str) -> String {
    if dir.is_empty() {
        ".".to_string()
    } else {
        dir.to_string()
    }
}

/// Adds a root, if no root of the same name or of the same plain form is
/// there already, and says whether it did. The first spelling is the one that
/// is kept, and it is the one a path below it is printed with.
fn add_root(roots: &mut Vec<Root>, name: String, given: String, identity: Option<String>) -> bool {
    let root = Root {
        name,
        plain: plain(&given),
        given,
        identity,
    };
    if roots
        .iter()
        .any(|found| found.plain == root.plain || found.name == root.name)
    {
        return false;
    }
    roots.push(root);
    true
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

#[cfg(test)]
mod tests {
    use super::*;

    fn roots(names: &[(&str, &str)]) -> Vec<Root> {
        let mut found = Vec::new();
        for (name, dir) in names {
            let _ = add_root(&mut found, (*name).to_string(), (*dir).to_string(), None);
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
        let _ = add_root(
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
    fn a_root_is_kept_once_and_in_the_order_it_came() {
        let mut found = Vec::new();
        assert!(add_root(
            &mut found,
            "a".to_string(),
            "one".to_string(),
            None
        ));
        assert!(add_root(
            &mut found,
            "b".to_string(),
            "two".to_string(),
            None
        ));
        assert!(!add_root(
            &mut found,
            "c".to_string(),
            "one".to_string(),
            None
        ));
        // A second root of one name is dropped as well.
        assert!(!add_root(
            &mut found,
            "a".to_string(),
            "three".to_string(),
            None
        ));
        assert_eq!(given(&found), vec!["one", "two"]);
    }

    #[test]
    fn two_spellings_of_one_root_are_one_root() {
        let mut found = Vec::new();
        for (name, dir) in [
            ("a", "src"),
            ("b", "src/"),
            ("c", "./src"),
            ("d", "src/deep/.."),
        ] {
            let _ = add_root(&mut found, name.to_string(), dir.to_string(), None);
        }
        // The first spelling is the one a file below it is printed with.
        assert_eq!(given(&found), vec!["src"]);
    }
}
