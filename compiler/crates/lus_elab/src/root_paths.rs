//! The paths of a file whose head is the name of a root: the edges of the
//! module graph (`lang.md` 2.9).
//!
//! A root name is in scope in every file, below the file's own names. A
//! definition, a parameter, a pattern name, a loop state or a label named
//! like a root hides it where it is in scope, and a path under that name is a
//! field path, not an edge. So the walk keeps a scope as it goes: the
//! top-level names written before the statement, then every binder the
//! statement puts around the path.
//!
//! The walk holds its work in a `Vec` and not in the call stack, so a file
//! nested as deep as the parser allows is read.

use lus_syntax::ast::{Ast, Expr, ExprId, NodeId, Pat, PatId, Stmt, StmtId};
use lus_syntax::intern::Symbol;

/// One path whose head is a root name that nothing hides where it stands.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct RootPath {
    /// The top-level statement the path is written in.
    pub(crate) stmt: StmtId,
    /// Its names, the root first.
    pub(crate) parts: Vec<Symbol>,
    /// The expression of each of its prefixes: `chain[k]` is the path of its
    /// first `k + 1` names, so the first is the name of the root and the last
    /// is the whole path.
    pub(crate) chain: Vec<ExprId>,
}

/// A name that a pattern on a module at the top level writes: the index of
/// its top-level statement and the name.
pub(crate) type PatternName = (u32, Symbol);

/// What the walk over one file finds.
pub(crate) struct Walked {
    /// Every path whose head is a root name that nothing hides, in source
    /// order.
    pub(crate) paths: Vec<RootPath>,
    /// The names of a pattern on a module at the top level that hid the head
    /// of a path from a root, each once. Whether the pattern binds the name
    /// is known only once the module it takes names from is read.
    pub(crate) hiding: Vec<PatternName>,
}

/// Every path of the file whose head is one of `roots` and is not hidden
/// where it stands, in source order. `unbound` are names of patterns on
/// modules at the top level that are known to bind nothing, because the
/// pattern or the entry is an error: they hide no root.
pub(crate) fn root_paths(ast: &Ast, roots: &[Symbol], unbound: &[PatternName]) -> Walked {
    let mut walk = Walk {
        ast,
        roots,
        scope: Vec::new(),
        top: Vec::new(),
        found: Vec::new(),
        hiding: Vec::new(),
    };
    for (at, &stmt) in ast.stmt_list(ast.top).iter().enumerate() {
        let at = u32::try_from(at).unwrap_or(u32::MAX);
        walk.scope = walk.top.iter().map(|(name, _)| *name).collect();
        walk.statement(stmt);
        // A top-level name is in scope from the statement after the one that
        // writes it (`lang.md` 2.2).
        match *ast.stmt(stmt) {
            Stmt::Def { name, .. } | Stmt::Extern { name, .. } => walk.top.push((name.sym, None)),
            Stmt::Let { .. } => {
                for name in top_pattern_names(ast, stmt) {
                    if !unbound.contains(&(at, name)) {
                        walk.top.push((name, Some(at)));
                    }
                }
            }
            Stmt::Error | Stmt::Expr(_) | Stmt::Write { .. } => {}
        }
    }
    Walked {
        paths: walk.found,
        hiding: walk.hiding,
    }
}

/// One step of the walk.
enum Task {
    /// Read a node in the scope as it is when the task runs.
    Node(NodeId),
    /// Put a name in scope.
    Bind(Symbol),
    /// Put every name a pattern binds in scope.
    BindPattern(PatId),
    /// Read the expressions a pattern holds, the indices of a path it writes.
    PatternExprs(PatId),
    /// Leave a scope: keep the first names only.
    Reset(usize),
}

/// The state of the walk over one file.
struct Walk<'a> {
    ast: &'a Ast,
    roots: &'a [Symbol],
    /// The names in scope, innermost last. The first ones are the top-level
    /// names in scope at the statement.
    scope: Vec<Symbol>,
    /// The top-level names in scope, each with the index of its statement
    /// when a pattern on a module binds it.
    top: Vec<(Symbol, Option<u32>)>,
    found: Vec<RootPath>,
    hiding: Vec<PatternName>,
}

impl Walk<'_> {
    /// Walks one top-level statement in the scope set for it.
    fn statement(&mut self, stmt: StmtId) {
        let mut stack = vec![Task::Node(NodeId::Stmt(stmt))];
        while let Some(task) = stack.pop() {
            match task {
                Task::Node(node) => {
                    let mut next = Vec::new();
                    self.node(stmt, node, &mut next);
                    stack.extend(next.into_iter().rev());
                }
                Task::Bind(name) => self.scope.push(name),
                Task::BindPattern(pat) => {
                    let names = pattern_names(self.ast, pat);
                    self.scope.extend(names);
                }
                Task::PatternExprs(pat) => {
                    let mut next = Vec::new();
                    for index in pattern_exprs(self.ast, pat) {
                        next.push(Task::Node(NodeId::Expr(index)));
                    }
                    stack.extend(next.into_iter().rev());
                }
                Task::Reset(len) => self.scope.truncate(len),
            }
        }
    }

    /// What one node asks for, in the order it runs. A node that binds
    /// nothing hands out its children.
    fn node(&mut self, stmt: StmtId, node: NodeId, next: &mut Vec<Task>) {
        let ast = self.ast;
        let len = self.scope.len();
        match node {
            NodeId::Expr(expr) => {
                if self.root_path(stmt, expr) {
                    return;
                }
                self.expr(expr, next);
            }
            NodeId::Stmt(inner) => match *ast.stmt(inner) {
                // The names a binding takes are in scope after it, not in its
                // own value (`lang.md` 2.7).
                Stmt::Let {
                    pat,
                    ty,
                    value,
                    exits,
                } => {
                    push_opt(next, ty);
                    next.push(Task::Node(NodeId::Expr(value)));
                    if let Some(exits) = exits {
                        for branch in ast.branches(exits) {
                            next.push(Task::PatternExprs(branch.pat));
                            next.push(Task::BindPattern(branch.pat));
                            next.push(Task::Node(NodeId::Expr(branch.body)));
                            next.push(Task::Reset(len));
                        }
                    }
                    next.push(Task::PatternExprs(pat));
                    next.push(Task::BindPattern(pat));
                }
                _ => children(ast, node, next),
            },
            _ => children(ast, node, next),
        }
    }

    /// The forms that bind a name around what they hold, and every other
    /// expression by its children.
    fn expr(&mut self, expr: ExprId, next: &mut Vec<Task>) {
        let ast = self.ast;
        let len = self.scope.len();
        match *ast.expr(expr) {
            Expr::Block { stmts, tail } => {
                for &stmt in ast.stmt_list(stmts) {
                    next.push(Task::Node(NodeId::Stmt(stmt)));
                }
                push_opt(next, tail);
                next.push(Task::Reset(len));
            }
            Expr::Function(id) => {
                let Some(data) = ast.function(id) else {
                    return;
                };
                for binder in ast.binders(data.params) {
                    next.push(Task::Node(NodeId::Expr(binder.ty)));
                    push_opt(next, binder.default);
                    next.push(Task::Bind(binder.name.sym));
                }
                push_opt(next, data.result);
                // A label is in scope in the body only, not in the parameters
                // or the result (`lang.md` 2.9).
                if let Some(label) = data.label {
                    next.push(Task::Bind(label.sym));
                }
                push_opt(next, data.body);
                next.push(Task::Reset(len));
            }
            Expr::TypeDef(id) => {
                let Some(data) = ast.type_def(id) else {
                    return;
                };
                for binder in ast.binders(data.params) {
                    next.push(Task::Node(NodeId::Expr(binder.ty)));
                    push_opt(next, binder.default);
                    next.push(Task::Bind(binder.name.sym));
                }
                // A label is in scope in the constructors only, not in the
                // parameters (`lang.md` 2.9).
                if let Some(label) = data.label {
                    next.push(Task::Bind(label.sym));
                }
                // The fields of one constructor are in scope in the later
                // fields and in its type, and in no other constructor. The
                // parameters are in scope in all of them.
                let params = len
                    .saturating_add(usize::from(data.label.is_some()))
                    .saturating_add(ast.binders(data.params).len());
                for ctor in ast.ctors(data.ctors) {
                    for binder in ast.binders(ctor.fields) {
                        next.push(Task::Node(NodeId::Expr(binder.ty)));
                        push_opt(next, binder.default);
                        next.push(Task::Bind(binder.name.sym));
                    }
                    push_opt(next, ctor.ty);
                    next.push(Task::Reset(params));
                }
                next.push(Task::Reset(len));
            }
            Expr::TupleType(binders) => {
                for binder in ast.binders(binders) {
                    next.push(Task::Node(NodeId::Expr(binder.ty)));
                    push_opt(next, binder.default);
                    next.push(Task::Bind(binder.name.sym));
                }
                next.push(Task::Reset(len));
            }
            Expr::Lambda { params, body } => {
                for param in ast.field_pats(params) {
                    next.push(Task::PatternExprs(param.pat));
                    next.push(Task::BindPattern(param.pat));
                }
                next.push(Task::Node(NodeId::Expr(body)));
                next.push(Task::Reset(len));
            }
            Expr::Match {
                scrutinee,
                branches,
            } => {
                next.push(Task::Node(NodeId::Expr(scrutinee)));
                for branch in ast.branches(branches) {
                    next.push(Task::PatternExprs(branch.pat));
                    next.push(Task::BindPattern(branch.pat));
                    next.push(Task::Node(NodeId::Expr(branch.body)));
                    next.push(Task::Reset(len));
                }
            }
            Expr::Loop(id) => {
                let Some(data) = ast.loop_data(id) else {
                    return;
                };
                // The start of a state sees the states before it (`lang.md`
                // 2.14).
                for state in ast.loop_states(data.states) {
                    push_opt(next, state.ty);
                    push_opt(next, state.start);
                    next.push(Task::Bind(state.name.sym));
                }
                // A label is in scope in the body only, not in the start
                // values of the states (`lang.md` 2.9).
                if let Some(label) = data.label {
                    next.push(Task::Bind(label.sym));
                }
                next.push(Task::Node(NodeId::Expr(data.body)));
                next.push(Task::Reset(len));
            }
            _ => children(ast, NodeId::Expr(expr), next),
        }
    }

    /// Keeps the expression when it is a path of names whose head is a root
    /// name that nothing in scope hides, and says whether it did.
    fn root_path(&mut self, stmt: StmtId, expr: ExprId) -> bool {
        let Some((parts, chain)) = names_of_path(self.ast, expr) else {
            return false;
        };
        let Some(&head) = parts.first() else {
            return false;
        };
        if parts.len() < 2 || !self.roots.contains(&head) {
            return false;
        }
        if let Some(at) = self.scope.iter().rposition(|name| *name == head) {
            // A name of a pattern on a module hides the root only if the
            // pattern binds it, which the loader works out.
            if at < self.top.len()
                && let Some(&(name, Some(stmt))) = self.top.get(at)
                && !self.hiding.contains(&(stmt, name))
            {
                self.hiding.push((stmt, name));
            }
            return false;
        }
        self.found.push(RootPath { stmt, parts, chain });
        true
    }
}

/// Adds a node for an expression that may be missing.
fn push_opt(next: &mut Vec<Task>, expr: Option<ExprId>) {
    if let Some(expr) = expr {
        next.push(Task::Node(NodeId::Expr(expr)));
    }
}

/// Every child of a node, in the order it was written.
fn children(ast: &Ast, node: NodeId, next: &mut Vec<Task>) {
    next.extend(ast.children(node).map(Task::Node));
}

/// The names of a path of names only, `a.b.c`, the head first, with the
/// expression of each prefix, or `None` for any other expression. A bare name
/// is a path of one name.
pub(crate) fn names_of_path(ast: &Ast, expr: ExprId) -> Option<(Vec<Symbol>, Vec<ExprId>)> {
    let mut parts = Vec::new();
    let mut chain = Vec::new();
    let mut at = expr;
    loop {
        match *ast.expr(at) {
            Expr::Path { base, field } => {
                parts.push(field.sym);
                chain.push(at);
                at = base;
            }
            Expr::Name(head) => {
                parts.push(head.sym);
                chain.push(at);
                parts.reverse();
                chain.reverse();
                return Some((parts, chain));
            }
            _ => return None,
        }
    }
}

/// Every name a pattern binds, in the order they are written. The name before
/// the `=` of a field is the field's and binds nothing; the head of a path
/// that is written through is a name that is there already.
pub(crate) fn pattern_names(ast: &Ast, pat: PatId) -> Vec<Symbol> {
    let mut names = Vec::new();
    let mut stack = vec![pat];
    while let Some(pat) = stack.pop() {
        match *ast.pat(pat) {
            Pat::Name(name) => names.push(name.sym),
            Pat::As { pat, name } => {
                names.push(name.sym);
                stack.push(pat);
            }
            Pat::Ctor { fields, .. } | Pat::Tuple(fields) => {
                for field in ast.field_pats(fields).iter().rev() {
                    stack.push(field.pat);
                }
            }
            Pat::Error | Pat::Wildcard | Pat::Path { .. } => {}
        }
    }
    names
}

/// The names a pattern binding at the top level binds. The top level takes a
/// pattern on a module only, a tuple of names with no type and no `else`
/// whose value is a path of names (`lang.md` 2.9); any other one binds
/// nothing, so it hides no root. An entry binds its name when it is `name`
/// or `field = name`.
fn top_pattern_names(ast: &Ast, stmt: StmtId) -> Vec<Symbol> {
    let Stmt::Let {
        pat,
        ty: None,
        value,
        exits: None,
    } = *ast.stmt(stmt)
    else {
        return Vec::new();
    };
    let Pat::Tuple(fields) = *ast.pat(pat) else {
        return Vec::new();
    };
    if names_of_path(ast, value).is_none() {
        return Vec::new();
    }
    ast.field_pats(fields)
        .iter()
        .filter_map(|field| match *ast.pat(field.pat) {
            Pat::Name(name) => Some(name.sym),
            _ => None,
        })
        .collect()
}

/// The expressions a pattern holds: the indices of a path it writes through.
fn pattern_exprs(ast: &Ast, pat: PatId) -> Vec<ExprId> {
    let mut found = Vec::new();
    let mut stack = vec![NodeId::Pat(pat)];
    while let Some(node) = stack.pop() {
        if let NodeId::Expr(expr) = node {
            found.push(expr);
            continue;
        }
        let below: Vec<NodeId> = ast.children(node).collect();
        stack.extend(below.into_iter().rev());
    }
    found
}

#[cfg(test)]
mod tests {
    use lus_diag::span::FileId;
    use lus_syntax::intern::Interner;
    use lus_syntax::parser::parse;

    use super::*;

    /// The paths of a text that the walk keeps, each written out with dots.
    fn kept(text: &str) -> Vec<String> {
        let mut interner = Interner::new();
        let (ast, diags) = parse(FileId::new(0), text, &mut interner);
        assert!(diags.is_empty(), "{diags:?}");
        let roots = [interner.intern("std"), interner.intern("app")];
        root_paths(&ast, &roots, &[])
            .paths
            .into_iter()
            .map(|path| {
                path.parts
                    .iter()
                    .map(|part| interner.get(*part).to_string())
                    .collect::<Vec<_>>()
                    .join(".")
            })
            .collect()
    }

    #[test]
    fn a_path_from_a_root_is_kept_whole_and_once_for_each_place() {
        assert_eq!(
            kept("vec = std.vec;\nx = std.vec.push;\ny = app.lib.vec.push;\n"),
            vec!["std.vec", "std.vec.push", "app.lib.vec.push"]
        );
    }

    /// The names of patterns on modules that hid a root, each as its
    /// statement and its text, when `unbound` binds nothing.
    fn hiding(text: &str, unbound: &[(u32, &str)]) -> (Vec<String>, Vec<(u32, String)>) {
        let mut interner = Interner::new();
        let (ast, diags) = parse(FileId::new(0), text, &mut interner);
        assert!(diags.is_empty(), "{diags:?}");
        let roots = [interner.intern("std"), interner.intern("app")];
        let unbound: Vec<PatternName> = unbound
            .iter()
            .map(|(at, name)| (*at, interner.intern(name)))
            .collect();
        let walked = root_paths(&ast, &roots, &unbound);
        let paths = walked
            .paths
            .iter()
            .map(|path| {
                path.parts
                    .iter()
                    .map(|part| interner.get(*part).to_string())
                    .collect::<Vec<_>>()
                    .join(".")
            })
            .collect();
        let hiding = walked
            .hiding
            .iter()
            .map(|(at, name)| (*at, interner.get(*name).to_string()))
            .collect();
        (paths, hiding)
    }

    #[test]
    fn a_top_level_name_hides_a_root_from_the_next_statement_on() {
        assert_eq!(kept("a = std.x;\nstd = Type;\nb = std.y;\n"), vec!["std.x"]);
        // A pattern on a module binds its names at the top level too.
        assert_eq!(kept("(std = std) = app.m;\nb = std.y;\n"), vec!["app.m"]);
    }

    #[test]
    fn a_parameter_a_local_a_state_and_a_label_hide_a_root() {
        assert_eq!(
            kept("f = function (std: Type) -> Type { std.x };\n"),
            Vec::<String>::new()
        );
        assert_eq!(
            kept("f = function () -> Type { std = Type; std.x };\n"),
            Vec::<String>::new()
        );
        assert_eq!(
            kept("f = function () -> Type { loop (std: Type = Type) { std.x } };\n"),
            Vec::<String>::new()
        );
        assert_eq!(
            kept("f = function std () -> Type { std.x };\n"),
            Vec::<String>::new()
        );
    }

    #[test]
    fn a_binding_does_not_hide_a_root_in_its_own_value_or_outside_its_block() {
        assert_eq!(
            kept("f = function () -> Type { std = std.x; { app = Type; }; app.y };\n"),
            vec!["std.x", "app.y"]
        );
    }

    #[test]
    fn a_branch_hides_a_root_in_its_own_body_only() {
        assert_eq!(
            kept(
                "f = function (n: Nat) -> Type { match n { .Succ(std) { std.x } .Zero { std.y } } };\n"
            ),
            vec!["std.y"]
        );
    }

    #[test]
    fn a_field_of_a_constructor_hides_a_root_in_the_later_fields_only() {
        assert_eq!(
            kept("T = type { A(std: Type, b: std.x), B(c: std.y) };\n"),
            vec!["std.y"]
        );
    }

    #[test]
    fn a_label_is_in_scope_in_the_body_only() {
        // The parameters, the result and the start values of the states are
        // outside the label (`lang.md` 2.9).
        assert_eq!(
            kept("f = function std (x: std.a.T) -> std.b.T { std.c };\n"),
            vec!["std.a.T", "std.b.T"]
        );
        assert_eq!(
            kept("S = type std (p: std.a.T) { Mk(q: std.b.T) };\n"),
            vec!["std.a.T"]
        );
        assert_eq!(
            kept("f = function () -> Type { loop std (s: Type = std.a.T) { std.b } };\n"),
            vec!["std.a.T"]
        );
    }

    #[test]
    fn a_lambda_parameter_and_a_parameter_of_a_type_hide_a_root() {
        assert_eq!(
            kept("f: function (x: Type) -> Type = function (std) { std.x };\n"),
            Vec::<String>::new()
        );
        assert_eq!(
            kept("T = type (std: Type) { Mk(x: std.x) };\n"),
            Vec::<String>::new()
        );
    }

    #[test]
    fn a_pattern_the_top_level_does_not_take_hides_no_root() {
        // The value is no path, so it is no module, and the top level
        // refuses the pattern: it binds no name.
        assert_eq!(kept("(x = std) = f(1);\na = std.y;\n"), vec!["std.y"]);
    }

    #[test]
    fn a_name_of_a_pattern_on_a_module_that_hides_a_root_is_told() {
        let text = "(x = std) = app.m;\na = std.y;\nb = std.z;\n";
        assert_eq!(
            hiding(text, &[]),
            (vec!["app.m".to_string()], vec![(0, "std".to_string())])
        );
        // Once the pattern is known to bind nothing, the root is the root.
        assert_eq!(
            hiding(text, &[(0, "std")]),
            (
                vec![
                    "app.m".to_string(),
                    "std.y".to_string(),
                    "std.z".to_string()
                ],
                Vec::new()
            )
        );
        // A definition hides a root for good, and no pattern is told.
        assert_eq!(
            hiding("std = Type;\na = std.y;\n", &[]),
            (Vec::new(), Vec::new())
        );
    }
}
