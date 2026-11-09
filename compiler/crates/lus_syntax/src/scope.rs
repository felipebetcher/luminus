//! The names a node of the tree binds, and which of its children stand under
//! them. A walk that keeps a scope reads it here, so the scopes of the
//! language are written once.

use crate::ast::{Ast, Expr, Ident, NodeId, Pat, PatId, Stmt};
use crate::intern::Symbol;

/// The children of one node, as [`Ast::children_into`] hands them out, with
/// the names of the node each one stands under.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Scope {
    /// The names the node binds, in the order they come into scope.
    pub names: Vec<Ident>,
    /// The children, in the order they are written.
    pub children: Vec<Scoped>,
}

/// One child of a node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Scoped {
    /// The child.
    pub node: NodeId,
    /// How many of the node's names, from the first, are in scope in it.
    pub under: usize,
}

impl Scope {
    /// The names in scope in one child.
    pub fn names_over(&self, child: &Scoped) -> &[Ident] {
        self.names.get(..child.under).unwrap_or(&self.names)
    }
}

impl Ast {
    /// Every name a pattern binds, in the order they are written: the name
    /// of an `as` after the pattern it stands on. The name before the `=` of
    /// a field is the field's and binds nothing.
    pub fn pattern_names(&self, pat: PatId) -> Vec<Ident> {
        enum Todo {
            Pat(PatId),
            Name(Ident),
        }
        let mut names = Vec::new();
        let mut todo = vec![Todo::Pat(pat)];
        while let Some(next) = todo.pop() {
            let pat = match next {
                Todo::Name(name) => {
                    names.push(name);
                    continue;
                }
                Todo::Pat(pat) => pat,
            };
            match *self.pat(pat) {
                Pat::Name(name) => names.push(name),
                Pat::As { pat, name } => {
                    todo.push(Todo::Name(name));
                    todo.push(Todo::Pat(pat));
                }
                // Both sides bind the same names (`lang.md` 2.6): the left
                // one says which, in its order.
                Pat::Or { left, .. } => todo.push(Todo::Pat(left)),
                Pat::Ctor { fields, .. } | Pat::Tuple(fields) => {
                    let fields = self.field_pats(fields).iter().rev();
                    todo.extend(fields.map(|field| Todo::Pat(field.pat)));
                }
                Pat::Error | Pat::Wildcard => {}
            }
        }
        names
    }

    /// Whether a pattern binds the name.
    pub fn pattern_binds(&self, pat: PatId, sym: Symbol) -> bool {
        self.pattern_names(pat).iter().any(|name| name.sym == sym)
    }

    /// Every bare name written under the nodes, the nodes included, read off
    /// the text: a name that a binder inside hides is one too.
    pub fn bare_names(&self, nodes: Vec<NodeId>) -> impl Iterator<Item = Ident> + '_ {
        let mut todo = nodes;
        std::iter::from_fn(move || {
            while let Some(node) = todo.pop() {
                self.children_into(node, &mut todo);
                if let NodeId::Expr(expr) = node
                    && let Expr::Name(name) = *self.expr(expr)
                {
                    return Some(name);
                }
            }
            None
        })
    }

    /// The children of a node with the names each stands under (`lang.md`
    /// 2.2, 2.5, 2.6, 2.7 and 2.14): a statement of a block under the names
    /// of the statements before it, the body of a branch under its pattern,
    /// a binder under the binders before it and what follows them under all,
    /// the start of a state under the states before it. A label is in scope
    /// in the body only: the body of a `function` or of a `loop`, the
    /// constructors of a `type`. A binding does not see its own names, and
    /// the branches after its `else` do not either.
    pub fn scope(&self, node: NodeId) -> Scope {
        let mut scope = Scope::default();
        // The label of the node, and the child it comes into scope at.
        let label = match node {
            NodeId::Expr(expr) => match *self.expr(expr) {
                Expr::Function(id) => self
                    .function(id)
                    .and_then(|data| Some((data.label?, NodeId::Expr(data.body?)))),
                Expr::Loop(id) => self
                    .loop_data(id)
                    .and_then(|data| Some((data.label?, NodeId::Expr(data.body)))),
                Expr::TypeDef(id) => self.type_def(id).and_then(|data| {
                    let first = self.ctor_ids(data.ctors).next()?;
                    Some((data.label?, NodeId::Ctor(first)))
                }),
                _ => None,
            },
            _ => None,
        };
        let binds = self.binds_for_what_follows(node);
        self.for_each_child(node, &mut |child| {
            if let Some((name, at)) = label
                && at == child
            {
                scope.names.push(name);
            }
            scope.children.push(Scoped {
                node: child,
                under: scope.names.len(),
            });
            if binds {
                scope.names.extend(self.names_of(child));
            }
        });
        scope
    }

    /// Whether the names a child of this node binds are in scope in the
    /// children after it.
    fn binds_for_what_follows(&self, node: NodeId) -> bool {
        match node {
            NodeId::Expr(expr) => matches!(
                self.expr(expr),
                Expr::Block { .. }
                    | Expr::Function(_)
                    | Expr::TypeDef(_)
                    | Expr::TupleType(_)
                    | Expr::Lambda { .. }
                    | Expr::Loop(_)
            ),
            NodeId::Ctor(_) | NodeId::Branch(_) => true,
            NodeId::Stmt(_)
            | NodeId::Pat(_)
            | NodeId::Binder(_)
            | NodeId::Arg(_)
            | NodeId::State(_)
            | NodeId::FieldPat(_) => false,
        }
    }

    /// The names one child binds for the children after it.
    fn names_of(&self, child: NodeId) -> Vec<Ident> {
        match child {
            NodeId::Stmt(stmt) => match *self.stmt(stmt) {
                Stmt::Let { pat, .. } => self.pattern_names(pat),
                _ => Vec::new(),
            },
            NodeId::Pat(pat) => self.pattern_names(pat),
            NodeId::FieldPat(id) => self
                .field_pat(id)
                .map_or(Vec::new(), |field| self.pattern_names(field.pat)),
            NodeId::Binder(id) => self
                .binder(id)
                .map(|binder| binder.name)
                .into_iter()
                .collect(),
            NodeId::State(id) => self
                .loop_state(id)
                .map(|state| state.name)
                .into_iter()
                .collect(),
            NodeId::Expr(_) | NodeId::Arg(_) | NodeId::Ctor(_) | NodeId::Branch(_) => Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use lus_diag::span::FileId;

    use crate::ast::{Ast, NodeId, Stmt};
    use crate::intern::Interner;
    use crate::parser::parse;

    /// The tree of a text that parses with no error.
    fn tree(text: &str, interner: &mut Interner) -> Ast {
        let (ast, diags) = parse(FileId::new(0), text, interner);
        assert!(diags.is_empty(), "{diags:?}");
        ast
    }

    /// The names the pattern of each binding of the text binds, joined by
    /// spaces.
    fn bound(text: &str) -> Vec<String> {
        let mut interner = Interner::new();
        let ast = tree(text, &mut interner);
        let mut found = Vec::new();
        let mut todo: Vec<NodeId> = ast
            .stmt_list(ast.top)
            .iter()
            .map(|&stmt| NodeId::Stmt(stmt))
            .collect();
        while let Some(node) = todo.pop() {
            if let NodeId::Stmt(stmt) = node
                && let Stmt::Let { pat, .. } = *ast.stmt(stmt)
            {
                let names: Vec<&str> = ast
                    .pattern_names(pat)
                    .iter()
                    .map(|name| interner.get(name.sym))
                    .collect();
                found.push(names.join(" "));
            }
            todo.extend(ast.children(node));
        }
        found
    }

    /// For each node of the text whose children stand under a name, the
    /// names over each child, the children apart by `|`.
    fn scopes(text: &str) -> Vec<String> {
        let mut interner = Interner::new();
        let ast = tree(text, &mut interner);
        let mut found = Vec::new();
        let mut todo: Vec<NodeId> = ast
            .stmt_list(ast.top)
            .iter()
            .rev()
            .map(|&stmt| NodeId::Stmt(stmt))
            .collect();
        while let Some(node) = todo.pop() {
            let scope = ast.scope(node);
            if !scope.names.is_empty() {
                let each: Vec<String> = scope
                    .children
                    .iter()
                    .map(|child| {
                        let names = scope.names_over(child).iter();
                        let names: Vec<&str> = names.map(|name| interner.get(name.sym)).collect();
                        names.join(" ")
                    })
                    .collect();
                found.push(each.join(" | "));
            }
            todo.extend(scope.children.iter().rev().map(|child| child.node));
        }
        found
    }

    #[test]
    fn a_label_is_in_scope_in_the_body_only() {
        let text = "f = function g(a: A, b: B(a)) -> R(b) { g(a) };";
        // The binders, the result, the body.
        assert_eq!(scopes(text), [" | a | a b | a b g"]);
        let text = "f = loop l(i: u8 = 0, j: u8 = i) { l(i, j) };";
        assert_eq!(scopes(text), [" | i | i j l"]);
        let text = "T = type L(a: A) { C(x: X(a), y: Y(x)): L(a) };";
        // The parameter and the constructor; then the fields and the result.
        assert_eq!(scopes(text), [" | a L", " | x | x y"]);
    }

    #[test]
    fn a_binding_is_in_scope_after_it_and_not_in_its_else() {
        let text = "f = function () { .Some(x) = a else { .None { b } }; c = x; c };";
        // The block; then the branch after `else`, which binds nothing.
        assert_eq!(scopes(text), [" | x | x c"]);
        let text = "f = function () { match a { .Some(x) { x } y { y } } };";
        assert_eq!(scopes(text), [" | x", " | y"]);
        let text = "f = function () { function (a, b) { a } };";
        assert_eq!(scopes(text), [" | a | a b"]);
    }

    #[test]
    fn a_pattern_binds_its_names_in_the_order_they_are_written() {
        let text = "f = function () { (a, b = .Some(c) as d, _) as e = x; };";
        assert_eq!(bound(text), ["a c d e"]);
    }
}
