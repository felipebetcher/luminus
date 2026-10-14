//! The names a node of the tree binds.

use crate::ast::{Ast, Ident, Pat, PatId};
use crate::intern::Symbol;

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

    #[test]
    fn a_pattern_binds_its_names_in_the_order_they_are_written() {
        let text = "f = function () { (a, b = .Some(c) as d, _) as e = x; };";
        assert_eq!(bound(text), ["a c d e"]);
    }
}
