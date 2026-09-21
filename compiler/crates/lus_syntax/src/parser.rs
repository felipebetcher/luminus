//! The parser. M0.4 builds it; this is the entry point it fills, so that the
//! command and the tests can be written against the shape it will have.

use lus_diag::diagnostic::Diagnostic;
use lus_diag::span::FileId;

use crate::ast::{Ast, AstBuilder};
use crate::intern::Interner;

/// Lexes and parses one file. It never fails and never panics: every input
/// gives a tree. The diagnostics are those of the lexer followed by those of
/// the parser.
///
/// For now it gives a tree with no statement and no diagnostic.
pub fn parse(file: FileId, text: &str, interner: &mut Interner) -> (Ast, Vec<Diagnostic>) {
    let _ = (text, interner);
    let mut builder = AstBuilder::new(file);
    let top = builder.add_stmt_list(&[]);
    (builder.finish(top), Vec::new())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_stub_gives_an_empty_tree() {
        let mut interner = Interner::new();
        let (ast, diagnostics) = parse(FileId::new(0), "x = 1;", &mut interner);
        assert_eq!(ast.file, FileId::new(0));
        assert!(ast.stmt_list(ast.top).is_empty());
        assert!(diagnostics.is_empty());
    }
}
