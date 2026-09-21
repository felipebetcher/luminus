//! The lexer reads every `.lus` file of the repository with no complaint.

use std::fs;
use std::path::{Path, PathBuf};

use lus_diag::span::FileId;
use lus_syntax::lexer::lex;
use lus_syntax::token::TokenKind;

#[test]
fn every_lus_file_of_the_repository_lexes_with_no_error() {
    let root = lus_testkit::repo_root();
    let files = corpus(&root);
    assert!(
        files.len() >= 11,
        "found only {} `.lus` files under {}",
        files.len(),
        root.display()
    );
    for (index, path) in files.iter().enumerate() {
        let text = match fs::read_to_string(path) {
            Ok(text) => text,
            Err(error) => panic!("cannot read {}: {error}", path.display()),
        };
        let file = FileId::new(u32::try_from(index).unwrap_or(0));
        let (tokens, diags) = lex(file, &text);
        assert!(
            diags.is_empty(),
            "{} gave {} errors, the first at {:?}",
            path.display(),
            diags.len(),
            diags.first().map(|diag| diag.loc.span)
        );
        for token in &tokens {
            assert_ne!(
                token.kind,
                TokenKind::Error,
                "{} has a character that starts no token at {:?}: {:?}",
                path.display(),
                token.span,
                text.get(token.span.range())
            );
        }
        // Every file has content, and the list always ends with `Eof`.
        assert!(tokens.len() > 1, "{} lexed to nothing", path.display());
        assert_eq!(
            tokens.last().map(|token| token.kind),
            Some(TokenKind::Eof),
            "{}",
            path.display()
        );
    }
}

/// Every `.lus` file under `examples/` and `comparison/`, sorted by path.
fn corpus(root: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for folder in ["examples", "comparison"] {
        collect(&root.join(folder), &mut found);
    }
    found.sort();
    found
}

/// Adds every `.lus` file under `dir`, at any depth.
fn collect(dir: &Path, found: &mut Vec<PathBuf>) {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(error) => panic!("cannot read {}: {error}", dir.display()),
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect(&path, found);
        } else if path.extension().is_some_and(|ext| ext == "lus") {
            found.push(path);
        }
    }
}
