//! Each form of the grammar of `lang.md` 2.1, parsed from its source and
//! snapshotted.
//!
//! These are the trees a reader opens to see what a construct becomes. Write
//! `LUS_BLESS=1` in the environment to record a snapshot again.

use lus_diag::span::FileId;
use lus_syntax::intern::Interner;
use lus_syntax::parser::parse;
use lus_syntax::print::print_ast;

/// Parses `source`, asserts that nothing went wrong, and gives its tree.
fn tree(source: &str) -> String {
    let mut interner = Interner::new();
    let (ast, diags) = parse(FileId::new(0), source, &mut interner);
    let messages: Vec<&str> = diags.iter().map(|diag| diag.message.as_str()).collect();
    assert!(messages.is_empty(), "{source}\n{messages:?}");
    print_ast(&ast, source, &interner)
}

/// Compares the tree of the program `name` with its snapshot, `name.ast`
/// beside it.
fn snap(name: &str) {
    let path = lus_testkit::suite_dir!().join(format!("{name}.ast"));
    lus_testkit::snapshot(&path, &tree(&lus_testkit::program!(name)));
}

#[test]
fn declarations() {
    snap("declarations");
}

#[test]
fn function() {
    snap("function");
}

#[test]
fn lambda() {
    snap("lambda");
}

#[test]
fn self_and_labels() {
    snap("self_and_labels");
}

#[test]
fn type_def() {
    snap("type_def");
}

#[test]
fn match_form() {
    snap("match");
}

#[test]
fn bindings() {
    snap("bindings");
}

#[test]
fn loop_form() {
    snap("loop");
}

#[test]
fn primaries() {
    snap("primaries");
}

#[test]
fn await_after_a_postfix_expression() {
    // `.await` stands where a projection does: `f().await.x` is the field
    // `x` of the reply, and `.await` follows a constructor too (`lang.md`
    // 2.5).
    snap("await");
}
