//! Each form of the grammar of `lang.md` 2.1, parsed from its source and
//! snapshotted.
//!
//! These are the trees a reader opens to see what a construct becomes. Write
//! `LUS_BLESS=1` in the environment to record a snapshot again.

use std::path::Path;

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

/// Compares the tree of `source` with the snapshot of that name.
fn snap(name: &str, source: &str) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/snapshots/parser")
        .join(format!("{name}.ast"));
    lus_testkit::snapshot(&path, &tree(source));
}

#[test]
fn declarations() {
    snap(
        "declarations",
        "pub extern u64: free Type;\n\
         extern exit: function (host: Ref(Host), status: u64);\n\
         pub pow2: Nat = 18446744073709551616;\n\
         g: ghost Type;\n\
         x = \"text\";\n",
    );
}

#[test]
fn function() {
    snap(
        "function",
        "add = function add (a: Nat, b: Nat = zero,) -> Nat {\n    c = a + b;\n    c\n};\n",
    );
}

#[test]
fn lambda() {
    snap(
        "lambda",
        "f = function ((a, b), c, state = total, .Some(value = v), _) { a };\ng = function () { x };\nh = function (x) { x };\n",
    );
}

#[test]
fn self_and_labels() {
    snap(
        "self_and_labels",
        "Nat = ghost type Nat { Zero, Succ(n: Self) };\nf = function outer (n: Nat) -> Nat { self(n) };\ng = function () -> u64 { loop rows (i: u64 = 0) { rows(i = i + 1) } };\n",
    );
}

#[test]
fn type_def() {
    snap(
        "type_def",
        "Option = type (T: free Type) {\n    pub None,\n    pub Some(value: T),\n};\n\
         Equal = ghost type (T: Type, a: T, b: T) { Refl: Self(T, a, a) };\n\
         Empty = type { };\n",
    );
}

#[test]
fn match_form() {
    snap(
        "match",
        "x = match cell.ref {\n    .Some(value = p) { p.deref }\n    .Cons(_, _) as whole { first(whole) }\n    (a, b as c) { c }\n    .Yes() { 1 }\n    other { 0 }\n};\ny = match absurd { };\n",
    );
}

#[test]
fn bindings() {
    snap(
        "bindings",
        "f = function (p: (x: u64, y: u64)) {\n    (x, y) = p;\n    n: u64 = 0;\n    w: Ref(Vec(T, items)) = v.ref;\n    .Yes(_) = x < n else { .No(_) { n } };\n    (get, set = put) = std.vec;\n    mut buf[i] = buf[i] + 1;\n    mut v.buf[v.len].x = item;\n    f(x);\n};\n",
    );
}

#[test]
fn loop_form() {
    snap(
        "loop",
        "a = function () -> u64 {\n    loop (i: u64 = 0, total = 0, seen, host: Ref(Host)) { self(i = i + 1) }\n};\nb = function () { loop () unbounded { self() } };\n",
    );
}

#[test]
fn primaries() {
    snap(
        "primaries",
        "a = Type;\nb = _;\nc = self;\nd = Self;\ne = \"text\";\nf = 12;\ng = name;\n",
    );
}

#[test]
fn await_after_a_postfix_expression() {
    // `.await` stands where a projection does: `f().await.x` is the field
    // `x` of the reply, and `.await` follows a constructor too (`lang.md`
    // 2.5).
    snap(
        "await",
        "a = async function () -> u64 {\n    x = f().await.x;\n    .One(answer = got) = .One(leaf = l).await;\n    x\n};\n",
    );
}
