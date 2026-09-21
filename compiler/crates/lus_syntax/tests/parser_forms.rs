//! Each form of P11, parsed from its source and snapshotted.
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
fn import() {
    snap(
        "import",
        "import memory;\nimport std.vec (Vec, new);\nimport pool ();\n",
    );
}

#[test]
fn declarations() {
    snap(
        "declarations",
        "pub extern u64: Type;\naxiom nat: function (x: u64) -> Nat;\npub pow2: Nat = 18446744073709551616;\ng: T;\n",
    );
}

#[test]
fn type_def() {
    snap(
        "type_def",
        "Le = type Le(m: Nat, n: Nat) {\n\
             pub le_refl: Le(m, m);\n\
             le_step(k: Nat, rest: Le(m, k)): Le(m, succ(k));\n\
         };\n\
         Unit = type { pub unit; };\n\
         Empty = type { };\n",
    );
}

#[test]
fn function() {
    snap(
        "function",
        "add = function add(* a: Nat, 1 b: Nat) -> Nat decreases a {\n    b;\n};\n",
    );
}

#[test]
fn function_type() {
    snap("function_type", "Not = function (proof: P) -> Empty;\n");
}

#[test]
fn lambda() {
    snap("lambda", "f = function (heap, item, y: pair) { item; };\n");
}

#[test]
fn tuple_type() {
    snap(
        "tuple_type",
        "T = tuple out (* y: u64, eq: Eq(Nat, out.y, x));\nU = tuple (1 heap: Heap);\n",
    );
}

#[test]
fn match_form() {
    snap(
        "match",
        "x = match items {\n    nil => zero,\n    cons(head, tail) => head,\n};\ny = match absurd { };\n",
    );
}

#[test]
fn match_motive() {
    snap("match_motive", "x = match e as n return Family(n) { };\n");
}

#[test]
fn loop_form() {
    snap(
        "loop",
        "x = function () -> R {\n    loop search(vector, lower: u64 = 0, upper = count) -> R decreases m {\n        search(vector, lower, upper);\n    };\n};\n",
    );
}

#[test]
fn loop_unbounded() {
    snap(
        "loop_unbounded",
        "x = function () -> Empty {\n    loop spin(world) unbounded {\n        spin(world);\n    };\n};\n",
    );
}

#[test]
fn primaries() {
    snap(
        "primaries",
        "x = function () -> R {\n    a = Type;\n    b = _;\n    c = name;\n    d = 12;\n    e = \"text\";\n    f = (one);\n    g = { inner; };\n    h;\n};\n",
    );
}

#[test]
fn block_statements() {
    snap(
        "block",
        "x = function () -> R {\n    (found, same, vector.perm) = read(ptr, copy);\n    yes(room) = len < cap else {\n        no(_) => grow(heap),\n    };\n    count: u64 = 0;\n    count;\n};\n",
    );
}
